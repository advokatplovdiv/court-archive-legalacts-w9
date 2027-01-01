"""
Сваляне на стари съдебни актове (преди 2021 г.) от legalacts.justice.bg (ЦУБИПСА на ВСС).

Търсачката на сайта иска CAPTCHA, но всеки акт се отваря директно по ECLI:
  /<ECLI>                 - страница с данните (дело, вид и дата на акта, съдия)
  /GetActContent/<ECLI>   - текстът на акта
  /GetMotiveContent/<ECLI> - мотивите (ако има)
ECLI = ECLI:BG:<код на съда>:<година на акта>:<година на делото><вид 2 цифри><номер 5 цифри>.<поредност>
(github.com/governmentbg/vss-cubipsa, Legalacts.Model/Utils/EcliMetadata.cs). Несъществуващ ECLI -> пренасочване.

Списък на делата няма (ЕПЕП за 2015-2018 е непълен), затова номерата се минават подред:
за всяка задача в plan.json, година на делото и вид - номер 1, 2, 3...; всеки номер с година на акта
= годината на делото и следващата (и по-следващата, ако в следващата има акт); поредност .001, .002...
докато няма. Спира вида, след като MISS_LIMIT поредни номера не дадат нищо. Само актове преди 2021 г.
(по-новите са от ЕПЕП). Една заявка на PAUSE секунди. Данни: data/<съд>/<година на акта>/, ключ = ECLI.

Ограничение (Колио 13.12.2026): след CYCLE_LIMIT заявки (1400) - запис и пауза CYCLE_PAUSE (30 мин), после пак.
Всеки цикъл е отделно пускане: след 1400 заявки скриптът записва и спира, а следващото пускане (нова машина,
обикновено друго IP) се пуска веднага от скрипта, изчаква паузата без заявки и продължава. Разписанието е резерва. Броячът и краят на паузата се пазят в state.
Обща номерация (15.12): при окръжните (DC) видове 01 и 05, при административните (AD) 06 и 07 са една поредица
номера - номер, свален като единия вид, не се пита като другия (без заявка; спирането не се променя). Вж. SHARED.
Досваляне на празните номера (16.12): след всяка готова година на делото - празните номера между първия и
последния намерен се пробват в по-късни години на акта (дела без акт в годината на завеждане и следващата).
ОС (DC) видове 01 и 09: година +2, +3, +4 (до LAST_ACT_YEAR). При зададен "max" (РС Пловдив): година +1 за номерата
в първите 75% (там основното обхождане пробва само годината на делото). Вж. gap_offsets(), gap_pass().
Разпределение (01.01.2027): общата таблица (court-archive-legalacts-status, build.py) пише assign.json -
кой работник поема чакащ съд от чужда опашка. Свършил работник (всички задачи готови) поема последните чакащи
съдилища от най-дългата опашка; собственикът ги пропуска (ако още не ги е започнал) и не ги показва в status.json.
Поетите се добавят в края на plan.json с "from": <откъде>. Вж. apply_assign(), given_skip().
plan.json "stop_empty": true - спира по-старите години на делото след две поредни години без нито един акт
(етап 3: пловдивските съдилища 2009-2000, 01.01.2027).
plan.json "last_act_year": задача може да сваля актове и след 2020 г. (съдилища без ЕПЕП и dela.bg; по подразбиране 2020).
plan.json "only_decisions": true - сваля само актовете "Решение"; другите се отбелязват в .ids и не се свалят
(районните съдилища, 17.12; наказателните НОХД/ЧНД/НЧХД не се свалят изобщо, АНД/ЧАНД - чрез only_case_kinds).
plan.json "act_kinds": ["Решение", "Определение"] - сваля само тези видове актове (вместо only_decisions;
РС Пловдив, Варна, Бургас и София - решения и определения, 17.12).
plan.json "only_case_kinds": {"02": ["АНД", "ЧАНД"]} - за този вид сваля само тези дела (по "Вид на делото"),
другите (НОХД, ЧНД...) се пропускат след първата заявка. "start": {"година": {"вид": номер}} - откъде да почне.
"""
import datetime as dt
import gzip
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import zipfile
from pathlib import Path

import requests
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
STATE = ROOT / "state"
PLAN = json.loads((ROOT / "plan.json").read_text(encoding="utf-8"))
COURT = os.environ.get("COURT", "")      # успоредно: всеки съд в отделна задача със свой state
if COURT:
    PLAN = [t for t in PLAN if t["court"] == COURT]
STATE_NAME = f"legalacts_{COURT}.json" if COURT else "legalacts.json"
BASE = "https://legalacts.justice.bg"
PAUSE = float(os.environ.get("PAUSE", "1.0"))
MAX_MINUTES = float(os.environ.get("MAX_MINUTES", "320"))
MISS_LIMIT = int(os.environ.get("MISS_LIMIT", "150"))   # по подразбиране; plan.json "miss": {вид: брой} за отделни видове
DEFAULT_LAST_ACT_YEAR = 2020             # от 2021 г. насам - ЕПЕП
LAST_ACT_YEAR = DEFAULT_LAST_ACT_YEAR     # задача може да го смени с "last_act_year" в plan.json (съдилища без ЕПЕП; 15.12)
COMMIT_EVERY = 30 * 60
FAIL_LIMIT = 10
RETRY_FIRST = 2 * 60
RETRY_NEXT = 10 * 60
CYCLE_LIMIT = int(os.environ.get("CYCLE_LIMIT", "1400"))   # заявки в един цикъл
CYCLE_PAUSE = int(os.environ.get("CYCLE_PAUSE_MIN", "30")) * 60
BLOCK_PAUSE = int(os.environ.get("BLOCK_PAUSE_MIN", "30")) * 60   # след 3 поредни блокирани машини (отделно от цикъла; 15.12)
CYCLE = 0           # заявки в текущия цикъл
END = False         # краят на времето за това пускане (не е грешка)
RUN_ID = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%d-%H%M%S")
T0 = time.time()
LAST_COMMIT = time.time()
FAILS = 0
STOP = False
PAUSED_MIN = 0
REQS = 0
S = requests.Session()
S.headers["User-Agent"] = "court-archive (github.com/advokatplovdiv)"


def log(*a):
    print(*a, flush=True)


def time_left():
    return MAX_MINUTES * 60 - (time.time() - T0)


# ---------- имейл при пауза ----------
LAST_MAIL = 0.0


def send_alert(subject, body, force=False):
    global LAST_MAIL
    sender = os.environ.get("MAIL_FROM", "")
    to = os.environ.get("MAIL_TO", "")
    pw = os.environ.get("GMAIL_APP_PASSWORD", "")
    if not (sender and to and pw):
        log("  (няма данни за имейл - не пращам)")
        return
    if not force and time.time() - LAST_MAIL < 3600:
        return
    try:
        import smtplib
        from email.mime.text import MIMEText
        repo = os.environ.get("GITHUB_REPOSITORY", "архив")
        run = os.environ.get("GITHUB_RUN_ID", "")
        link = f"https://github.com/{repo}/actions/runs/{run}" if run else ""
        msg = MIMEText(f"{body}\n\nХранилище: {repo}\n{link}\n", "plain", "utf-8")
        msg["Subject"] = subject
        msg["From"] = sender
        msg["To"] = to
        with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=60) as smtp:
            smtp.login(sender, pw)
            smtp.send_message(msg)
        LAST_MAIL = time.time()
        log("  изпратен имейл:", subject)
    except Exception as e:  # noqa
        log("  имейлът не тръгна:", e)


# ---------- заявки ----------

def get(url):
    """(статус, отговор): 'ok' - има; 'none' - няма такъв акт (пренасочване/404); 'fail' - отказ."""
    global FAILS, REQS
    global CYCLE
    for attempt in range(3):
        if CYCLE >= CYCLE_LIMIT:
            cycle_pause()
        if STOP or END:
            return "fail", None
        try:
            r = S.get(url, timeout=120, allow_redirects=False)
            REQS += 1
            CYCLE += 1
            time.sleep(PAUSE)
            if r.status_code == 200:
                FAILS = 0
                ST["blocked_runs"] = 0
                return "ok", r
            if r.status_code in (301, 302, 303, 404):
                FAILS = 0
                return "none", None
            log(f"  {r.status_code} {url}")
            break
        except requests.RequestException as e:
            log("  мрежова грешка:", e)
            time.sleep(10 * (attempt + 1))
    FAILS += 1
    if FAILS >= FAIL_LIMIT:
        wait_server(url)
    return "fail", None


def cycle_pause():
    """1400 заявки -> запис и 30 мин пауза. Ако времето на пускането не стига - край, следващото пускане чака остатъка."""
    global CYCLE, END
    ST["pause_until"] = time.time() + CYCLE_PAUSE
    log(f"ЦИКЪЛ: {CYCLE} заявки - пауза {CYCLE_PAUSE // 60} мин")
    commit(f"legalacts: {CYCLE} заявки - пауза {CYCLE_PAUSE // 60} мин {RUN_ID}")
    log("  край на пускането - следващото тръгва веднага на нова машина и там изчаква паузата")
    END = True                            # паузата не се чака тук: всеки цикъл е отделно пускане (Колио 13.12)


def wait_pause():
    global CYCLE
    left = ST.get("pause_until", 0) - time.time()
    if left > 0:
        log(f"  пауза още {left / 60:.0f} мин")
        time.sleep(left)
    ST["pause_until"] = 0
    CYCLE = 0
    save_state()


def dispatch_next():
    """Пуска веднага следващото пускане (нова машина). То изчаква паузата и продължава. Разписанието е само резерва."""
    repo, tok = os.environ.get("GITHUB_REPOSITORY"), os.environ.get("GITHUB_TOKEN")
    if not (repo and tok):
        return
    for i in range(3):
        try:
            r = requests.post(f"https://api.github.com/repos/{repo}/actions/workflows/legalacts.yml/dispatches",
                              json={"ref": "main"}, timeout=30,
                              headers={"Authorization": f"Bearer {tok}", "Accept": "application/vnd.github+json"})
            if r.status_code == 204:
                log("Пуснато е следващото пускане (нова машина)")
                return
            log(f"  следващото пускане не тръгна: {r.status_code} {r.text[:200]}")
        except requests.RequestException as e:
            log("  следващото пускане не тръгна:", e)
        time.sleep(20)


def wait_server(url):
    global FAILS, PAUSED_MIN, STOP, END, CYCLE
    if os.environ.get("GITHUB_ACTIONS"):
        CYCLE = 0                          # новата машина е с нов IP - цикълът почва отначало
        # отказ = този IP е блокиран (~1400 заявки на IP). Не чакаме тук: записваме и пускаме нова машина.
        # Ако и предишните 2 машини са били блокирани - новата първо чака 30 мин.
        ST["blocked_runs"] = ST.get("blocked_runs", 0) + 1
        if ST["blocked_runs"] >= 3:
            ST["pause_until"] = time.time() + BLOCK_PAUSE
            ST["blocked_runs"] = 0
        log(f"ОТКАЗ: {FAILS} поредни отказа - нова машина" + (" след 30 мин" if ST.get("pause_until") else ""))
        commit(f"ОТКАЗ - нова машина {RUN_ID}")
        FAILS = 0
        END = True
        return
    log(f"ПАУЗА: {FAILS} поредни отказа на legalacts")
    send_alert("Архив legalacts: ПАУЗА - сайтът отказва",
               f"{FAILS} поредни отказа от legalacts.justice.bg.\nСкриптът чака 2 минути, после пробва на всеки 10 минути.")
    commit(f"ПАУЗА - legalacts отказва {RUN_ID}")
    wait = RETRY_FIRST
    while time_left() > wait + 300:
        log(f"  пауза {wait // 60} минути и проба")
        time.sleep(wait)
        PAUSED_MIN += wait // 60
        try:
            r = S.get(url, timeout=120, allow_redirects=False)   # същата заявка, която е отказана
            if r.status_code in (200, 301, 302, 303, 404):
                log(f"  legalacts пак отговаря (пауза общо {PAUSED_MIN} мин)")
                FAILS = 0
                return
        except requests.RequestException:
            pass
        wait = RETRY_NEXT
    log("  legalacts още отказва, а времето свършва - спирам")
    STOP = True


# ---------- текст ----------

def decode_bytes(data):
    if data[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return data.decode("utf-16", errors="replace")
    if data[:3] == b"\xef\xbb\xbf":
        return data[3:].decode("utf-8", errors="replace")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("cp1251", errors="replace")


def html_text(txt):
    soup = BeautifulSoup(txt, "html.parser")
    for t in soup(["style", "script", "head"]):
        t.decompose()
    # Word-HTML: думите и числата са нарязани на <span>-ове и пренесени редове в кода ("КАНД № 16<span>87</span>").
    # Затова: новите редове в кода = интервал; нов ред само при блоков елемент (p, div, br, ред на таблица...).
    for node in soup.find_all(string=True):
        node.replace_with(re.sub(r"\s+", " ", str(node)))
    for br in soup.find_all("br"):
        br.replace_with("\n")
    for blk in soup.find_all(["p", "div", "tr", "li", "h1", "h2", "h3", "h4", "h5", "h6", "table", "blockquote"]):
        blk.insert_after("\n")
    for cell in soup.find_all(["td", "th"]):
        cell.insert_after(" ")
    out = soup.get_text("")
    out = re.sub(r"[ \t\xa0]+", " ", out)
    out = re.sub(r" *\n *", "\n", out)
    return re.sub(r"\n{3,}", "\n\n", out).strip()


def run_tool(cmd, data, suffix):
    with tempfile.NamedTemporaryFile(suffix=suffix, delete=False) as t:
        t.write(data)
        path = t.name
    try:
        p = subprocess.run([c.replace("{f}", path) for c in cmd], capture_output=True, timeout=120)
        return p.stdout.decode("utf-8", errors="ignore")
    finally:
        os.unlink(path)


def to_text(data):
    head = data[:8]
    try:
        if head.startswith(b"%PDF"):
            return "pdf", run_tool(["pdftotext", "-enc", "UTF-8", "{f}", "-"], data, ".pdf")
        if head.startswith(b"PK"):
            z = zipfile.ZipFile(io.BytesIO(data))
            xml = z.read("word/document.xml").decode("utf-8", errors="ignore")
            xml = re.sub(r"</w:p>", "\n", xml)
            return "docx", BeautifulSoup(re.sub(r"<[^>]+>", "", xml), "html.parser").get_text()
        if head.startswith(b"\xd0\xcf\x11\xe0"):
            return "doc", run_tool(["antiword", "-m", "UTF-8.txt", "{f}"], data, ".doc")
        if head.lstrip().startswith(b"{\\rtf"):
            from striprtf.striprtf import rtf_to_text
            return "rtf", rtf_to_text(data.decode("cp1251", errors="ignore"))
        txt = decode_bytes(data)
        if "<html" in txt[:3000].lower() or "<body" in txt[:5000].lower() or "<p" in txt[:5000].lower():
            return "html", html_text(txt)
        return "txt", txt
    except Exception as e:  # noqa
        return "error", f"[грешка при извличане: {e}]"


def clean(t):
    t = t.replace("\r", "")
    t = re.sub(r"[ \t]+\n", "\n", t)
    t = re.sub(r"\n{3,}", "\n\n", t)
    return t.strip()


def parse_details(html):
    soup = BeautifulSoup(html, "html.parser")
    t = re.sub(r"\s+", " ", soup.get_text(" "))
    meta = {}
    for key, pat in (("case_kind", r"Вид на делото:\s*(.+?)\s+Номер на делото:"),
                     ("case_no", r"Номер на делото:\s*(\d+)"),
                     ("case_year", r"Номер на делото:\s*\d+\s+Година:\s*(\d{4})"),
                     ("judge", r"Съдебен състав / Съдия:\s*(.+?)\s+Данни за акта"),
                     ("act_kind", r"Вид на акта:\s*(.+?)\s+Номер на акта:"),
                     ("act_no", r"Номер на акта:\s*(\S+)"),
                     ("act_date", r"Дата на постановяване:\s*(\d{2}\.\d{2}\.\d{4})"),
                     ("motive_date", r"Дата на постановяване на мотива:\s*(\d{2}\.\d{2}\.\d{4})")):
        m = re.search(pat, t)
        if m:
            meta[key] = m.group(1).strip()
    meta["has_motive"] = bool(re.search(r"Съдържание на мотива:\s*Изтегли", t))
    return meta


# ---------- съхранение ----------

class Store:
    def __init__(self, court):
        self.court = court
        self.dir = DATA / court
        self.done = set()
        for ids in self.dir.glob("*/*.ids"):
            self.done.update(ids.read_text().split())
        self.files = {}
        if court not in COUNTS:                # брой по вид акт - за таблицата
            c = {}
            for gz in self.dir.glob("*/*.jsonl.gz"):
                with gzip.open(gz, "rt", encoding="utf-8") as f:
                    for line in f:
                        k = json.loads(line).get("act_kind") or "?"
                        c[k] = c.get(k, 0) + 1
            COUNTS[court] = c
        log(f"{court}: вече свалени {len(self.done)} акта")

    def mark(self, rec):
        """Актът е видян, но не се сваля (only_decisions): само в .ids - да не се пита пак и да се брои номерът
        за общата номерация и досвалянето; в .jsonl.gz не се записва."""
        rec = dict(rec, text="")
        year = rec["act_date"][-4:] if re.search(r"\d{4}$", rec.get("act_date", "")) else "unknown"
        if year not in self.files:
            d = self.dir / year
            d.mkdir(parents=True, exist_ok=True)
            base = d / RUN_ID
            self.files[year] = (gzip.open(f"{base}.jsonl.gz", "at", encoding="utf-8"), open(f"{base}.ids", "a"))
        self.files[year][1].write(rec["guid"] + "\n")
        self.done.add(rec["guid"])

    def add(self, rec):
        year = rec["act_date"][-4:] if re.search(r"\d{4}$", rec.get("act_date", "")) else "unknown"
        if year not in self.files:
            d = self.dir / year
            d.mkdir(parents=True, exist_ok=True)
            base = d / RUN_ID
            self.files[year] = (gzip.open(f"{base}.jsonl.gz", "at", encoding="utf-8"), open(f"{base}.ids", "a"))
        gz, ids = self.files[year]
        gz.write(json.dumps(rec, ensure_ascii=False) + "\n")
        ids.write(rec["guid"] + "\n")
        self.done.add(rec["guid"])
        k = rec.get("act_kind") or "?"
        COUNTS[self.court][k] = COUNTS[self.court].get(k, 0) + 1

    def flush(self):
        for gz, ids in self.files.values():
            gz.close()
            ids.close()
        self.files = {}


STORES = {}
COUNTS = json.loads((STATE / "counts.json").read_text(encoding="utf-8")) if (STATE / "counts.json").exists() else {}
ST = {}
COUNT = {"found": 0, "numbers": 0, "skipped": 0}

# ---------- разпределение между работниците (01.01.2027) ----------
ASSIGN_URL = "https://raw.githubusercontent.com/advokatplovdiv/court-archive-legalacts-status/main/assign.json"
ME = os.environ.get("GITHUB_REPOSITORY", "").split("/")[-1].replace("court-archive-legalacts-", "")
GIVEN = set()                               # "съд|етап" - предадени на друг работник


def tkey(t):
    return f'{t["court"]}|{t.get("phase", 1)}'


def apply_assign():
    """Чете assign.json: пропуска предадените задачи и добавя поетите в края на plan.json."""
    if COURT or not ME:
        return
    try:
        r = requests.get(f"{ASSIGN_URL}?t={int(time.time())}", timeout=30)
        if r.status_code != 200:
            return
        a = r.json().get("assign", [])
    except Exception as e:  # noqa
        log("assign.json не се прочете:", e)
        return
    GIVEN.update(f'{x["court"]}|{x["phase"]}' for x in a if x.get("from") == ME)
    have = {tkey(t) for t in PLAN}
    added = 0
    for x in a:
        if x.get("to") != ME or f'{x["court"]}|{x["phase"]}' in have:
            continue
        t = dict(x["task"], **{"from": x["from"]})
        PLAN.append(t)
        have.add(tkey(t))
        added += 1
        log(f"Поето от {x['from']}: {t.get('label', t['court'])}, етап {t.get('phase', 1)}")
    if added:
        (ROOT / "plan.json").write_text(json.dumps(PLAN, ensure_ascii=False, indent=1), encoding="utf-8")


def given_skip(i, t):
    """Задачата е предадена на друг работник и тук не е започвана."""
    if tkey(t) not in GIVEN:
        return False
    if i < ST["task"]:
        return f'{t["court"]} (предаден)' in ST.get("done_tasks", [])
    if i == ST["task"]:
        return ST["year_i"] == 0 and ST["kind_i"] == 0 and ST["n"] == 1 and "vlist" not in ST
    return True


def load_state():
    p = STATE / STATE_NAME
    if p.exists():
        return json.loads(p.read_text())
    return {"task": 0, "year_i": 0, "kind_i": 0, "n": 1, "misses": 0, "done_tasks": []}


def write_status():
    """status.json за общата таблица: съд, период, докъде е стигнал, брой решения и други актове."""
    out = []
    for i, t in enumerate(PLAN):
        if given_skip(i, t):
            continue
        c = COUNTS.get(t["court"], {})
        st = "готово" if i < ST["task"] else ("чака" if i > ST["task"] else "върви")
        at = ""
        if i == ST["task"] and ST["year_i"] < len(t["case_years"]):
            at = f'{t["case_years"][ST["year_i"]]} вид {t["kinds"][min(ST["kind_i"], len(t["kinds"]) - 1)]} № {ST["n"]}'
        out.append({"court": t["court"], "label": t.get("label", t["court"]), "phase": t.get("phase", 1),
                    "years": f'{t["case_years"][0]}-{t["case_years"][-1]}', "state": st, "at": at, "from": t.get("from", ""),
                    "decisions": c.get("Решение", 0) + c.get("Присъда", 0),
                    "other": sum(v for k, v in c.items() if k not in ("Решение", "Присъда"))})
    (ROOT / "status.json").write_text(json.dumps({"repo": os.environ.get("GITHUB_REPOSITORY", ""),
        "updated": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"), "tasks": out},
        ensure_ascii=False, indent=1), encoding="utf-8")


def save_state():
    ST["cycle_reqs"] = CYCLE
    STATE.mkdir(exist_ok=True)
    (STATE / "counts.json").write_text(json.dumps(COUNTS, ensure_ascii=False, indent=1), encoding="utf-8")
    (STATE / STATE_NAME).write_text(json.dumps(ST, ensure_ascii=False, indent=1))


def push_safe(paths, msg):
    paths = [p for p in paths if (ROOT / p).exists()]   # без data/ "git add" пада и нищо не се записва (w10, 16.12)
    if not paths:
        return
    subprocess.run(["git", "add", "-A", *paths], cwd=ROOT)
    if subprocess.run(["git", "diff", "--cached", "--quiet"], cwd=ROOT).returncode == 0:
        return
    subprocess.run(["git", "commit", "-q", "-m", msg], cwd=ROOT)
    for i in range(6):
        subprocess.run(["git", "pull", "-q", "--rebase", "-X", "theirs"], cwd=ROOT)
        if subprocess.run(["git", "push", "-q"], cwd=ROOT).returncode == 0:
            return
        time.sleep(10 * (i + 1))
    log("ВНИМАНИЕ: не успях да запиша в GitHub")


def commit(msg):
    global LAST_COMMIT
    for s in STORES.values():
        s.flush()
    save_state()
    write_status()
    if os.environ.get("GITHUB_ACTIONS"):
        push_safe(["data", "state", "status.json", "plan.json"], msg)
    LAST_COMMIT = time.time()


# ---------- основен цикъл ----------

def ecli(code, act_year, case_year, kind, n, order):
    return f"ECLI:BG:{code}:{act_year}:{case_year}{kind}{n:05d}.{order:03d}"


FINAL_KINDS = ("Решение", "Присъда")    # след такъв акт делото е приключило - не пробваме следващи години
LAST_FINAL = False


def fetch_one(task, store, e):
    """'ok' - свален/вече имаме, 'none' - няма такъв, 'fail' - отказ."""
    global LAST_FINAL
    LAST_FINAL = False
    if e in store.done:
        return "ok"
    st, r = get(f"{BASE}/{e}")
    if st != "ok":
        return st
    meta = parse_details(r.text)
    LAST_FINAL = meta.get("act_kind", "") in FINAL_KINDS
    ck = meta.get("case_kind", "")
    if (re.search("частно", ck, re.I) or re.match("[ВК]?Ч", ck)) and meta.get("act_kind") in ("Определение", "Заповед"):
        LAST_FINAL = True                 # по частно дело определението е крайният акт - не търсим .002 и следващи години (Колио 13.12)
    only = task.get("only_case_kinds", {}).get(e.split(":")[4][4:6])
    if only and meta.get("case_kind") not in only:
        LAST_FINAL = True                 # друг вид дело (напр. НОХД) - не сваляме и не търсим следващи актове
        COUNT["skipped"] += 1
        return "ok"
    d = meta.get("act_date", "")
    if d[-4:].isdigit() and int(d[-4:]) > LAST_ACT_YEAR:
        return "ok"                       # от 2021 г. насам - има го в ЕПЕП
    allowed = task.get("act_kinds") or (["Решение"] if task.get("only_decisions") else None)
    if allowed and meta.get("act_kind") not in allowed:
        store.mark(dict(meta, guid=e))    # само решенията (Колио 17.12: районните без определения, разпореждания и др.)
        COUNT["skipped"] += 1
        return "ok"
    st, c = get(f"{BASE}/GetActContent/{e}")
    if st == "fail":
        return "fail"
    fmt, text = ("none", "") if st != "ok" else to_text(c.content)
    rec = dict(meta, guid=e, ecli=e, court=task["court"], source="legalacts", fmt=fmt,
               text=clean(text), fetched=dt.date.today().isoformat())
    if meta.get("has_motive"):
        st, m = get(f"{BASE}/GetMotiveContent/{e}")
        if st == "ok":
            mf, mt = to_text(m.content)
            rec["motive_fmt"], rec["motive_text"] = mf, clean(mt)
    store.add(rec)
    COUNT["found"] += 1
    if time.time() - LAST_COMMIT > COMMIT_EVERY:
        commit(f"legalacts: междинно записване {RUN_ID}")
    return "ok"


def probe_year(task, store, ay, cy, kind, n):
    """Всички поредности за една година на акта. Връща (брой намерени, имаше ли отказ, има ли решение/присъда)."""
    found = 0
    final = False
    for order in range(1, 30):              # .002, .003... само докато няма решение/присъда (Колио 12.12)
        st = fetch_one(task, store, ecli(task["code"], ay, cy, kind, n, order))
        if st == "fail":
            return found, True, final
        if st == "none":
            break
        found += 1
        if LAST_FINAL:
            final = True
            break
    return found, False, final


def probe_number(task, store, cy, kind, n, late=True):
    """Връща броя намерени актове за делото или None при отказ.
    Решение/присъда -> край. Само определения -> следващите години до LAST_ACT_YEAR (и през празни).
    Нищо в годината на делото и в следващата -> край."""
    total = 0
    ay = cy
    while ay <= LAST_ACT_YEAR:
        f, failed, final = probe_year(task, store, ay, cy, kind, n)
        if failed:
            return None
        total += f
        if final:
            break
        if total == 0 and (ay > cy or not late):
            break                         # late=False: празен номер в първите 75% от годината - без следващата година
        ay += 1
    return total


DISC_POINTS = list(range(1, 51, 2)) + list(range(51, 3001, 50)) + list(range(3251, 10002, 250))


def discover(task, store, cy, kind):
    """Откъде започват номерата (напр. ОС Ст. Загора: въззивните са от 1001). Проба само в годината на делото.
    Връща номер, от който да почне последователното сваляне; 0 = няма дела от този вид; None = прекъснато."""
    prev = 0
    for n in DISC_POINTS:
        while True:
            f, failed, _ = probe_year(task, store, cy, cy, kind, n)
            if not failed:
                break
            if STOP or END:
                return None               # отказ/край - началото се търси пак в следващото пускане
        if f:
            log(f"  {task['court']} {cy} вид {kind}: първи намерен № {n}")
            return 1 if n <= 201 else prev + 1    # близо до началото - от № 1, иначе от последната празна проба
        prev = n
    log(f"  {task['court']} {cy} вид {kind}: няма дела до № 10000")
    return 0


# Обща номерация (15.12, проверено по свалените данни - 0 общи номера, еднакъв диапазон):
# окръжни (DC): вид 01 и вид 05; административни (AD): вид 06 и вид 07. Номер, намерен като единия вид,
# не може да е от другия -> пропуска се без заявка (брои се като празен, както преди - спирането не се променя).
SHARED = {("DC", "01"): ("05",), ("DC", "05"): ("01",), ("AD", "06"): ("07",), ("AD", "07"): ("06",)}


def taken_numbers(task, store, cy, kind):
    sib = SHARED.get((task["code"][:2], kind), ())
    out = set()
    for e in store.done:
        p = e.split(":")[4]                       # 20190500003.001
        if p[:4] == str(cy) and p[4:6] in sib:
            try:
                out.add(int(p[6:].split(".")[0]))
            except ValueError:
                pass
    return out


def scan(task, store, cy, kind, allow_skip=True):
    """Последователно сваляне на един вид дела за една година. True = готово, False = прекъснато."""
    court = task["court"]
    taken = taken_numbers(task, store, cy, kind)
    if taken:
        log(f"  {court} {cy} вид {kind}: {len(taken)} номера са на {'/'.join(SHARED[(task['code'][:2], kind)])} - без заявки")
    limit = task.get("miss", {}).get(kind, MISS_LIMIT)
    mx = task.get("max", {}).get(str(cy), {}).get(kind)   # последен номер за годината (от ЕПЕП) - вместо MISS_LIMIT
    start = task.get("start", {}).get(str(cy), {}).get(kind, 1)
    if ST["n"] < start:
        ST["n"] = start
    if not mx and ST["n"] == start and ST["misses"] == 0 and not ST.get("disc"):
        d = discover(task, store, cy, kind)
        if d is None:
            return False
        if d == 0:
            return True
        ST["n"], ST["disc"] = max(start, d), 1
        save_state()
    while (ST["n"] <= mx) if mx else (ST["misses"] < limit):
        if time_left() < 300 or STOP or END:
            return False
        n = ST["n"]
        if n in taken:                           # номерът е от другия вид с обща номерация
            ST["misses"] += 1
            ST["n"] = n + 1
            COUNT["shared_skip"] = COUNT.get("shared_skip", 0) + 1
            continue
        f = probe_number(task, store, cy, kind, n, late=(not mx or n > 0.75 * mx))
        if f is None:
            if STOP or END:
                return False
            continue
        COUNT["numbers"] += 1
        ST["misses"] = 0 if f else ST["misses"] + 1
        ST["n"] = n + 1
        if n % 100 == 0:
            log(f"{court} {cy} вид {kind}: дело {n}, намерени досега {COUNT['found']}, заявки {REQS}")
            save_state()
    log(f"{court} {cy} вид {kind}: готово до дело {ST['n'] - 1 if mx else ST['n'] - 1 - limit}")
    return True


def zero_kind_years(task, store):
    """Видове/години без нито един свален акт - за повторна проверка с търсене на началото на номерата."""
    have = {(e.split(":")[4][:4], e.split(":")[4][4:6]) for e in store.done}
    return [[y, k] for y in task["case_years"] for k in task["kinds"] if (str(y), k) not in have]


# ---------- досваляне на празните номера (16.12) ----------
GAP_DC_OFFSETS = (2, 3, 4)


def gap_offsets(task, cy, kind):
    """Отмествания на годината на акта спрямо годината на делото, които досвалянето пробва за празен номер."""
    if task.get("max", {}).get(str(cy), {}).get(kind):
        offs = (1,)                               # основното обхождане (late=False) не е пробвало следващата година
    elif task["code"].startswith("DC") and kind in ("01", "09"):
        offs = GAP_DC_OFFSETS
    else:
        offs = ()
    return [o for o in offs if cy + o <= LAST_ACT_YEAR]


def gap_numbers(task, store, cy, kind):
    """Празни номера за досваляне (възходящо)."""
    mine, other = set(), set()
    sib = SHARED.get((task["code"][:2], kind), ())
    for e in store.done:
        p = e.split(":")[4]
        if p[:4] != str(cy):
            continue
        try:
            n = int(p[6:11])
        except ValueError:
            continue
        if p[4:6] == kind:
            mine.add(n)
        elif p[4:6] in sib:
            other.add(n)
    mx = task.get("max", {}).get(str(cy), {}).get(kind)
    if mx:
        start = task.get("start", {}).get(str(cy), {}).get(kind, 1)
        rng = range(max(1, start), int(0.75 * mx) + 1)
    elif mine:
        rng = range(min(mine), max(mine))
    else:
        return []
    return [n for n in rng if n not in mine and n not in other]


def gap_probe(task, store, cy, kind, n, offs):
    """Пробва празен номер в по-късните години. Брой намерени актове или None при отказ."""
    total = 0
    for o in offs:
        f, failed, final = probe_year(task, store, cy + o, cy, kind, n)
        if failed:
            return None
        if f:
            total = f
            ay = cy + o + 1
            while not final and ay <= LAST_ACT_YEAR:     # както probe_number: до решение, и през празни години
                f, failed, final = probe_year(task, store, ay, cy, kind, n)
                if failed:
                    return None
                total += f
                ay += 1
            return total
    return 0


def gap_pass(ti, cy):
    """Досваляне за една година на делото на задача ti. True = готово, False = прекъснато."""
    global LAST_ACT_YEAR
    task = PLAN[ti]
    LAST_ACT_YEAR = int(task.get("last_act_year", DEFAULT_LAST_ACT_YEAR))
    court = task["court"]
    store = STORES[court] if court in STORES else STORES.setdefault(court, Store(court))
    if "gl" not in ST:
        lst = []
        for kind in task["kinds"]:
            offs = gap_offsets(task, cy, kind)
            if offs:
                lst += [[kind, n] for n in gap_numbers(task, store, cy, kind)]
        ST.update(gl=lst, gi=0)
        if lst:
            log(f"{court} {cy}: досваляне на {len(lst)} празни номера")
        save_state()
    gs = ST.setdefault("gapstats", {}).setdefault(court, {}).setdefault(str(cy), {"probed": 0, "found_cases": 0, "acts": 0})
    while ST["gi"] < len(ST["gl"]):
        if time_left() < 300 or STOP or END:
            return False
        kind, n = ST["gl"][ST["gi"]]
        before = COUNT["found"]
        f = gap_probe(task, store, cy, kind, n, gap_offsets(task, cy, kind))
        if f is None:
            if STOP or END:
                return False
            continue
        gs["probed"] += 1
        got = COUNT["found"] - before          # само свалени актове (без прескочени НОХД и вече свалени)
        if got:
            gs["found_cases"] += 1
            gs["acts"] += got
            COUNT["gap_found"] = COUNT.get("gap_found", 0) + 1
        ST["gi"] += 1
        if ST["gi"] % 100 == 0:
            log(f"{court} {cy} досваляне: {ST['gi']}/{len(ST['gl'])}, намерени дела {gs['found_cases']}, заявки {REQS}")
            save_state()
    log(f"{court} {cy} досваляне - готово: пробвани {gs['probed']}, намерени дела {gs['found_cases']} ({gs['acts']} акта)")
    ST.pop("gl", None); ST.pop("gi", None)
    return True


def run_gapq():
    """Опашка от досвалявания [задача, година]. True = празна, False = прекъснато."""
    q = ST.setdefault("gapq", [])
    while q:
        ti, cy = q[0]
        if not gap_pass(ti, cy):
            return False
        q.pop(0)
        commit(f"legalacts: {PLAN[ti]['court']} досваляне дела от {cy} г. - готово {RUN_ID}")
    return True


def init_gapq():
    """Еднократно: досваляне за вече готовите години (преди 16.12)."""
    if ST.get("gapv"):
        return
    q = ST.setdefault("gapq", [])
    for ti, t in enumerate(PLAN):
        if ti < ST["task"]:
            q += [[ti, y] for y in t["case_years"]]
        elif ti == ST["task"]:
            q += [[ti, y] for y in t["case_years"][:ST["year_i"]]]
    ST["gapv"] = 1
    log(f"Досваляне на празните номера: на опашка {len(q)} години")
    save_state()


def run_task(task):
    global LAST_ACT_YEAR
    LAST_ACT_YEAR = int(task.get("last_act_year", DEFAULT_LAST_ACT_YEAR))
    court = task["court"]
    store = STORES.setdefault(court, Store(court))
    years, kinds = task["case_years"], task["kinds"]
    while ST["year_i"] < len(years):
        cy = years[ST["year_i"]]
        while ST["kind_i"] < len(kinds):
            kind = kinds[ST["kind_i"]]
            if not scan(task, store, cy, kind):
                return False
            ST.update(kind_i=ST["kind_i"] + 1, n=1, misses=0, disc=0)
            save_state()
        ST.update(year_i=ST["year_i"] + 1, kind_i=0, n=1, misses=0, disc=0)
        ST.setdefault("gapq", []).append([ST["task"], cy])
        commit(f"legalacts: {court} дела от {cy} г. - готово {RUN_ID}")
        if not run_gapq():
            return False
        if task.get("stop_empty"):
            cnt = sum(1 for e in store.done if e.split(":")[4][:4] == str(cy))
            ST["empty_run"] = 0 if cnt else ST.get("empty_run", 0) + 1
            if ST["empty_run"] >= 2 and ST["year_i"] < len(years):
                log(f"{court}: две поредни години без актове (до {cy} г.) - по-старите години не се търсят")
                ST["year_i"] = len(years)
                save_state()
    # проверка накрая: видове/години без актове - още веднъж с търсене откъде започват номерата
    if "vlist" not in ST:
        vl = zero_kind_years(task, store)
        if task.get("stop_empty"):              # само години с поне един акт от друг вид
            yrs = {e.split(":")[4][:4] for e in store.done}
            vl = [v for v in vl if str(v[0]) in yrs]
        ST.update(vlist=vl, vi=0, n=1, misses=0, disc=0)
        if ST["vlist"]:
            log(f"{court}: повторна проверка на {ST['vlist']}")
        save_state()
    while ST["vi"] < len(ST["vlist"]):
        y, k = ST["vlist"][ST["vi"]]
        if not scan(task, store, y, k):
            return False
        ST.update(vi=ST["vi"] + 1, n=1, misses=0, disc=0)
        if [ST["task"], y] not in ST.setdefault("gapq", []):
            ST["gapq"].append([ST["task"], y])
        save_state()
    if not run_gapq():
        return False
    ST.pop("vlist", None); ST.pop("vi", None)
    return True


def main():
    global ST
    global CYCLE
    ST = load_state()
    CYCLE = ST.get("cycle_reqs", 0)
    if ST.get("pause_until", 0):
        wait_pause()                      # новата машина изчаква остатъка от паузата без заявки, после нулира брояча
    elif CYCLE >= CYCLE_LIMIT:
        cycle_pause()
    log(f"legalacts {COURT or 'всички'}, пускане {RUN_ID}, пауза {PAUSE} сек, време {MAX_MINUTES} мин, MISS_LIMIT {MISS_LIMIT}, "
        f"цикъл {CYCLE_LIMIT} заявки / {CYCLE_PAUSE // 60} мин, в цикъла вече {CYCLE}")
    init_gapq()
    apply_assign()
    gap_ok = run_gapq()
    while gap_ok and time_left() > 300 and not STOP and not END:
        if ST["task"] >= len(PLAN):
            n0 = len(PLAN)
            apply_assign()                    # свършил работник - поема чакащи съдилища (ако общата таблица е дала)
            if len(PLAN) == n0:
                break
            commit(f"legalacts: поети съдилища {RUN_ID}")
        task = PLAN[ST["task"]]
        fresh = ST["year_i"] == 0 and ST["kind_i"] == 0 and ST["n"] == 1 and "vlist" not in ST
        if fresh:
            apply_assign()                    # преди всяка нова задача - дали не е дадена на друг
        if given_skip(ST["task"], task):
            log(f"Задача {ST['task'] + 1}/{len(PLAN)}: {task['court']} - предадена на друг работник, пропуска се")
            ST["done_tasks"].append(f'{task["court"]} (предаден)')
            ST.update(task=ST["task"] + 1, year_i=0, kind_i=0, n=1, misses=0, disc=0, empty_run=0)
            save_state()
            continue
        log(f"Задача {ST['task'] + 1}/{len(PLAN)}: {task['court']}" + (f" (поета от {task['from']})" if task.get("from") else ""))
        if run_task(task):
            ST["done_tasks"].append(task["court"])
            ST.update(task=ST["task"] + 1, year_i=0, kind_i=0, n=1, misses=0, disc=0, empty_run=0)
            save_state()
        else:
            break
    mins = (time.time() - T0) / 60
    log(f"Край: {COUNT['found']} акта (от досваляне {COUNT.get('gap_found', 0)} дела), {COUNT['numbers']} номера, без заявка (обща номерация) {COUNT.get('shared_skip', 0)}, "
        f"пропуснати (друг вид дело) {COUNT['skipped']}, "
        f"{REQS} заявки за {mins:.0f} мин, в текущия цикъл {CYCLE}")
    commit(f"legalacts: {RUN_ID}" + (f" (паузи {PAUSED_MIN} мин)" if PAUSED_MIN else ""))
    if (ST["task"] < len(PLAN) or ST.get("gapq")) and not STOP:   # при отказ от сайта - не; резервата на час пробва пак
        dispatch_next()                   # верига: всяко пускане пуска следващото
    if PAUSED_MIN or STOP:
        send_alert("Архив legalacts: пускането приключи с пауза",
                   f"Паузи общо {PAUSED_MIN} мин." + (" Сайтът отказваше до края." if STOP else ""), force=True)
        sys.exit(1)


if __name__ == "__main__":
    main()

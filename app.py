"""Inventory and sales test app.

Run:            python app.py          then open http://127.0.0.1:8000
Test on iPhone: python app.py phone    (same Wi-Fi; open the address it prints)

Needs only Python 3.8+. Data is saved in inventory.db next to this file.
"""
import html
import io
import json
import math
import os
import socket
import sqlite3
import sys
import threading
import zipfile
from collections import deque
from datetime import date
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, urlparse

DB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "inventory.db")
PORT = int(os.environ.get("PORT", "8000"))
LOCK = threading.Lock()
TYPES = ["Audio System", "Car Auto Play", "LED Lights"]   # suggested categories; new ones can be typed
OTHER = "No category"


# ---------------- data ----------------
def connect():
    db = sqlite3.connect(DB)
    db.row_factory = sqlite3.Row
    return db


def init_db():
    db = connect()
    db.executescript("""
    CREATE TABLE IF NOT EXISTS products(
        id INTEGER PRIMARY KEY, category TEXT, model TEXT, low INTEGER DEFAULT 2);
    CREATE TABLE IF NOT EXISTS moves(
        id INTEGER PRIMARY KEY, product_id INTEGER, kind TEXT,
        day TEXT, qty INTEGER, price REAL);
    """)
    # upgrade data saved by the earlier version
    if "type" not in [c["name"] for c in db.execute("PRAGMA table_info(products)")]:
        db.execute("ALTER TABLE products ADD COLUMN type TEXT DEFAULT ''")
    if "hidden" not in [c["name"] for c in db.execute("PRAGMA table_info(products)")]:
        db.execute("ALTER TABLE products ADD COLUMN hidden INTEGER DEFAULT 0")
    db.commit()
    db.close()


def replay(moves):
    """Oldest stock is sold first. Returns (cost of each sale by id, stock lots left).
    Raises ValueError if a sale needs more stock than existed on that date."""
    lots, costs = deque(), {}
    for m in sorted(moves, key=lambda m: (m["day"], m["kind"] != "buy", m["id"])):
        if m["kind"] == "buy":
            lots.append([m["qty"], m["price"]])
            continue
        need, cost = m["qty"], 0
        while need:
            if not lots:
                raise ValueError("Not enough stock on that date for this sale.")
            take = min(need, lots[0][0])
            cost += take * lots[0][1]
            lots[0][0] -= take
            need -= take
            if not lots[0][0]:
                lots.popleft()
        costs[m["id"]] = cost
    return costs, lots


def load(db):
    products, history = [], []
    for p in db.execute("SELECT * FROM products ORDER BY category COLLATE NOCASE, model COLLATE NOCASE"):
        moves = [dict(m) for m in db.execute("SELECT * FROM moves WHERE product_id=?", (p["id"],))]
        costs, lots = replay(moves)
        name = f'{p["category"]} {p["model"]}'
        buys = [m for m in moves if m["kind"] == "buy"]
        sales = [m for m in moves if m["kind"] == "sell"]
        prices = {}
        for m in sorted(buys, key=lambda m: (m["day"], m["id"])):
            prices[m["price"]] = prices.get(m["price"], 0) + m["qty"]
        for m in moves:
            m["name"], m["category"], m["type"] = name, p["category"], p["type"] or OTHER
            m["amount"] = m["qty"] * m["price"]
            m["profit"] = m["amount"] - costs[m["id"]] if m["kind"] == "sell" else None
            history.append(m)
        products.append({
            "id": p["id"], "hidden": p["hidden"], "category": p["category"], "type": p["type"] or OTHER, "name": name, "low": p["low"],
            "prices": prices,
            "bought": sum(m["qty"] for m in buys),
            "total": sum(m["amount"] for m in buys),
            "sold": sum(m["qty"] for m in sales),
            "left": sum(q for q, _ in lots),
            "stock_value": sum(q * c for q, c in lots),
            "last_sell": max(sales, key=lambda m: (m["day"], m["id"]))["price"] if sales else None,
            "profit": sum(m["profit"] for m in sales),
        })
    history.sort(key=lambda m: (m["day"], m["id"]), reverse=True)
    return products, history


def months(history):
    out = {}
    for m in history:
        r = out.setdefault(m["day"][:7], dict(in_qty=0, in_amt=0, out_qty=0, out_amt=0, profit=0))
        if m["kind"] == "buy":
            r["in_qty"] += m["qty"]
            r["in_amt"] += m["amount"]
        else:
            r["out_qty"] += m["qty"]
            r["out_amt"] += m["amount"]
            r["profit"] += m["profit"]
    return dict(sorted(out.items(), reverse=True))


def number(text, label, whole=False):
    try:
        value = float(str(text).replace(",", "").strip())
    except ValueError:
        raise ValueError(f"Enter a number for {label}.")
    if not math.isfinite(value) or value < 0 or value > 1e9:
        raise ValueError(f"{label} is not a valid amount.")
    if whole:
        if value != int(value):
            raise ValueError(f"{label} must be a whole number.")
        return int(value)
    return value


def valid_day(text):
    try:
        return date.fromisoformat(text).isoformat()
    except ValueError:
        raise ValueError("Choose a valid date.")


def add_move(db, pid, kind, day, qty, price):
    if qty < 1:
        raise ValueError("Quantity must be at least 1.")
    db.execute("INSERT INTO moves(product_id,kind,day,qty,price) VALUES(?,?,?,?,?)",
               (pid, kind, day, qty, price))


def check(db, pid):
    replay([dict(m) for m in db.execute("SELECT * FROM moves WHERE product_id=?", (pid,))])


def tidy_type(db, text):
    """One spelling per category, so "led lights" and "LED Lights" are the same."""
    text = " ".join(text.split())
    saved = [r[0] for r in db.execute("SELECT DISTINCT type FROM products")]
    for t in TYPES + saved:
        if t and t.lower() == text.lower():
            return t
    return "" if text == OTHER else text


def buy(db, category, kind, model, price, qty, day):
    category, model = " ".join(category.split()), " ".join(model.split())
    if model.lower().startswith(category.lower() + " "):   # typed "Pioneer 6850" as model
        model = model[len(category) + 1:]
    kind = tidy_type(db, kind)
    if not category or not kind or not model:
        raise ValueError("Enter the brand, category and model number.")
    # reuse the spelling already saved, so "pioneer" and "Pioneer" are one category
    for p in db.execute("SELECT category FROM products"):
        if p["category"].lower() == category.lower():
            category = p["category"]
    pid = None
    for p in db.execute("SELECT * FROM products WHERE category=?", (category,)):
        if p["model"].lower() == model.lower():
            pid = p["id"]
    if pid is None:
        pid = db.execute("INSERT INTO products(category,model,type) VALUES(?,?,?)", (category, model, kind)).lastrowid
    else:
        db.execute("UPDATE products SET type=?, hidden=0 WHERE id=?", (kind, pid))
    add_move(db, pid, "buy", day, qty, price)


def edit(db, pid, brand, kind, model, everywhere):
    """Correct a name. With everywhere=True the old brand/category is fixed on all models.
    Two entries that end up with the same brand and model are combined."""
    old = db.execute("SELECT * FROM products WHERE id=?", (pid,)).fetchone()
    if not old:
        raise ValueError("Product not found.")
    brand, kind, model = (" ".join(x.split()) for x in (brand, kind, model))
    if model.lower().startswith(brand.lower() + " "):
        model = model[len(brand) + 1:]
    if kind == OTHER:
        kind = ""
    if not brand or not model:
        raise ValueError("Brand and model number cannot be empty.")
    rows = [dict(r) for r in db.execute("SELECT * FROM products")]
    new_brand, new_kind = brand != old["category"], kind != (old["type"] or "")

    def targets(column, value):
        return [r for r in rows if r["id"] == pid or (everywhere and value and r[column] == value)]

    def spelling(column, text, changing, extra=()):
        ids = {r["id"] for r in changing}
        for name in [r[column] for r in rows if r["id"] not in ids] + list(extra):
            if name and name.lower() == text.lower():
                return name
        return text

    touched = {pid}
    if new_brand:
        changing = targets("category", old["category"])
        brand = spelling("category", brand, changing)
        for r in changing:
            db.execute("UPDATE products SET category=? WHERE id=?", (brand, r["id"]))
            touched.add(r["id"])
    if new_kind and kind:
        changing = targets("type", old["type"])
        kind = spelling("type", kind, changing, TYPES)
        for r in changing:
            db.execute("UPDATE products SET type=? WHERE id=?", (kind, r["id"]))
    db.execute("UPDATE products SET model=? WHERE id=?", (model, pid))

    combined = 0
    for tid in sorted(touched):
        p = db.execute("SELECT * FROM products WHERE id=?", (tid,)).fetchone()
        if not p:
            continue
        for other in db.execute("SELECT * FROM products WHERE id<>?", (tid,)).fetchall():
            if (other["category"].lower(), other["model"].lower()) == (p["category"].lower(), p["model"].lower()):
                db.execute("UPDATE moves SET product_id=? WHERE product_id=?", (tid, other["id"]))
                db.execute("UPDATE products SET hidden=MIN(hidden,?) WHERE id=?", (other["hidden"], tid))
                db.execute("DELETE FROM products WHERE id=?", (other["id"],))
                combined += 1
    return "Saved. Entries with the same brand and model were combined." if combined else "Saved."


def act(path, f):
    """Run one form action and return a success message."""
    with LOCK:
        db = connect()
        try:
            if path == "/buy":
                buy(db, f.get("category", ""), f.get("type", ""), f.get("model", ""),
                    number(f.get("price"), "dealer price"),
                    number(f.get("qty"), "quantity", True), valid_day(f.get("day", "")))
                msg = "Purchase saved."
            elif path == "/sell":
                pid = number(f.get("pid"), "product", True)
                if not db.execute("SELECT 1 FROM products WHERE id=?", (pid,)).fetchone():
                    raise ValueError("Choose a product.")
                add_move(db, pid, "sell", valid_day(f.get("day", "")),
                         number(f.get("qty"), "quantity", True),
                         number(f.get("price"), "selling price"))
                check(db, pid)
                msg = "Sale saved. Stock reduced."
            elif path == "/delete":
                mid = number(f.get("id"), "entry", True)
                row = db.execute("SELECT product_id FROM moves WHERE id=?", (mid,)).fetchone()
                if not row:
                    raise ValueError("Entry already deleted.")
                db.execute("DELETE FROM moves WHERE id=?", (mid,))
                try:
                    check(db, row[0])
                except ValueError:
                    raise ValueError("Delete the sale first: it used stock from this purchase.")
                if not db.execute("SELECT 1 FROM moves WHERE product_id=?", (row[0],)).fetchone():
                    db.execute("DELETE FROM products WHERE id=?", (row[0],))
                msg = "Entry deleted."
            elif path == "/edit":
                pid = number(f.get("pid"), "product", True)
                low = number(f.get("low"), "alert level", True)
                msg = edit(db, pid, f.get("brand", ""), f.get("type", ""), f.get("model", ""), bool(f.get("all")))
                db.execute("UPDATE products SET low=? WHERE id=?", (low, pid))
            elif path == "/hide":
                pid = number(f.get("pid"), "product", True)
                moves = [dict(m) for m in db.execute("SELECT * FROM moves WHERE product_id=?", (pid,))]
                if replay(moves)[1]:
                    raise ValueError("This model still has stock, so it stays in the list.")
                db.execute("UPDATE products SET hidden=1 WHERE id=?", (pid,))
                msg = "Removed from the list. Its sales and profit are kept."
            elif path == "/remove":
                pid = number(f.get("pid"), "product", True)
                db.execute("DELETE FROM moves WHERE product_id=?", (pid,))
                db.execute("DELETE FROM products WHERE id=?", (pid,))
                msg = "Product and all its entries deleted."
            elif path == "/sample":
                if db.execute("SELECT 1 FROM products").fetchone():
                    raise ValueError("Sample can be added only when the app is empty.")
                today = date.today().isoformat()
                buy(db, "Pioneer", "Audio System", "6850", 24000, 6, today)
                add_move(db, db.execute("SELECT id FROM products").fetchone()[0],
                         "sell", today, 1, 30000)
                msg = "Sample row from your sheet added."
            else:
                raise ValueError("Unknown action.")
            db.commit()
            return msg
        finally:
            db.close()


# ---------------- Excel report ----------------
def xlsx(sheets):
    """sheets = [(name, rows)]; first row is the header."""
    def col(i):
        s = ""
        while i >= 0:
            s = chr(65 + i % 26) + s
            i = i // 26 - 1
        return s

    def cell(ref, v, style):
        if isinstance(v, (int, float)):
            return f'<c r="{ref}" s="{style}"><v>{v}</v></c>'
        text = html.escape("".join(ch for ch in str(v) if ch >= " "), quote=False)
        return f'<c r="{ref}" s="{style}" t="inlineStr"><is><t>{text}</t></is></c>'

    ns = "http://schemas.openxmlformats.org/spreadsheetml/2006/main"
    rel = "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
    pkg = "http://schemas.openxmlformats.org/package/2006"
    main = "application/vnd.openxmlformats-officedocument.spreadsheetml"
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml",
                   f'<Types xmlns="{pkg}/content-types">'
                   '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                   '<Default Extension="xml" ContentType="application/xml"/>'
                   f'<Override PartName="/xl/workbook.xml" ContentType="{main}.sheet.main+xml"/>'
                   f'<Override PartName="/xl/styles.xml" ContentType="{main}.styles+xml"/>'
                   + "".join(f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="{main}.worksheet+xml"/>'
                             for i in range(1, len(sheets) + 1)) + "</Types>")
        z.writestr("_rels/.rels",
                   f'<Relationships xmlns="{pkg}/relationships">'
                   f'<Relationship Id="rId1" Type="{rel}/officeDocument" Target="xl/workbook.xml"/></Relationships>')
        z.writestr("xl/workbook.xml",
                   f'<workbook xmlns="{ns}" xmlns:r="{rel}"><sheets>'
                   + "".join(f'<sheet name="{n}" sheetId="{i}" r:id="rId{i}"/>'
                             for i, (n, _) in enumerate(sheets, 1)) + "</sheets></workbook>")
        z.writestr("xl/_rels/workbook.xml.rels",
                   f'<Relationships xmlns="{pkg}/relationships">'
                   + "".join(f'<Relationship Id="rId{i}" Type="{rel}/worksheet" Target="worksheets/sheet{i}.xml"/>'
                             for i in range(1, len(sheets) + 1))
                   + f'<Relationship Id="rId{len(sheets)+1}" Type="{rel}/styles" Target="styles.xml"/></Relationships>')
        z.writestr("xl/styles.xml",
                   f'<styleSheet xmlns="{ns}"><fonts count="2"><font><sz val="11"/><name val="Calibri"/></font>'
                   '<font><b/><sz val="11"/><name val="Calibri"/></font></fonts>'
                   '<fills count="2"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill></fills>'
                   '<borders count="1"><border/></borders><cellStyleXfs count="1"><xf/></cellStyleXfs>'
                   '<cellXfs count="3"><xf/><xf fontId="1" applyFont="1"/><xf numFmtId="3" applyNumberFormat="1"/></cellXfs>'
                   '</styleSheet>')
        for i, (_, rows) in enumerate(sheets, 1):
            body = "".join(
                f'<row r="{r}">' + "".join(
                    cell(f"{col(c)}{r}", v, 1 if r == 1 else 2 if isinstance(v, (int, float)) else 0)
                    for c, v in enumerate(row)) + "</row>"
                for r, row in enumerate(rows, 1))
            z.writestr(f"xl/worksheets/sheet{i}.xml",
                       f'<worksheet xmlns="{ns}"><cols><col min="1" max="10" width="18" customWidth="1"/></cols>'
                       f'<sheetData>{body}</sheetData></worksheet>')
    return buf.getvalue()


def report():
    db = connect()
    products, history = load(db)
    db.close()
    stock = [["Sl no", "Brand", "Category", "Model", "Bought qty", "Total purchase", "Sold qty",
              "Stock left", "Stock value", "Profit"]]
    stock += [[i, p["category"], p["type"], p["name"], p["bought"], p["total"], p["sold"],
               p["left"], p["stock_value"], p["profit"]] for i, p in enumerate(products, 1)]
    monthly = [["Month", "In qty", "In amount", "Out qty", "Out amount", "Profit"]]
    monthly += [[k, *r.values()] for k, r in months(history).items()]
    buys = [["Date", "Category", "Model", "Qty", "Dealer price", "Amount"]]
    sales = [["Date", "Category", "Model", "Qty", "Selling price", "Amount", "Profit"]]
    for m in reversed(history):
        row = [m["day"], m["type"], m["name"], m["qty"], m["price"], m["amount"]]
        if m["kind"] == "buy":
            buys.append(row)
        else:
            sales.append(row + [m["profit"]])
    return xlsx([("Stock", stock), ("Monthly", monthly), ("Purchases", buys), ("Sales", sales)])


def backup():
    """Everything in the format the iPhone app's "Restore from a backup" reads."""
    db = connect()
    products = [{"id": p["id"], "brand": p["category"], "type": p["type"] or "", "model": p["model"],
                 "low": p["low"], "hidden": bool(p["hidden"])} for p in db.execute("SELECT * FROM products")]
    shift = max([p["id"] for p in products], default=0)   # ids must not repeat
    moves = [{"id": m["id"] + shift, "pid": m["product_id"], "kind": m["kind"], "day": m["day"],
              "qty": m["qty"], "price": m["price"]} for m in db.execute("SELECT * FROM moves")]
    db.close()
    return json.dumps({"app": "my-inventory", "version": 1, "products": products, "moves": moves}).encode()


# ---------------- pages ----------------
def money(v):
    """Indian format: 244000 -> 2,44,000"""
    sign = "-" if v < 0 else ""
    whole, frac = f"{abs(v):.2f}".split(".")
    head, tail = whole[:-3], whole[-3:]
    parts = []
    while head:
        parts.insert(0, head[-2:])
        head = head[:-2]
    text = ",".join(parts + [tail])
    return sign + "₹" + text + ("" if frac == "00" else "." + frac)


e = html.escape

CSS = """
:root{--bg:#f2f4f7;--card:#fff;--ink:#101828;--mute:#667085;--line:#e4e7ec;--brand:#0f6b4f;--soft:#e7f4ef;--warn:#b54708;--warnbg:#fef0c7;--bad:#b42318;--badbg:#fee4e2}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
body{margin:0;font:16px -apple-system,BlinkMacSystemFont,Segoe UI,Roboto,sans-serif;background:var(--bg);color:var(--ink);padding-bottom:calc(86px + env(safe-area-inset-bottom))}
header{display:flex;justify-content:space-between;align-items:center;max-width:1000px;margin:auto;padding:16px 16px 4px;padding-top:calc(16px + env(safe-area-inset-top))}
header h1{margin:0;font-size:28px;letter-spacing:-.5px}
header a{font-size:14px;font-weight:600;color:var(--brand);text-decoration:none;background:var(--soft);padding:9px 14px;border-radius:20px}
main{max-width:1000px;margin:auto;padding:10px 16px}
nav{position:fixed;left:0;right:0;bottom:0;display:flex;justify-content:center;background:rgba(255,255,255,.94);backdrop-filter:blur(12px);-webkit-backdrop-filter:blur(12px);border-top:1px solid var(--line);padding:6px 4px calc(6px + env(safe-area-inset-bottom));z-index:5}
nav a{flex:1;max-width:160px;display:flex;flex-direction:column;align-items:center;gap:3px;font-size:12px;font-weight:600;text-decoration:none;color:var(--mute);padding:6px;border-radius:14px}
nav a.on{color:var(--brand);background:var(--soft)}svg{width:24px;height:24px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
.box{background:var(--card);border-radius:18px;padding:16px;margin-bottom:12px;box-shadow:0 1px 3px rgba(16,24,40,.08)}
h2{font-size:17px;margin:0 0 12px}
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;margin-bottom:12px}
.card{background:var(--card);border-radius:16px;padding:14px;box-shadow:0 1px 3px rgba(16,24,40,.08)}
.card span{display:block;color:var(--mute);font-size:13px}.card b{font-size:21px}
.card.hero{grid-column:1/-1;background:linear-gradient(135deg,#0f6b4f,#0a4434);color:#fff}.card.hero span{color:#c6e7db}.card.hero b{font-size:32px}
input,select,button{width:100%;font:inherit;padding:12px 14px;border:1px solid var(--line);border-radius:12px;background:#fff;color:var(--ink);min-height:48px}
button{background:var(--brand);color:#fff;border:0;font-weight:600;cursor:pointer;align-self:end}
button:active,.tile:active{transform:scale(.96)}
label{font-size:13px;color:var(--mute);font-weight:600}
.f{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px}label input,label select{margin-top:5px}
.step{margin-bottom:12px}
#q{border-radius:14px;box-shadow:0 1px 3px rgba(16,24,40,.08);border:0;margin-bottom:10px}
.ac{position:relative}.ac label{display:block}
.list{position:absolute;left:0;right:0;top:100%;z-index:4;list-style:none;margin:4px 0 0;padding:4px;max-height:250px;overflow-y:auto;background:#fff;border:1px solid var(--line);border-radius:14px;box-shadow:0 12px 30px rgba(16,24,40,.18)}
.list[hidden]{display:none}.list li{padding:13px 12px;border-radius:10px;cursor:pointer;font-weight:600;overflow-wrap:anywhere}
.list li:hover,.list li:active,.list li.on{background:var(--soft);color:var(--brand)}
.filters{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:10px}#count{margin:0 2px 8px;color:var(--mute);font-size:13px}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(155px,1fr));gap:10px}
.tile{display:flex;flex-direction:column;align-items:center;text-align:center;gap:6px;background:var(--card);color:var(--ink);border-radius:20px;padding:16px 10px;min-height:0;font-weight:400;box-shadow:0 1px 3px rgba(16,24,40,.1);align-self:stretch;transition:transform .12s}
.tile[hidden],p[hidden]{display:none}
.tile.go{animation:pop .35s cubic-bezier(.2,.9,.3,1.3) backwards}
@keyframes pop{from{opacity:0;transform:translateY(18px) scale(.85)}}
.icon{width:72px;height:72px;border-radius:22px;display:grid;place-items:center;font-size:30px;font-weight:800;color:#fff}
.tile b{font-size:16px;line-height:1.25;overflow-wrap:anywhere}.tile .sub{font-size:13px;color:var(--mute)}
.badge{font-size:12px;font-weight:700;background:var(--soft);color:var(--brand);border-radius:20px;padding:4px 10px}
.tile.low .badge{background:var(--warnbg);color:var(--warn)}.tile.none .badge{background:var(--badbg);color:var(--bad)}.tile.none .icon{filter:grayscale(1);opacity:.45}
dialog{border:0;padding:20px 18px calc(20px + env(safe-area-inset-bottom));width:100%;max-width:520px;margin:auto auto 0;border-radius:24px 24px 0 0;max-height:90vh;color:var(--ink)}
dialog[open]{animation:up .28s ease-out}@keyframes up{from{transform:translateY(100%)}}
dialog::backdrop{background:rgba(16,24,40,.45)}dialog h2{font-size:21px;margin-bottom:2px}dialog p{margin:0 0 14px;color:var(--mute);font-size:14px}
dl{display:grid;grid-template-columns:1fr auto;gap:8px;margin:0 0 14px}dt{color:var(--mute)}dd{margin:0;text-align:right;font-weight:600}
.close{background:#f2f4f7;color:var(--ink);margin-top:8px}.close.danger{background:var(--badbg);color:var(--bad)}form[hidden]{display:none}
details{margin-bottom:4px}summary{cursor:pointer;font-weight:600;color:var(--brand);padding:10px 0}details form{padding-bottom:6px}
.check{grid-column:1/-1;display:flex;gap:10px;align-items:center}label.check input{width:22px;min-height:22px;margin:0;flex:none}
.note{border-radius:14px;padding:12px 14px;margin-bottom:12px;font-weight:600}.msg{background:var(--soft);color:var(--brand)}.err{background:var(--badbg);color:var(--bad)}.warn{background:var(--warnbg);color:var(--warn)}
.entry{display:flex;align-items:center;gap:12px;padding:12px 0;border-top:1px solid var(--line)}.entry div{flex:1;min-width:0}.entry small{display:block;color:var(--mute)}
.tag{width:42px;height:42px;flex:none;border-radius:12px;display:grid;place-items:center;font-size:12px;font-weight:800;background:var(--soft);color:var(--brand)}.tag.in{background:#eff4ff;color:#1d4ed8}
button.x{width:auto;min-height:36px;padding:6px 10px;background:var(--badbg);color:var(--bad);font-size:13px;align-self:center}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
"""

SUGGEST_JS = r"""
const same=(a,b)=>a.trim().toLowerCase()===b.trim().toLowerCase();
// every typed word must start a word of the name: "p" finds Pioneer, "play" finds Car Auto Play
const starts=(name,typed)=>{
  const parts=name.toLowerCase().split(/[\s-]+/);
  return typed.toLowerCase().split(/\s+/).filter(Boolean).every(w=>parts.some(p=>p.startsWith(w)));
};
function suggest(input,options,picked){
  const list=document.createElement('ul');list.className='list';list.hidden=true;
  input.closest('.ac').append(list);
  const close=()=>list.hidden=true;
  function open(){
    const typed=input.value,all=[...new Set(options())].sort((a,b)=>a.localeCompare(b,undefined,{numeric:true}));
    // a box that already holds a saved name shows the whole list, so it is easy to change
    const first=n=>n.toLowerCase().startsWith(typed.trim().toLowerCase())?0:1;
    const found=all.some(n=>same(n,typed))?all:all.filter(n=>starts(n,typed)).sort((a,b)=>first(a)-first(b));
    list.replaceChildren(...found.map(name=>{
      const li=document.createElement('li');li.textContent=name;
      li.className=same(name,typed)?'on':'';
      li.onclick=()=>{input.value=name;close();picked(name);};
      return li;
    }));
    list.hidden=!found.length;
  }
  list.onmousedown=e=>e.preventDefault();   // keep the box focused while tapping the list
  input.addEventListener('focus',open);input.addEventListener('click',open);
  input.addEventListener('input',open);input.addEventListener('blur',close);
  input.addEventListener('keydown',e=>{
    if(e.key==='Escape')close();
    if(e.key==='Enter'&&!list.hidden&&input.value){e.preventDefault();list.firstChild.click();}
  });
}
"""

JS = r"""
const q=document.getElementById('q'),brandBox=document.getElementById('fb'),typeBox=document.getElementById('ft');
const tiles=[...document.querySelectorAll('.tile')],params=new URLSearchParams(location.search);
brandBox.value=params.get('b')||'';typeBox.value=params.get('t')||'';
// a full saved name filters exactly; a few letters filter by how words start
const fits=(value,typed,all)=>!typed.trim()||(all.some(n=>same(n,typed))?same(value,typed):starts(value,typed));
const brands=tiles.map(t=>t.dataset.b),types=tiles.map(t=>t.dataset.type);
function filter(){
  const words=q.value.toLowerCase().split(/\s+/).filter(Boolean);let n=0;
  tiles.forEach(t=>{
    const d=t.dataset,text=(d.name+' '+d.type).toLowerCase();
    const show=fits(d.b,brandBox.value,brands)&&fits(d.type,typeBox.value,types)&&words.every(w=>text.includes(w));
    t.hidden=!show;t.classList.remove('go');
    if(show){void t.offsetWidth;t.style.animationDelay=Math.min(n++,20)*30+'ms';t.classList.add('go');}
  });
  document.getElementById('count').textContent=n+(n===1?' model':' models');
  document.getElementById('empty').hidden=n>0;
}
suggest(brandBox,()=>brands,()=>{typeBox.value='';q.value='';brandBox.blur();filter();});
suggest(typeBox,()=>tiles.filter(t=>fits(t.dataset.b,brandBox.value,brands)).map(t=>t.dataset.type),()=>{typeBox.blur();filter();});
brandBox.oninput=typeBox.oninput=q.oninput=filter;
const sheet=document.getElementById('sheet');
tiles.forEach(t=>t.onclick=()=>{
  const d=t.dataset;
  sheet.querySelectorAll('[data-fill]').forEach(x=>x.textContent=d[x.dataset.fill]);
  sheet.querySelectorAll('input[name=pid]').forEach(x=>x.value=d.id);
  sheet.querySelectorAll('input[name=b]').forEach(x=>x.value=brandBox.value);
  sheet.querySelectorAll('input[name=t]').forEach(x=>x.value=typeBox.value);
  const kind=sheet.querySelector('input[name=type]');
  if(kind){
    kind.value=d.type;sheet.querySelector('input[name=brand]').value=d.b;
    sheet.querySelector('input[name=model]').value=d.model;
    sheet.querySelector('input[name=all]').checked=false;sheet.querySelector('details').open=false;
  }
  const qty=sheet.querySelector('input[name=qty]');
  if(qty){qty.max=d.left;qty.value=1;sheet.querySelector('input[name=price]').value=d.last;}
  const low=sheet.querySelector('input[name=low]');if(low)low.value=d.low;
  const hide=sheet.querySelector('#hide');if(hide)hide.hidden=d.left!=='0';
  sheet.showModal();
});
sheet.querySelector('button[type=button].close').onclick=()=>sheet.close();
sheet.onclick=e=>{if(e.target===sheet)sheet.close();};
filter();
"""

ICONS = {
    "/": '<path d="M3 7l9-4 9 4v10l-9 4-9-4z M3 7l9 4 9-4 M12 11v10"/>',
    "/buy": '<circle cx="12" cy="12" r="9"/><path d="M12 8v8M8 12h8"/>',
    "/sell": '<path d="M5 8h14l-1 12H6z M9 8a3 3 0 016 0"/>',
    "/month": '<path d="M4 20h16 M7 16v-5 M12 16V5 M17 16v-8"/>',
}


def cards(items, hero=None):
    big = f'<div class="card hero"><span>{hero[0]}</span><b>{hero[1]}</b></div>' if hero else ""
    return '<div class="cards">' + big + "".join(
        f'<div class="card"><span>{k}</span><b>{v}</b></div>' for k, v in items) + "</div>"


def hue(text):
    """Each brand keeps its own icon colour."""
    return sum(ord(c) * (i + 7) for i, c in enumerate(text.lower())) * 47 % 360


def picker(products, sheet):
    """Search box, brand buttons and large tiles. Tapping a tile opens the sheet."""
    tiles = ""
    for p in products:
        state = "none" if not p["left"] else "low" if p["left"] <= p["low"] else ""
        badge = "Out of stock" if not p["left"] else f'{p["left"]} in stock'
        last = p["last_sell"]
        dealer = ", ".join(f"{money(k)} × {v}" for k, v in p["prices"].items())
        data = {"id": p["id"], "b": p["category"], "type": p["type"], "name": p["name"],
                "model": p["name"][len(p["category"]) + 1:], "left": p["left"], "low": p["low"],
                "last": "" if last is None else f"{last:g}" if last < 1e6 else f"{last:.0f}",
                "dealer": dealer, "bought": p["bought"], "total": money(p["total"]), "sold": p["sold"],
                "selling": "-" if last is None else money(last), "profit": money(p["profit"])}
        attrs = " ".join(f'data-{k}="{e(str(v))}"' for k, v in data.items())
        tiles += (f'<button class="tile {state}" {attrs}>'
                  f'<span class="icon" style="background:hsl({hue(p["category"])},55%,42%)">{e(p["category"][:1].upper())}</span>'
                  f'<b>{e(p["name"])}</b><span class="sub">{e(p["type"])}</span><span class="badge">{badge}</span></button>')
    def box(label, ident):
        return (f'<div class="ac"><label>{label}<input id="{ident}" type="search" placeholder="All" '
                f'autocomplete="off"></label></div>')

    return (f'<div class="filters">{box("Brand", "fb")}{box("Category", "ft")}</div>'
            f'<input id="q" type="search" placeholder="Search model number" autocomplete="off">'
            f'<p id="count"></p><div class="grid">{tiles}</div>'
            f'<p id="empty" hidden>No matching model.</p>'
            f'<dialog id="sheet">{sheet}<button type="button" class="close">Close</button></dialog>'
            f"<script>{SUGGEST_JS}{JS}</script>")


def page_stock(products, q):
    if not products:
        return ('<div class="box"><h2>No stock yet</h2><form method="post" action="/sample">'
                "<button>Try with the row from my sheet</button></form></div>")
    listed = [p for p in products if not p["hidden"]]
    low = sum(p["left"] <= p["low"] for p in listed)
    out = cards([("Total purchase", money(sum(p["total"] for p in products))),
                 ("Profit so far", money(sum(p["profit"] for p in products))),
                 ("Pieces left", sum(p["left"] for p in products)),
                 ("Low stock models", low)],
                hero=("Stock value", money(sum(p["stock_value"] for p in products))))
    rows = "".join(f'<dt>{label}</dt><dd data-fill="{key}"></dd>' for label, key in [
        ("Dealer price", "dealer"), ("Quantity bought", "bought"), ("Total", "total"), ("Sales", "sold"),
        ("Stock left", "left"), ("Selling price", "selling"), ("Profit", "profit")])
    sheet = (f'<h2 data-fill="name"></h2><p data-fill="type"></p><dl>{rows}</dl><details><summary>Edit brand, category, model or alert</summary>'
             '<form class="f" method="post" action="/edit" onsubmit="return confirm(\'Save these changes? If the same brand and model already exists, the two are combined.\')">'
             '<input type="hidden" name="pid">'
             '<label>Brand<input name="brand" required autocomplete="off"></label>'
             '<label>Category<input name="type" autocomplete="off"></label>'
             '<label>Model number<input name="model" required autocomplete="off"></label>'
             '<label>Low stock alert at<input name="low" type="number" min="0" required></label>'
             '<label class="check"><input type="checkbox" name="all" value="1">Fix this brand or category on all other models too</label>'
             '<button>Save changes</button></form></details>'
             '<form id="hide" method="post" action="/hide"><input type="hidden" name="pid">'
             '<input type="hidden" name="b"><input type="hidden" name="t">'
             '<button class="close">Sold out: remove from list</button></form>'
             '<form method="post" action="/remove" onsubmit="return confirm(\'Delete this product with all its '
             'purchases and sales? Monthly profit will change.\')"><input type="hidden" name="pid">'
             '<button class="close danger">Added by mistake: delete</button></form>')
    # low and out-of-stock models come first, emptiest at the top; the rest stay A to Z
    ordered = sorted(listed, key=lambda p: (0, p["left"]) if p["left"] <= p["low"] else (1, 0))
    return out + picker(ordered, sheet)


def page_sell(products):
    products = [p for p in products if p["left"]]
    if not products:
        return '<div class="box">No stock to sell. Add a purchase first.</div>'
    sheet = f"""<h2 data-fill="name"></h2><p><span data-fill="type"></span> · <span data-fill="left"></span> in stock · dealer price <span data-fill="dealer"></span></p>
    <form class="f" method="post" action="/sell"><input type="hidden" name="pid"><input type="hidden" name="b"><input type="hidden" name="t">
    <label>Quantity<input name="qty" type="number" inputmode="numeric" min="1" required></label>
    <label>Selling price / piece<input name="price" type="number" inputmode="decimal" min="0" step="any" required></label>
    <label>Date<input name="day" type="date" value="{date.today()}" required></label>
    <button>Save sale</button></form>"""
    return picker(products, sheet)


BUY_JS = """
const f=document.getElementById('buy'),data=JSON.parse(document.getElementById('data').textContent);
const next=name=>()=>f[name].focus();
suggest(f.category,()=>data.items.map(p=>p.b),()=>{f.model.value='';next('type')();});
suggest(f.type,()=>data.types.concat(data.items.map(p=>p.t).filter(Boolean)),()=>{f.model.value='';next('model')();});
suggest(f.model,()=>data.items.filter(p=>same(p.b,f.category.value)&&(!f.type.value.trim()||same(p.t,f.type.value))).map(p=>p.m),next('price'));
"""


def page_buy(products):
    data = {"types": TYPES, "items": [
        {"b": p["category"], "t": "" if p["type"] == OTHER else p["type"],
         "m": p["name"][len(p["category"]) + 1:]} for p in products]}
    blob = json.dumps(data).replace("<", "\\u003c")

    def step(label, name, example):
        return (f'<div class="step ac"><label>{label}<input name="{name}" placeholder="{example}" '
                f'autocomplete="off" required></label></div>')

    return ('<div class="box"><h2>Stock coming in</h2><form id="buy" method="post" action="/buy">'
            + step("1. Brand", "category", "Type P for Pioneer")
            + step("2. Category", "type", "Type A for Audio System")
            + step("3. Model number", "model", "6850")
            + f"""<div class="f">
    <label>Dealer price / piece<input name="price" type="number" inputmode="decimal" min="0" step="any" required></label>
    <label>Quantity<input name="qty" type="number" inputmode="numeric" min="1" required></label>
    <label>Date<input name="day" type="date" value="{date.today()}" required></label>
    <button>Save purchase</button></div></form></div>
<script type="application/json" id="data">{blob}</script><script>{SUGGEST_JS}{BUY_JS}</script>""")


def page_month(history, q):
    data = months(history)
    this = date.today().isoformat()[:7]
    keys = sorted(set(data) | {this}, reverse=True)
    m = q.get("m") if q.get("m") in keys else this
    r = data.get(m, dict(in_qty=0, in_amt=0, out_qty=0, out_amt=0, profit=0))
    options = "".join(
        f'<option value="{k}"{" selected" if k == m else ""}>{date.fromisoformat(k + "-01"):%B %Y}</option>'
        for k in keys)
    out = (f'<div class="box"><form method="get" action="/month"><select name="m" aria-label="Month" '
           f'onchange="this.form.submit()">{options}</select></form></div>')
    out += cards([("Came in (pieces)", r["in_qty"]), ("Purchase amount", money(r["in_amt"])),
                  ("Went out (pieces)", r["out_qty"]), ("Sales amount", money(r["out_amt"]))],
                 hero=("Profit this month", money(r["profit"])))
    rows = ""
    for x in history:
        if x["day"].startswith(m):
            coming = x["kind"] == "buy"
            profit = "" if coming else f' · profit {money(x["profit"])}'
            rows += (f'<div class="entry"><span class="tag {"in" if coming else ""}">{"IN" if coming else "OUT"}</span>'
                     f'<div><b>{e(x["name"])}</b><small>{e(x["type"])}</small><small>{date.fromisoformat(x["day"]):%d %b} · {x["qty"]} × {money(x["price"])}'
                     f' = {money(x["amount"])}{profit}</small></div>'
                     f'<form method="post" action="/delete" onsubmit="return confirm(\'Delete this entry?\')">'
                     f'<input type="hidden" name="id" value="{x["id"]}"><button class="x">Delete</button></form></div>')
    return out + f'<div class="box"><h2>Entries</h2>{rows or "Nothing this month."}</div>'


def render(path, q):
    db = connect()
    products, history = load(db)
    db.close()
    body = {"/": lambda: page_stock(products, q), "/buy": lambda: page_buy(products),
            "/sell": lambda: page_sell(products), "/month": lambda: page_month(history, q)}[path]()
    tabs = [("/", "Stock"), ("/buy", "Purchase"), ("/sell", "Sale"), ("/month", "Monthly")]
    nav = "".join(f'<a href="{u}" class="{"on" if u == path else ""}"><svg viewBox="0 0 24 24">{ICONS[u]}</svg>{t}</a>'
                  for u, t in tabs)
    note = "".join(f'<div class="note {c}">{e(q[k])}</div>' for k, c in (("ok", "msg"), ("error", "err")) if q.get(k))
    low = [p["name"] for p in products if p["left"] <= p["low"] and not p["hidden"]]
    if low and path == "/":
        more = f" and {len(low) - 4} more" if len(low) > 4 else ""
        note += f'<div class="note warn">⚠ Low stock: {e(", ".join(low[:4]))}{more}</div>'
    title = dict(tabs)[path]
    return ('<!doctype html><meta charset="utf-8"><title>My Inventory</title>'
            '<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">'
            '<meta name="apple-mobile-web-app-capable" content="yes">'
            f'<style>{CSS}</style><header><h1>{title}</h1><span><a href="/backup.json">Backup</a> <a href="/report.xlsx">Excel report</a></span></header>'
            f"<main>{note}{body}</main><nav>{nav}</nav>")


class Handler(BaseHTTPRequestHandler):
    def send(self, status, body=b"", kind="text/html; charset=utf-8", headers=()):
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        for k, v in headers:
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        url = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(url.query).items()}
        if url.path == "/report.xlsx":
            self.send(200, report(), "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                      [("Content-Disposition", f'attachment; filename="inventory_{date.today()}.xlsx"')])
        elif url.path == "/backup.json":
            self.send(200, backup(), "application/json",
                      [("Content-Disposition", f'attachment; filename="inventory-backup-{date.today()}.json"')])
        elif url.path in ("/", "/buy", "/sell", "/month"):
            self.send(200, render(url.path, q).encode())
        else:
            self.send(404, b"Not found")

    def do_POST(self):
        origin = self.headers.get("Origin")
        if origin and urlparse(origin).netloc != self.headers.get("Host"):
            return self.send(403, b"Blocked")
        length = min(int(self.headers.get("Content-Length", 0)), 10000)
        form = {k: v[0] for k, v in parse_qs(self.rfile.read(length).decode()).items()}
        back = {"/buy": "/buy", "/sell": "/sell", "/delete": "/month"}.get(self.path, "/")
        try:
            target = f"{back}?ok={quote(act(self.path, form))}"
        except ValueError as err:
            target = f"{back}?error={quote(str(err))}"
        for key in ("b", "t"):   # stay on the brand and category that were selected
            if form.get(key):
                target += f"&{key}={quote(form[key])}"
        self.send(303, headers=[("Location", target)])

    def log_message(self, *args):
        pass


def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))
        return s.getsockname()[0]
    except OSError:
        return "YOUR-COMPUTER-IP"
    finally:
        s.close()


if __name__ == "__main__":
    init_db()
    phone = "phone" in sys.argv[1:]
    server = ThreadingHTTPServer(("0.0.0.0" if phone else "127.0.0.1", PORT), Handler)
    print(f"Open on this computer: http://127.0.0.1:{PORT}")
    if phone:
        print(f"Open on your iPhone:   http://{lan_ip()}:{PORT}   (use only on your home/office Wi-Fi)")
    print("Press Ctrl+C to stop.")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")

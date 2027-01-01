from pathlib import Path
import sqlite3
import csv
import json
from datetime import datetime

ROOT = Path.home() / "lucentghost"
DATA = ROOT / "data"
RECEIPTS = ROOT / "receipts"
SAVES = ROOT / "saves"
DB_PATH = ROOT / "lucentghost.db"

SEED_ROWS = [
    ["Doom 2 the Way id Did","Various","Bethesda Mods","MAP01","Entryway Echo",32,0,1,8,2,2,1,0,0,0,1,0,0,0,"classic readable opener"],
    ["Doom 2 the Way id Did","Various","Bethesda Mods","MAP07","Dead Simplex",32,0,7,11,3,3,1,1,0,0,1,0,0,0,"arena but fair"],
    ["100 Line Massacre","Various","Bethesda Mods","MAP03","Short Fuse",35,0,3,6,2,1,1,0,0,0,1,0,0,0,"compact challenge map"],
    ["100 Line Massacre","Various","Bethesda Mods","MAP12","Tight Circuit",35,0,12,9,3,2,1,0,0,0,1,0,0,1,"small but technical"],
    ["Jenesis","Jimmy","Bethesda Mods","MAP02","Green Divide",32,0,2,10,3,2,1,0,0,0,1,0,0,0,"balanced early map"],
    ["Jenesis","Jimmy","Bethesda Mods","MAP09","Hintercore",32,0,9,14,4,3,1,1,0,0,1,0,0,0,"mid-tier pressure"],
    ["Valiant","Skillsaw","Bethesda Mods","MAP01","Arrival Vector",32,0,1,9,3,2,1,0,0,0,1,0,0,0,"aggressive opener"],
    ["Valiant","Skillsaw","Bethesda Mods","MAP06","Fire Trial",32,0,6,13,4,2,1,1,0,0,0,1,0,0,"faster combat"],
    ["TNT Revilution","Various","Bethesda Mods","MAP01","Steel Horizon",32,0,1,10,3,2,1,0,0,0,1,0,0,0,"TNT-style opener"],
    ["TNT Revilution","Various","Bethesda Mods","MAP05","Processing Yard",32,0,5,13,4,3,1,0,0,1,1,0,0,0,"light puzzle emphasis"],
    ["Going Down","Mouldy","Bethesda Mods","MAP02","Claustro Unit",32,0,2,8,4,1,0,1,0,0,0,0,1,1,"harder blind read"],
    ["Going Down","Mouldy","Bethesda Mods","MAP07","Pressure Shaft",32,0,7,12,5,1,0,1,1,0,0,0,1,1,"spike round"],
    ["Eviternity","Various","Bethesda Mods","MAP01","Genesis",34,0,1,11,3,3,1,0,0,0,0,1,0,0,"polished opener"],
    ["Eviternity","Various","Bethesda Mods","MAP10","Marble Bloom",34,0,10,16,4,4,1,1,0,0,0,1,0,0,"bigger secret potential"],
    ["Ancient Aliens","Skillsaw","Bethesda Mods","MAP01","Toxic Dawn",32,0,1,10,3,2,1,0,0,0,0,0,0,1,"stylized but fair"],
    ["Ancient Aliens","Skillsaw","Bethesda Mods","MAP05","Neon Tomb",32,0,5,14,4,3,1,1,0,0,0,0,0,1,"identity-heavy"],
    ["Interception II","Various","Bethesda Mods","MAP03","Long Approach",31,0,3,17,4,3,1,0,0,1,1,0,0,0,"longer anchor map"],
    ["Uprising","Various","Bethesda Mods","MAP02","Flashpoint",32,0,2,12,4,2,1,1,0,0,1,0,0,1,"custom combat feel"],
    ["Amalgoom","Various","Bethesda Mods","MAP04","Fusion Plant",32,0,4,11,3,2,1,0,0,0,1,0,1,0,"doom 1/2 hybrid feel"],
    ["DTWiD Lost Episodes","Various","Bethesda Mods","E1M3","Refinery",55,1,3,9,2,2,1,0,0,0,1,0,0,0,"episode-style secret hunt"],
]

SCHEMA = """
CREATE TABLE IF NOT EXISTS maps (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    wad_name TEXT NOT NULL,
    wad_author TEXT,
    source TEXT,
    map_code TEXT NOT NULL,
    map_name TEXT,
    slots_total INTEGER,
    episode INTEGER,
    level_num INTEGER,
    estimated_minutes INTEGER DEFAULT 10,
    difficulty_rating INTEGER DEFAULT 3,
    secrets INTEGER DEFAULT 0,
    blind_friendly INTEGER DEFAULT 1,
    arena_heavy INTEGER DEFAULT 0,
    slaughtery INTEGER DEFAULT 0,
    puzzle_heavy INTEGER DEFAULT 0,
    techbase INTEGER DEFAULT 0,
    hellish INTEGER DEFAULT 0,
    city INTEGER DEFAULT 0,
    experimental INTEGER DEFAULT 0,
    notes TEXT
);

CREATE UNIQUE INDEX IF NOT EXISTS idx_unique_map
ON maps (wad_name, map_code);

CREATE TABLE IF NOT EXISTS runs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    run_type TEXT NOT NULL,
    seed INTEGER,
    payload_json TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS receipts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    module TEXT NOT NULL,
    trace TEXT NOT NULL,
    payload_json TEXT NOT NULL
);
"""

def ensure_dirs():
    for p in [ROOT, DATA, RECEIPTS, SAVES]:
        p.mkdir(parents=True, exist_ok=True)

def init_db():
    conn = sqlite3.connect(DB_PATH)
    conn.executescript(SCHEMA)
    conn.commit()
    conn.close()

def s
mkdir -p ~/lucentghost_bootstrap
cd ~/lucentghost_bootstrap
rm -f bootstrap_lucentghost.py
: > bootstrap_lucentghost.py
cat >> bootstrap_lucentghost.py <<'PY1'
from pathlib import Path
import sqlite3
import csv
import json
from datetime import datetime

ROOT = Path.home() / "lucentghost"
DATA = ROOT / "data"
RECEIPTS = ROOT / "receipts"
SAVES = ROOT / "saves"
DB_PATH = ROOT / "lucentghost.db"

SEED_ROWS = [
    ["Doom 2 the Way id Did","Various","Bethesda Mods","MAP01","Entryway Echo",32,0,1,8,2,2,1,0,0,0,1,0,0,0,"classic readable opener"],
    ["Doom 2 the Way id Did","Various","Bethesda Mods","MAP07","Dead Simplex",32,0,7,11,3,3,1,1,0,0,1,0,0,0,"arena but fair"],
    ["100 Line Massacre","Various","Bethesda Mods","MAP03","Short Fuse",35,0,3,6,2,1,1,0,0,0,1,0,0,0,"compact challenge map"],
    ["100 Line Massacre","Various","Bethesda Mods","MAP12","Tight Circuit",35,0,12,9,3,2,1,0,0,0,1,0,0,1,"small but technical"],
    ["Jenesis","Jimmy","Bethesda Mods","MAP02","Green Divide",32,0,2,10,3,2,1,0,0,0,1,0,0,0,"balanced early map"],
]
SEED_ROWS += [
    ["Jenesis","Jimmy","Bethesda Mods","MAP09","Hintercore",32,0,9,14,4,3,1,1,0,0,1,0,0,0,"mid-tier pressure"],
    ["Valiant","Skillsaw","Bethesda Mods","MAP01","Arrival Vector",32,0,1,9,3,2,1,0,0,0,1,0,0,0,"aggressive opener"],
    ["Valiant","Skillsaw","Bethesda Mods","MAP06","Fire Trial",32,0,6,13,4,2,1,1,0,0,0,1,0,0,"faster combat"],
    ["TNT Revilution","Various","Bethesda Mods","MAP01","Steel Horizon",32,0,1,10,3,2,1,0,0,0,1,0,0,0,"TNT-style opener"],
    ["TNT Revilution","Various","Bethesda Mods","MAP05","Processing Yard",32,0,5,13,4,3,1,0,0,1,1,0,0,0,"light puzzle emphasis"],
    ["Going Down","Mouldy","Bethesda Mods","MAP02","Claustro Unit",32,0,2,8,4,1,0,1,0,0,0,0,1,1,"harder blind read"],
    ["Going Down","Mouldy","Bethesda Mods","MAP07","Pressure Shaft",32,0,7,12,5,1,0,1,1,0,0,0,1,1,"spike round"],
    ["Eviternity","Various","Bethesda Mods","MAP01","Genesis",34,0,1,11,3,3,1,0,0,0,0,1,0,0,"polished opener"],
]
SEED_ROWS += [
    ["Eviternity","Various","Bethesda Mods","MAP10","Marble Bloom",34,0,10,16,4,4,1,1,0,0,0,1,0,0,"bigger secret potential"],
    ["Ancient Aliens","Skillsaw","Bethesda Mods","MAP01","Toxic Dawn",32,0,1,10,3,2,1,0,0,0,0,0,0,1,"stylized but fair"],
    ["Ancient Aliens","Skillsaw","Bethesda Mods","MAP05","Neon Tomb",32,0,5,14,4,3,1,1,0,0,0,0,0,1,"identity-heavy"],
    ["Interception II","Various","Bethesda Mods","MAP03","Long Approach",31,0,3,17,4,3,1,0,0,1,1,0,0,0,"longer anchor map"],
    ["Uprising","Various","Bethesda Mods","MAP02","Flashpoint",32,0,2,12,4,2,1,1,0,0,1,0,0,1,"custom combat feel"],
    ["Amalgoom","Various","Bethesda Mods","MAP04","Fusion Plant",32,0,4,11,3,2,1,0,0,0,1,0,1,0,"doom 1/2 hybrid feel"],
    ["DTWiD Lost Episodes","Various","Bethesda Mods","E1M3","Refinery",55,1,3,9,2,2,1,0,0,0,1,0,0,0,"episode-style secret hunt"],
]

SCHEMA = """
CREATE TABLE IF NOT EXISTS maps (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    wad_name TEXT NOT NULL,
    wad_author TEXT,
    source TEXT,
    map_code TEXT NOT NULL,
    map_name TEXT,
    slots_total INTEGER,
    episode INTEGER,
    level_num INTEGER,
    estimated_minutes INTEGER DEFAULT 10,
    difficulty_rating INTEGER DEFAULT 3,
    secrets INTEGER DEFAULT 0,
    blind_friendly INTEGER DEFAULT 1,
    arena_heavy INTEGER DEFAULT 0,
    slaughtery INTEGER DEFAULT 0,
    puzzle_heavy INTEGER DEFAULT 0,
    techbase INTEGER DEFAULT 0,
    hellish INTEGER DEFAULT 0,
    city INTEGER DEFAULT 0,
    experimental INTEGER DEFAULT 0,
    notes TEXT
);
CREATE UNIQUE INDEX IF NOT EXISTS idx_unique_map
ON maps (wad_name, map_code);
CREATE TABLE IF NOT EXISTS runs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    run_type TEXT NOT NULL,
    seed INTEGER,
    payload_json TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS receipts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    module TEXT NOT NULL,
    trace TEXT NOT NULL,
    payload_json TEXT NOT NULL
);
"""
def ensure_dirs():
    for p in [ROOT, DATA, RECEIPTS, SAVES]:
        p.mkdir(parents=True, exist_ok=True)

def init_db():
    conn = sqlite3.connect(DB_PATH)
    conn.executescript(SCHEMA)
    conn.commit()
    conn.close()

def seed_csv():
    csv_path = DATA / "seed_maps.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow([
            "wad_name","wad_author","source","map_code","map_name",
            "slots_total","episode","level_num","estimated_minutes",
            "difficulty_rating","secrets","blind_friendly",
            "arena_heavy","slaughtery","puzzle_heavy",
            "techbase","hellish","city","experimental","notes"
        ])
        writer.writerows(SEED_ROWS)

def import_seed():
    conn = sqlite3.connect(DB_PATH)
    cur = conn.cursor()
    cur.execute("DELETE FROM maps")
    with (DATA / "seed_maps.csv").open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for row in reader:
            cur.execute("""
                INSERT OR REPLACE INTO maps (
                    wad_name, wad_author, source, map_code, map_name,
                    slots_total, episode, level_num, estimated_minutes,
                    difficulty_rating, secrets, blind_friendly,
                    arena_heavy, slaughtery, puzzle_heavy,
                    techbase, hellish, city, experimental, notes
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """, (
                row["wad_name"], row["wad_author"], row["source"], row["map_code"], row["map_name"],
                int(row["slots_total"]), int(row["episode"]), int(row["level_num"]), int(row["estimated_minutes"]),
                int(row["difficulty_rating"]), int(row["secrets"]), int(row["blind_friendly"]),
                int(row["arena_heavy"]), int(row["slaughtery"]), int(row["puzzle_heavy"]),
                int(row["techbase"]), int(row["hellish"]), int(row["city"]), int(row["experimental"]), row["notes"]
            ))
    conn.commit()
    conn.close()
APP = r'''#!/usr/bin/env python3
from pathlib import Path
import sqlite3, json, random, textwrap
from datetime import datetime

ROOT = Path(__file__).resolve().parent
DB_PATH = ROOT / "lucentghost.db"
RECEIPTS = ROOT / "receipts"

def box(title):
    print("=" * 50)
    print(title.center(50))
    print("=" * 50)

def fetch_maps(where="", params=()):
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    cur = conn.cursor()
    q = "SELECT * FROM maps"
    if where:
        q += " WHERE " + where
    cur.execute(q, params)
    rows = cur.fetchall()
    conn.close()
    return rows

def save_run(run_type, seed, payload):
    conn = sqlite3.connect(DB_PATH)
    conn.execute("INSERT INTO runs (created_at, run_type, seed, payload_json) VALUES (?, ?, ?, ?)",
                 (datetime.utcnow().isoformat(), run_type, seed, json.dumps(payload)))
    conn.commit()
    conn.close()

def rand777():
    seed = random.randint(100000, 999999)
    rng = random.Random(seed)
    rows = fetch_maps("blind_friendly = 1 AND estimated_minutes <= 14 AND difficulty_rating <= 4")
    picks = rng.sample(rows, min(7, len(rows)))
    payload = [{"wad": r["wad_name"], "map": r["map_code"], "name": r["map_name"],
                "minutes": r["estimated_minutes"], "difficulty": r["difficulty_rating"],
                "secrets": r["secrets"]} for r in picks]
    save_run("777", seed, payload)
    box("777 CHALLENGE")
    print(f"Seed: {seed}")
    print("Rules: 7 maps / 7 deaths max\\n")
    for i, p in enumerate(payload, 1):
        print(f"{i}. {p['wad']} - {p['map']} - {p['name']}")
        print(f"   est_min={p['minutes']} diff={p['difficulty']} secrets={p['secrets']}")
    print()

def pantheon():
    seed = random.randint(100000, 999999)
    rng = random.Random(seed)
    rows = fetch_maps("difficulty_rating <= 4")
    picks = rng.sample(rows, min(14, len(rows)))
    secrets = sum(r["secrets"] for r in picks)
    payload = [{"wad": r["wad_name"], "map": r["map_code"], "name": r["map_name"],
                "minutes": r["estimated_minutes"], "difficulty": r["difficulty_rating"],
                "secrets": r["secrets"]} for r in picks]
    save_run("12-14-17-21", seed, payload)
    box("12 - 14 - 17 - 21 ULTRA-PANTHEON")
    print(f"Seed: {seed}")
    print("Rules: 12 WADs / 14 maps / 17 lives / 21 total secrets")
    print(f"Prototype secret total from generated pool: {secrets}\\n")
    for i, p in enumerate(payload, 1):
        print(f"{i}. {p['wad']} - {p['map']} - {p['name']}")
        print(f"   est_min={p['minutes']} diff={p['difficulty']} secrets={p['secrets']}")
    print()

def wad_list():
    rows = fetch_maps()
    names = sorted({r["wad_name"] for r in rows})
    box("WAD LIST")
    for i, name in enumerate(names, 1):
        print(f"{i}. {name}")
    print()
def hillgen():
    trace = f"hg-{datetime.utcnow().strftime('%Y%m%d-%H%M%S')}"
    payload = {
        "module": "hillgenpro",
        "version": "0.1",
        "trace": trace,
        "verdict": "Likely",
        "payload": {
            "summary": "Generated prototype hill structure",
            "dimensions": 8,
            "basis_family": "orthogonal-demo",
            "falsifiability_note": "Prototype receipt only."
        }
    }
    out = RECEIPTS / f"{trace}.json"
    out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    conn = sqlite3.connect(DB_PATH)
    conn.execute("INSERT INTO receipts (created_at, module, trace, payload_json) VALUES (?, ?, ?, ?)",
                 (datetime.utcnow().isoformat(), "hillgenpro", trace, json.dumps(payload)))
    conn.commit()
    conn.close()
    box("HILLGENPRO")
    print("Receipt written:")
    print(out)
    print()

def anathema():
    box("EMPYREAN WINTER: ANATHEMA")
    print("You stand in the corridor beneath the buried station.")
    print("The concrete hum is low. Snowlight leaks through a ceiling seam.\\n")
    print("[1] Proceed to inspection gate")
    print("[2] Review incident log")
    print("[3] Return\\n")

def lucent_c():
    box("LUCENT-C")
    print("Select voice:")
    print("1. mythic-technical-kjv-lite")
    print("2. anathema-neutral-corporate")
    mode = input("> ").strip()
    while True:
        cmd = input("lucent-c> ").strip()
        if cmd in {"exit", "quit"}:
            break
        if mode == "1":
            print(f"Verily, the command hath been received: {cmd}")
        else:
            print(f"Command received: {cmd}")
    print()

def app_main():
    while True:
        box("LUCENTGHOST v0.1")
        print("[1] Map Randomizer: 777")
        print("[2] Map Randomizer: 12-14-17-21")
        print("[3] List WADs")
        print("[4] HillGenPro receipt demo")
        print("[5] Empyrean Winter: Anathema")
        print("[6] Lucent-C")
        print("[0] Exit")
        choice = input("Select: ").strip()
        if choice == "1":
            rand777(); input("Enter to continue...")
        elif choice == "2":
            pantheon(); input("Enter to continue...")
        elif choice == "3":
            wad_list(); input("Enter to continue...")
        elif choice == "4":
            hillgen(); input("Enter to continue...")
        elif choice == "5":
            anathema(); input("Enter to continue...")
        elif choice == "6":
            lucent_c()
        elif choice == "0":
            break
        else:
            print("Invalid selection.")

if __name__ == "__main__":
    app_main()
'''

def write_files():
    (ROOT / "README.md").write_text("LucentGhost Prototype v0.1\n", encoding="utf-8")
    (ROOT / "lucentghost.py").write_text(APP, encoding="utf-8")
    (ROOT / "launch.sh").write_text("#!/bin/sh\npython3 lucentghost.py\n", encoding="utf-8")

def main():
    ensure_dirs()
    init_db()
    seed_csv()
    import_seed()
    write_files()
    print("LucentGhost prototype created at:")
    print(ROOT)
    print("Next: cd ~/lucentghost && python3 lucentghost.py")

if __name__ == "__main__":
    main()

from pathlib import Path
import sqlite3, json, random
from datetime import datetime

ROOT = Path(__file__).resolve().parent
DB = ROOT / "lucentghost.db"
RECEIPTS = ROOT / "receipts"

SEED_ROWS = [
    ("Doom 2 the Way id Did","MAP01","Entryway Echo",8,2,2,1),
    ("Doom 2 the Way id Did","MAP07","Dead Simplex",11,3,3,1),
    ("100 Line Massacre","MAP03","Short Fuse",6,2,1,1),
    ("100 Line Massacre","MAP12","Tight Circuit",9,3,2,1),
    ("Jenesis","MAP02","Green Divide",10,3,2,1),
    ("Jenesis","MAP09","Hintercore",14,4,3,1),
    ("Valiant","MAP01","Arrival Vector",9,3,2,1),
    ("Valiant","MAP06","Fire Trial",13,4,2,1),
    ("TNT Revilution","MAP01","Steel Horizon",10,3,2,1),
    ("TNT Revilution","MAP05","Processing Yard",13,4,3,1),
    ("Going Down","MAP02","Claustro Unit",8,4,1,0),
    ("Eviternity","MAP01","Genesis",11,3,3,1),
    ("Ancient Aliens","MAP01","Toxic Dawn",10,3,2,1),
    ("Interception II","MAP03","Long Approach",17,4,3,1),
]

def box(title):
    print("=" * 50)
    print(title.center(50))
    print("=" * 50)

def init_db():
    RECEIPTS.mkdir(exist_ok=True)
    conn = sqlite3.connect(DB)
    first_start = not conn.execute(
        "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'maps'").fetchone()
    conn.execute("""
    CREATE TABLE IF NOT EXISTS maps (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        wad_name TEXT,
        map_code TEXT,
        map_name TEXT,
        est_min INTEGER,
        difficulty INTEGER,
        secrets INTEGER,
        blind_friendly INTEGER
    )
    """)
    conn.execute("""
    CREATE TABLE IF NOT EXISTS runs (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        created_at TEXT,
        run_type TEXT,
        seed INTEGER,
        payload_json TEXT
    )
    """)
    conn.execute("""
    CREATE TABLE IF NOT EXISTS receipts (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        created_at TEXT,
        trace TEXT,
        payload_json TEXT
    )
    """)
    # Load the built-in list once. After that the table belongs to the user.
    if first_start:
        conn.executemany(
            "INSERT INTO maps (wad_name,map_code,map_name,est_min,difficulty,secrets,blind_friendly) VALUES (?,?,?,?,?,?,?)",
            SEED_ROWS
        )
    conn.commit()
    conn.close()
def fetch_maps(where="", params=()):
    conn = sqlite3.connect(DB)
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
    conn = sqlite3.connect(DB)
    conn.execute(
        "INSERT INTO runs (created_at, run_type, seed, payload_json) VALUES (?, ?, ?, ?)",
        (datetime.utcnow().isoformat(), run_type, seed, json.dumps(payload))
    )
    conn.commit()
    conn.close()

def rand777():
    seed = random.randint(100000, 999999)
    rng = random.Random(seed)
    rows = fetch_maps("blind_friendly = 1 AND est_min <= 14 AND difficulty <= 4")
    picks = rng.sample(rows, min(7, len(rows)))
    payload = []
    for r in picks:
        payload.append({
            "wad": r["wad_name"],
            "map": r["map_code"],
            "name": r["map_name"],
            "minutes": r["est_min"],
            "difficulty": r["difficulty"],
            "secrets": r["secrets"],
        })
    save_run("777", seed, payload)
    box("777 CHALLENGE")
    print("Seed:", seed)
    print("Rules: 7 maps / 7 deaths max\n")
    for i, p in enumerate(payload, 1):
        print(f"{i}. {p['wad']} - {p['map']} - {p['name']}")
        print(f"   est_min={p['minutes']} diff={p['difficulty']} secrets={p['secrets']}")
    print()

def pantheon():
    seed = random.randint(100000, 999999)
    rng = random.Random(seed)
    rows = fetch_maps("difficulty <= 4")
    picks = rng.sample(rows, min(14, len(rows)))
    secrets = sum(r["secrets"] for r in picks)
    payload = []
    for r in picks:
        payload.append({
            "wad": r["wad_name"],
            "map": r["map_code"],
            "name": r["map_name"],
            "minutes": r["est_min"],
            "difficulty": r["difficulty"],
            "secrets": r["secrets"],
        })
    save_run("12-14-17-21", seed, payload)
    box("12 - 14 - 17 - 21")
    print("Seed:", seed)
    print("Rules: 12 WADs / 14 maps / 17 lives / 21 secrets")
    print("Prototype secret total:", secrets, "\n")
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
    conn = sqlite3.connect(DB)
    conn.execute(
        "INSERT INTO receipts (created_at, trace, payload_json) VALUES (?, ?, ?)",
        (datetime.utcnow().isoformat(), trace, json.dumps(payload))
    )
    conn.commit()
    conn.close()
    box("HILLGENPRO")
    print("Receipt written:")
    print(out)
    print()

def anathema():
    box("EMPYREAN WINTER: ANATHEMA")
    print("You stand in the corridor beneath the buried station.")
    print("The concrete hum is low. Snowlight leaks through a ceiling seam.\n")
    print("[1] Proceed to inspection gate")
    print("[2] Review incident log")
    print("[3] Return\n")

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

def main():
    init_db()
    while True:
        box("LUCENTGHOST v0.1")
        print("[1] Map Randomizer: 777")
        print("[2] Map Randomizer: 12-14-17-21")
        print("[3] List WADs")
        print("[4] HillGenPro receipt demo")
        print("[5] Empyrean Winter: Anathema")
        print("[6] Lucent-C")
        print("[7] TempleBuilderPlus")
        print("[0] Exit")
        choice = input("Select: ").strip()
        if choice == "1":
            rand777()
            input("Enter to continue...")
        elif choice == "2":
            pantheon()
            input("Enter to continue...")
        elif choice == "3":
            wad_list()
            input("Enter to continue...")
        elif choice == "4":
            hillgen()
            input("Enter to continue...")
        elif choice == "5":
            anathema()
            input("Enter to continue...")
        elif choice == "6":
            lucent_c()
        elif choice == "7":
            import templebuilderplus
            templebuilderplus.main()
        elif choice == "0":
            break
        else:
            print("Invalid selection.")

if __name__ == "__main__":
    main()

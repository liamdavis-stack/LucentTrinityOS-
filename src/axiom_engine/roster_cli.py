"""Command line for the operator sandbox and roster. Run ./operator --help."""

from __future__ import annotations

import argparse
import copy
import json
import sys
from typing import List, Optional

from .cli import _json
from .injection import governs, judge
from .roster import Roster, RosterError, _after, _to_python


def main(argv: Optional[List[str]] = None, roster: Optional[Roster] = None) -> int:
    parser = argparse.ArgumentParser(prog="operator", description="Operator sandbox and roster")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("new", help="start a draft in sandbox/operators")
    p.add_argument("name")
    p.add_argument("--matrix", action="store_true", help="draft returns a matrix, takes no state")
    p.add_argument("--example", type=_json, help='example state, e.g. \'{"a": 2}\' or \'[1, 0]\'')
    p = sub.add_parser("try", help="run the trial, or run on one state with --state")
    p.add_argument("name")
    p.add_argument("--state", type=_json)
    for cmd, text in (("promote", "move a passing draft onto the roster"),
                      ("adopt", "give a receipt to an operator changed on the roster"),
                      ("withdraw", "move a roster operator back to the sandbox"),
                      ("show", "print one description")):
        sub.add_parser(cmd, help=text).add_argument("name")
    sub.add_parser("list", help="list the roster and the drafts")
    sub.add_parser("verify", help="check the roster against its receipts")
    sub.add_parser("render", help="rebuild OPERATORS.md")
    args = parser.parse_args(argv)
    roster = roster or Roster()

    try:
        if args.cmd == "new":
            path = roster.new(args.name, "matrix" if args.matrix else "state", args.example)
            print(f"DRAFT {path}\nEdit it and {path.with_suffix('.json').name}, "
                  f"then run ./operator try {args.name}")
            return 0
        if args.cmd == "try" and args.state is not None:
            before = _to_python(args.state)
            after = _after(roster.load(args.name)(copy.deepcopy(before)))
            verdicts = judge(args.name, before, after, roster.canon)
            print(f"before  {before}\nafter   {after}")
            for axiom_id, ok in verdicts.items():
                print(f"{'PASS' if ok else 'FAIL'}    {axiom_id}")
            return 0 if all(verdicts.values()) else 1
        if args.cmd == "try":
            trial = roster.trial(args.name)
            for ok, text in trial.checks:
                print(f"{'PASS' if ok else 'FAIL'}  {text}")
            for note in trial.notes:
                print(f"NOTE  {note}")
            print("READY" if trial.passed else "NOT READY")
            return 0 if trial.passed else 1
        if args.cmd == "list":
            for name in roster.names():
                info = roster.info(name, roster.dir)
                print(f"roster  {name}  v{info['version']}  {info['symbol']}")
            for name in roster.drafts():
                print(f"draft   {name}")
            return 0
        if args.cmd == "show":
            info = roster.info(args.name)
            print(json.dumps(info, indent=2, ensure_ascii=False))
            if "state" in info["forms"]:
                axioms = [a["id"] for a in roster.canon.active() if a["rule"] and governs(a, args.name)]
                print("Governed by:", ", ".join(axioms) or "no enforced axiom")
            return 0
        if args.cmd == "verify":
            problems = roster.verify()
            print("\n".join(problems) if problems else "INTACT: roster, ledger and OPERATORS.md agree")
            return 1 if problems else 0
        if args.cmd == "render":
            roster.page_path.write_text(roster.render(), encoding="utf-8")
            print("OPERATORS.md rebuilt")
            return 0
        receipt = getattr(roster, args.cmd)(args.name)
    except Exception as e:  # drafts are unfinished code; report, don't dump a traceback
        label = "REFUSED" if isinstance(e, RosterError) else f"ERROR {type(e).__name__}"
        print(f"{label}: {e}", file=sys.stderr)
        return 1
    print(f"REGISTERED {receipt['operator']} v{receipt['version']} ({receipt['action']}), "
          f"receipt {receipt['seq']} {receipt['hash'][:12]}")
    return 0

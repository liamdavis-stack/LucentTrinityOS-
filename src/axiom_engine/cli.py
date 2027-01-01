"""Command line for the axiom injection engine. Run ./axiom --help."""

from __future__ import annotations

import argparse
import json
import sys
from typing import Any, Dict, List, Optional

from .injection import AxiomRejected, Canon, judge


def _json(text: str) -> Any:
    try:
        return json.loads(text)
    except ValueError as e:
        raise argparse.ArgumentTypeError(f"not valid JSON: {e}")


def _add_fields(p: argparse.ArgumentParser) -> None:
    p.add_argument("--title")
    p.add_argument("--statement", help="the axiom in plain words")
    p.add_argument("--rule", help="optional check, e.g. 'total(after) <= total(before)'")
    p.add_argument("--applies-to", dest="applies_to", nargs="+", metavar="OPERATOR")
    p.add_argument("--symbolic", help="optional symbolic meaning (metadata only)")
    p.add_argument("--holds", type=_json, action="append", metavar="[BEFORE,AFTER]")
    p.add_argument("--breaks", type=_json, action="append", metavar="[BEFORE,AFTER]")
    p.add_argument("--file", help="read the fields from a JSON file, or - for stdin")
    p.add_argument("--dry-run", action="store_true", help="run the gates without saving")


def _fields(args: argparse.Namespace) -> Dict[str, Any]:
    data: Dict[str, Any] = {}
    if args.file:
        if args.file == "-":
            data = json.load(sys.stdin)
        else:
            with open(args.file, encoding="utf-8") as f:
                data = json.load(f)
        if not isinstance(data, dict):
            raise AxiomRejected("A", "an axiom must be a JSON object")
    for k in ("title", "statement", "rule", "applies_to", "symbolic", "holds", "breaks"):
        if getattr(args, k) is not None:
            data[k] = getattr(args, k)
    if args.id:
        data["id"] = args.id
    return data


def main(argv: Optional[List[str]] = None, canon: Optional[Canon] = None) -> int:
    parser = argparse.ArgumentParser(prog="axiom", description="Axiom injection engine")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("inject", help="add a new axiom")
    p.add_argument("id", nargs="?")
    _add_fields(p)
    p = sub.add_parser("amend", help="change an axiom; only the fields you give")
    p.add_argument("id")
    _add_fields(p)
    p = sub.add_parser("retire", help="take an axiom out of force, keeping its record")
    p.add_argument("id")
    sub.add_parser("list", help="list all axioms")
    p = sub.add_parser("show", help="print one axiom")
    p.add_argument("id")
    p = sub.add_parser("check", help="test a transition against the active axioms")
    p.add_argument("operator")
    p.add_argument("before", type=_json)
    p.add_argument("after", type=_json)
    sub.add_parser("verify", help="check the canon against its receipts")
    sub.add_parser("render", help="rebuild AXIOMS.md")
    args = parser.parse_args(argv)
    canon = canon or Canon()

    try:
        if args.cmd in ("inject", "amend"):
            data = _fields(args)
            if args.dry_run:
                if args.cmd == "amend":
                    data = {**canon.get(args.id), **data}
                canon.examine(data, replacing=args.cmd == "amend")
                print("ACCEPTABLE: passed gates A, B and C (not saved)")
                return 0
            receipt = canon.inject(data) if args.cmd == "inject" else canon.amend(args.id, data)
        elif args.cmd == "retire":
            receipt = canon.retire(args.id)
        elif args.cmd == "list":
            for a in canon.all():
                kind = "enforced" if a["rule"] else "guidance"
                print(f"{a['id']}  v{a['version']}  {a['status']}  {kind}  {a['title']}")
            return 0
        elif args.cmd == "show":
            print(json.dumps(canon.get(args.id), indent=2, ensure_ascii=False))
            return 0
        elif args.cmd == "check":
            verdicts = judge(args.operator, args.before, args.after, canon)
            for axiom_id, ok in verdicts.items():
                print(f"{'PASS' if ok else 'FAIL'}  {axiom_id}")
            return 0 if all(verdicts.values()) else 1
        elif args.cmd == "render":
            canon.page_path.write_text(canon.render(), encoding="utf-8")
            print("AXIOMS.md rebuilt")
            return 0
        else:
            problems = canon.verify()
            print("\n".join(problems) if problems else "INTACT: canon, ledger and AXIOMS.md agree")
            return 1 if problems else 0
    except AxiomRejected as e:
        print(f"REJECTED at {e}", file=sys.stderr)
        return 1
    except KeyError as e:
        print(f"ERROR: {e.args[0]}", file=sys.stderr)
        return 1
    except (OSError, ValueError) as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print(f"REGISTERED {receipt['axiom']} v{receipt['version']} ({receipt['action']}), "
          f"receipt {receipt['seq']} {receipt['hash'][:12]}")
    return 0

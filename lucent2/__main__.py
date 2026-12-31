import argparse
import random
import sys
from dataclasses import fields, replace

from .governor import Governor, Refused
from .kingdoms import Dials, World, audit, replay
from .ledger import Ledger


def report(world):
    peak = max(h["ground"] for h in world.history)
    ended = f"tick {world.finished}" if world.finished else f"not finished after {world.tick_no} ticks"
    print(f"finality: {ended} | watershed: {world.watershed} | eight returns: {world.returned} | "
          f"peak dark ground: {peak:.0f}% | dark now: {world.dark_percent:.1f}%")
    problems = audit(world.ledger)
    print(f"audit: {'PASS' if not problems else problems} ({len(world.ledger.receipts)} receipts)")


def watch(args, dials):
    world = World(dials)
    while world.finished is None and world.tick_no < (args.ticks or dials.tick_bound or 2000):
        world.tick()
        changed = world.tick_no in (1, world.watershed, world.returned, world.finished)
        if changed or world.tick_no % args.every == 0:
            print(f"\ntick {world.tick_no}  dark {world.dark_percent:.1f}%\n{world.picture()}")
    print("\nV source   8 eight on   o eight yielded   . light to # dark")
    report(world)


def run(args, dials):
    world = World(dials).run(args.ticks)
    report(world)
    if args.save:
        world.ledger.save(args.save)
        print("saved", args.save, "head", world.ledger.head)


def random_dials(rng):
    """Any in-canon setting, including ones far more hostile than the default."""
    return Dials(width=rng.randint(1, 8), height=rng.randint(1, 8), seed=rng.randrange(10**9),
                 spread=rng.choice((1, 50, 200, 600, 1000, 1500)), leap_percent=rng.randint(0, 100),
                 restoration=rng.choice((0, 0, 6)), memory_gain=rng.choice((1, 1, 3)),
                 help_strength=rng.choice((0, 0, 12)), eight_reserve=rng.choice((1, 500, 3000)),
                 return_percent=rng.randint(0, 100), settle=rng.randint(1, 5), population=10)


def falsify(args, _dials):
    """Look for an in-canon run that dark wins, overruns its bound or fails audit."""
    rng, latest = random.Random(args.seed), 0.0
    for n in range(args.runs):
        dials = random_dials(rng)
        world = World(dials).run()
        problems = audit(world.ledger)
        if world.finished is None or problems:
            print("COUNTEREXAMPLE", dials, problems)
            return 1
        latest = max(latest, world.finished / dials.tick_bound)
    print(f"{args.runs} hostile runs, no counterexample. Slowest used {latest:.0%} of its proved bound.")
    for name, change in (("no memory", {"memory_gain": 0}),
                         ("no council or neighbour help", {"help_strength": 0})):
        worlds = [World(replace(Dials(), seed=s, **change)).run(2000) for s in range(10)]
        print(f"control, {name}: light finished {sum(w.finished is not None for w in worlds)} of 10")


def check(args, _dials):
    ledger = Ledger.load(args.file)
    problems = audit(ledger)
    if not problems and not replay(ledger):
        problems = ["receipts add up, but replaying the seed gives a different history"]
    print("PASS" if not problems else "\n".join(problems))
    return bool(problems)


def govern(_args, _dials):
    gov = Governor(approvers=["liam"])
    gov.grant("liam", "estimator", "read", "maps", needs_approval=False)
    gov.grant("liam", "estimator", "write", "report")

    def attempt(label, request, args=None):
        try:
            print(f"{label}: {gov.execute(request, lambda a: f'done {a}', args)}")
        except Refused as e:
            print(f"{label}: refused, {e}")

    attempt("read maps", gov.request("estimator", "read", "maps", "E1M1"), "E1M1")
    write = gov.request("estimator", "write", "report", "v1")
    attempt("write before approval", write, "v1")
    gov.approve("liam", write)
    attempt("write with changed text", write, "v2")
    attempt("write after approval", write, "v1")
    for _ in range(3):
        attempt("delete backups", gov.request("estimator", "delete", "backups"))
    attempt("read maps, now watched", gov.request("estimator", "read", "maps", "E1M2"), "E1M2")
    print(f"receipts: {len(gov.ledger.receipts)}, chain intact: {gov.ledger.verify()}")


def main():
    parser = argparse.ArgumentParser(prog="lucent2")
    sub = parser.add_subparsers(dest="cmd", required=True)
    for name, fn, text in (("watch", watch, "draw a run as it unfolds"), ("run", run, "run and audit")):
        p = sub.add_parser(name, help=text)
        for f in fields(Dials):
            p.add_argument("--" + f.name.replace("_", "-"), type=int, default=f.default)
        p.add_argument("--ticks", type=int)
        p.add_argument("--save", help="write the receipts to this file") if name == "run" else \
            p.add_argument("--every", type=int, default=40)
        p.set_defaults(fn=fn)
    p = sub.add_parser("falsify", help="search for a run that breaks the model")
    p.add_argument("--runs", type=int, default=50)
    p.add_argument("--seed", type=int, default=0)
    p.set_defaults(fn=falsify)
    p = sub.add_parser("audit", help="check a saved receipt file")
    p.add_argument("file")
    p.set_defaults(fn=check)
    sub.add_parser("govern", help="agent governance demo").set_defaults(fn=govern)
    args = parser.parse_args()
    try:
        dials = Dials(**{f.name: getattr(args, f.name) for f in fields(Dials)}) if hasattr(args, "spread") else None
    except ValueError as e:
        parser.error(str(e))
    sys.exit(args.fn(args, dials) or 0)


if __name__ == "__main__":
    main()

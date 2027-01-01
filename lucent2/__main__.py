import argparse
import random
import sys
from dataclasses import fields, replace
from multiprocessing import Pool

from .governor import Governor, Refused
from .kingdoms import Dials, World, audit, explain, replay
from .ledger import Ledger


def report(world):
    peak = max(h["ground"] for h in world.history)
    ended = f"tick {world.finished}" if world.finished else f"not finished after {world.tick_no} ticks"
    print(f"finality: {ended} | watershed: {world.watershed} | eight returns: {world.returned} ({world.why_returned}) | "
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
    """Any setting with light's memory and finality, including ones far more hostile than the default."""
    return Dials(width=rng.randint(1, 8), height=rng.randint(1, 8), seed=rng.randrange(10**9),
                 spread=rng.choice((1, 50, 200, 600, 1000, 1500)), leap_percent=rng.randint(0, 100),
                 restoration=rng.choice((0, 0, 6)), memory_gain=rng.choice((1, 1, 3)),
                 help_strength=rng.choice((0, 0, 12)), eight_reserve=rng.choice((1, 500, 3000)),
                 return_percent=rng.randint(0, 100),
                 dark_memory=rng.choice((0, 100, 400, 2000)), turbulence=rng.choice((0, 50, 100)), sacrifice=rng.choice((0, 1)),
                 light_limit=rng.choice((0, 0, 1, 50, 200)), blinders=rng.choice((0, 50, 100)), council_reach=rng.choice((0, 4, 16)),
                 settle=rng.randint(1, 5), population=10)


def falsify(args, _dials):
    """Look for an in-canon run that dark wins, overruns its bound or fails audit."""
    rng, latest = random.Random(args.seed), 0.0
    for n in range(args.runs):
        dials = random_dials(rng)
        world = World(dials).run()
        problems = audit(world.ledger)
        if world.finished is None or world.returned is None or problems:
            print("COUNTEREXAMPLE", dials, problems)
            return 1
        latest = max(latest, world.finished / dials.tick_bound)
    print(f"{args.runs} hostile runs, no counterexample. Slowest used {latest:.0%} of its proved bound.")
    for name, change in (("no memory and no finality", {"memory_gain": 0, "no_finality": 1}),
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


DARKS = (
    ("canon: blinded", {}),
    ("no blinders", {"blinders": 0}),
    ("strategic: learns where to strike", {"blinders": 0, "dark_aim": 100}),
    ("canon, without turbulence", {"turbulence": 0}),
    ("mirror of light", {"blinders": 0, "turbulence": 0, "mirror_memory": 1, "dark_unity": 100}),
)
NO_LIGHT = {"memory_gain": 0, "restoration": 0, "help_strength": 0, "no_finality": 1,
            "eight_reserve": 1, "return_percent": 100, "sacrifice": 0}
SETTINGS = (
    ("Light switched off", NO_LIGHT),
    ("Light as in canon, dark push 600", {}),
    ("Light as in canon, dark push 900", {"spread": 900}),
    ("Light limited to 200 per kingdom per tick", {"light_limit": 200}),
)


def _duel_run(job):
    seed, ticks, change = job
    world = World(Dials(seed=seed, **change)).run(ticks)
    broken = {"lawless_help", "light_discord"} & set(change)
    assert broken or not audit(world.ledger)
    tail = world.history[-100:]
    return {"won": world.finished is not None, "back": world.why_returned == "ground",
            "peak": max(h["ground"] for h in world.history),
            "end": sum(h["ground"] for h in tail) / len(tail) if not world.finished else 0,
            "tick": world.finished}


def duel(args, _dials):
    """Compare canon dark with a dark that mirrors light. Prints Markdown."""
    with Pool() as pool:
        for title, setting in SETTINGS:
            print(f"### {title}\n\n| Dark | Light won | VIII forced back by lost ground | Peak dark ground | "
                  "Dark ground at the end | Median tick light finished |\n|---|---|---|---|---|---|")
            for label, dark in DARKS:
                rows = pool.map(_duel_run, [(s, args.ticks, {**setting, **dark}) for s in range(args.runs)])
                ends = sorted(r["tick"] for r in rows if r["won"])
                n, mean = len(rows), lambda key: sum(r[key] for r in rows) / len(rows)
                print(f"| {label} | {sum(r['won'] for r in rows)}/{n} | {sum(r['back'] for r in rows)}/{n} | "
                      f"{mean('peak'):.0f}% | {mean('end'):.0f}% | {ends[len(ends) // 2] if ends else 'never'} |", flush=True)
            print()


def council(args, _dials):
    """Compare help sent by need with the same total split evenly. Prints Markdown."""
    print("| Total help per tick | Peak dark, split evenly | Peak dark, sent by need |\n|---|---|---|")
    with Pool() as pool:
        for reach in (4, 6, 8, 10, 12):
            peaks = []
            for even in (1, 0):
                change = {"spread": args.spread, "council_reach": reach, "even_help": even}
                rows = pool.map(_duel_run, [(s, 600, change) for s in range(args.runs)])
                peaks.append(f"{sum(r['peak'] for r in rows) / len(rows):.0f}%")
            print(f"| {4 * Dials().help_strength * reach} | {peaks[0]} | {peaks[1]} |", flush=True)


def salience(args, _dials):
    """What sacrifice and restoration each add. Prints Markdown."""
    settings = (("Push 600, default council", {}),
                ("Push 900, council twice the default", {"spread": 900, "council_reach": 8}),
                ("Foothold: light limited to 200, large council", {"light_limit": 200, "council_reach": 16}))
    steps = (("crisis, then tend, then retake", {"council_order": 2, "sacrifice": 0}),
             ("crisis, restoration", {"sacrifice": 0}),
             ("crisis, sacrifice, restoration", {}))
    print("| Setting | Light's order | Peak dark ground | VIII forced back by lost ground | Finished |\n|---|---|---|---|---|")
    with Pool() as pool:
        for title, setting in settings:
            for label, step in steps:
                rows = pool.map(_duel_run, [(s, args.ticks, {**setting, **step}) for s in range(args.runs)])
                print(f"| {title} | {label} | {sum(r['peak'] for r in rows) / len(rows):.0f}% | "
                      f"{sum(r['back'] for r in rows)}/{len(rows)} | {sum(r['won'] for r in rows)}/{len(rows)} |", flush=True)


def unity(args, _dials):
    """What happens as more of light's vectors work against the rest. Prints Markdown."""
    print("| Light against itself | Peak dark ground | VIII forced back by lost ground |\n|---|---|---|")
    with Pool() as pool:
        for percent in (0, 5, 10, 20, 50):
            change = {"spread": 900, "council_reach": 12, "light_discord": percent}
            rows = pool.map(_duel_run, [(s, 600, change) for s in range(args.runs)])
            print(f"| {percent}% | {sum(r['peak'] for r in rows) / len(rows):.0f}% | "
                  f"{sum(r['back'] for r in rows)}/{len(rows)} |", flush=True)


def why(args, _dials):
    """Explain a saved run from its receipts."""
    ledger = Ledger.load(args.file)
    print(f"arithmetic: {'FAIL' if audit(ledger) else 'PASS'}   replay: {'PASS' if replay(ledger) else 'FAIL'}")
    e = explain(ledger)
    print(f"dark's peak: {e['peak_ground_percent']}% of kingdoms at tick {e['peak_tick']}")
    print(f"per contested kingdom per tick, dark's push vs what removed it (light plus turbulence): "
          f"{e['at_peak'][0]} vs {e['at_peak'][1]} at the peak, {e['at_end'][0]} vs {e['at_end'][1]} at the end")
    print(f"VIII returned: {e['eight_returned'] or 'never'}"
          + (f" ({e['why_returned']})" if e["why_returned"] else ""))
    if e["finished"]:
        print(f"light finished at tick {e['finished']}")
        return
    print(f"not finished after {e['ticks']} ticks. Kingdoms still dark:")
    origin = tuple(ledger.receipts[0]["data"]["origin"])
    for cell, v in list(e["still_dark"].items())[:10]:
        name = "the source" if cell == origin else "kingdom"
        print(f"  {name} {cell}: push {v['push']} vs {v['answer']} removed, holds {v['dark']} of 1000")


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
    gov.forbid("liam", "delete", "backups")
    try:
        gov.grant("liam", "estimator", "delete", "backups")
    except Refused as e:
        print(f"grant against a standing law: refused, {e}")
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
    p = sub.add_parser("falsify", help="search for a run dark wins or VIII misses")
    p.add_argument("--runs", type=int, default=50)
    p.add_argument("--seed", type=int, default=0)
    p.set_defaults(fn=falsify)
    p = sub.add_parser("audit", help="check a saved receipt file")
    p.add_argument("file")
    p.set_defaults(fn=check)
    p = sub.add_parser("explain", help="say why a saved run ended as it did")
    p.add_argument("file")
    p.set_defaults(fn=why)
    p = sub.add_parser("duel", help="compare canon dark with a mirror of light")
    p.add_argument("--runs", type=int, default=20)
    p.add_argument("--ticks", type=int, default=1500)
    p.set_defaults(fn=duel)
    p = sub.add_parser("council", help="compare help by need with even help")
    p.add_argument("--runs", type=int, default=60)
    p.add_argument("--spread", type=int, default=900)
    p.set_defaults(fn=council)
    p = sub.add_parser("salience", help="what sacrifice and restoration add")
    p.add_argument("--runs", type=int, default=40)
    p.add_argument("--ticks", type=int, default=4000)
    p.set_defaults(fn=salience)
    p = sub.add_parser("unity", help="what self-contradiction costs light")
    p.add_argument("--runs", type=int, default=60)
    p.set_defaults(fn=unity)
    sub.add_parser("govern", help="agent governance demo").set_defaults(fn=govern)
    args = parser.parse_args()
    try:
        dials = Dials(**{f.name: getattr(args, f.name) for f in fields(Dials)}) if hasattr(args, "width") else None
    except ValueError as e:
        parser.error(str(e))
    sys.exit(args.fn(args, dials) or 0)


if __name__ == "__main__":
    main()

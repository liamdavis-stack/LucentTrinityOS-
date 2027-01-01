# LucentTrinityOS-

The axioms in force are imported below. Treat them as this project's rules.

@AXIOMS.md

## When Liam gives you a new axiom in chat

1. Use Liam's own words for `--statement`. Do not add meaning. Ask if it is ambiguous.
2. Write a `--rule` only if the axiom really can be checked on a state before and
   after an operator. Otherwise leave it out; it becomes a guidance axiom.
   Never describe a guidance axiom as enforced.
3. Compare it with the active axioms yourself. The engine finds duplicates but
   cannot tell whether two statements contradict each other. Raise any conflict first.
4. Run `./axiom inject ... --dry-run`, then the same command without `--dry-run`.
5. Run `./axiom verify`, then commit `axioms/` and `AXIOMS.md` together.

Use `./axiom amend` or `./axiom retire` for changes. Never edit `axioms/canon/`,
`axioms/ledger.jsonl` or `AXIOMS.md` by hand.

Full guide: `docs/axioms.md`. Tests: `python3 -m pytest`. Keep code free of
dependencies, because it runs in iSH.

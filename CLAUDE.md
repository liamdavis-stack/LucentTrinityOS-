# LucentTrinityOS-

The axioms in force and the operator roster are imported below. Treat the axioms
as this project's rules.

@AXIOMS.md
@OPERATORS.md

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

## When Liam describes a new operator in chat

1. `./operator new NAME --example STATE` starts a draft in `sandbox/operators/`.
2. Write the behaviour in `NAME.py`. In `NAME.json` put the mathematical definition
   in `contract` and any theological meaning only in `symbolic`. If it cannot be
   defined without the symbolic part, it stays a draft (see `docs/operators/README.md`).
3. Run `./operator try NAME`. Report the NOTE lines too: they say how often random
   states would be refused.
4. Run `./operator promote NAME` only when Liam wants it on the roster. Then run
   `./operator verify` and commit.

To change a roster operator, edit it, raise its version, and run `./operator adopt NAME`.

Full guides: `docs/axioms.md`, `docs/operators/sandbox.md`. Tests: `python3 -m pytest`. Keep code free of
dependencies, because it runs in iSH.

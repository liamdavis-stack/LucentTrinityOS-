# Axiom injection engine

`./axiom` needs only Python 3, so it runs in iSH, in CI and in a Claude session.

## Add an axiom

A guidance axiom is a statement people and models apply by judgment:

```sh
./axiom inject MY-AXIOM --title "Short name" --statement "The axiom in plain words."
```

An enforced axiom adds a rule, with one example that holds and one that breaks:

```sh
./axiom inject NO-GROWTH --title "No growth" \
  --statement "An operator never increases the total." \
  --rule "total(after) <= total(before)" \
  --holds '[{"a": 2}, {"a": 1}]' --breaks '[{"a": 1}, {"a": 2}]'
```

Add `--dry-run` to test without saving, `--applies-to xi_gamma` to limit the
operators, or `--file axiom.json` to read the fields from a file.

## The gates

| Gate | Checks |
|---|---|
| A | The fields are well-formed and the rule is valid |
| B | The rule agrees with its examples and with normal operator behaviour |
| C | It does not duplicate an active axiom |

The gates do not understand prose. They cannot detect that two statements
contradict each other.

## Rules

A rule is one true-or-false expression over `before` and `after`. It sees weights:
a count weighs itself and an amplitude z weighs |z|^2. Phases are not visible.

Functions: `total(s)`, `keys(s)`, `values(s)`, `value(s, key)`, `close(a, b)`,
`abs`, `all`, `any`, `len`, `max`, `min`, `sum`.

## Other commands

`list`, `show ID`, `amend ID`, `retire ID`, `check OPERATOR BEFORE AFTER`,
`verify`, `render`.

Every change adds a receipt to `axioms/ledger.jsonl`. Receipts are chained, so
`verify` notices a hand edit. They are not signatures: someone with write access
could rebuild the whole chain.

If two branches both add axioms, the ledger will conflict on merge. Keep one
side, then inject the other side's axioms again.

## Where enforcement happens

`TrinityKernel.dispatch_operator` (used by `lucent.py run`) checks every result.
So does LucentGhost's GlassBitToolKit, through `lucentghost/governance.py`.
Calling an operator function directly in Python does not.

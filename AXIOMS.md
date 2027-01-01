# Axiom canon

Generated from `axioms/canon/` by `./axiom`. Do not edit by hand.

Active axioms: 2. Ledger receipts: 2. Head: `898f7b14ff37`.

- **Enforced** axioms have a rule. The kernel checks it on every state-changing operator run and refuses a result that breaks it.
- **Guidance** axioms are statements only. Nothing checks them automatically; apply them by judgment and say so.
- **Symbolic** text is metadata. It never changes what a rule does.

## CONSERVATION: Total conservation

An operator may move weight between parts of a state, but the total before and after must be equal.

- Type: enforced
- Version: 1
- Applies to: all operators
- Rule: `close(total(before), total(after))`

## CONTINUITY: Identity continuity

Every part of a state present before an operator still exists after it, and no part has a negative weight.

- Type: enforced
- Version: 1
- Applies to: all operators
- Rule: `all(k in keys(after) for k in keys(before)) and all(v >= 0 for v in values(after))`

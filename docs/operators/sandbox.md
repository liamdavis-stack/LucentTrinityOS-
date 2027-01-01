# Operator sandbox

Develop an operator as a draft, then move it onto the roster the kernel runs.

```sh
./operator new my_op --example '{"a": 2, "b": 2}'   # counts, or a vector like '[1, 0]'
# edit sandbox/operators/my_op.py and my_op.json
./operator try my_op                                # full trial
./operator try my_op --state '{"a": 5, "b": 0}'     # one state
./operator promote my_op
```

Write a complex amplitude as `[re, im]`. Use `--matrix` for an operator that
returns a matrix and takes no state.

## The trial

A draft is promoted only if:

- its description is complete, including a mathematical `contract`
- it loads, leaves its input unchanged and gives the same answer twice
- every enforced axiom holds on its examples, or its matrix is unitary

The trial also runs 200 random states and reports how many would break an
axiom. That does not block promotion, because the kernel refuses those runs.

## Other commands

`list`, `show`, `verify`, `render`, `withdraw NAME` (back to draft), and
`adopt NAME` (after editing a roster operator and raising its version).

Drafts are ordinary Python running on your machine. The sandbox keeps them away
from the kernel; it does not protect the machine from harmful code.

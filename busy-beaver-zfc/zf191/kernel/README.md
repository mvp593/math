# Blank startup and finite window certificates

[BlankFrame.lean](BlankFrame.lean) proves that 15,940 physical transitions
from a blank tape reach the complete PC 22 frame, including the unary
registers, 28 padding cells, both gate zeros and the finite right tail.
[Blank.lean](Blank.lean) composes closed kernel computations on the same
packed table as the window replay. Halt is absorbing.

Each theorem in the generated range files checks up to eight complete source
instructions by reduction in Lean 4.37.0-rc1. For a decrement the proposition
checks both return branches. The 3,379 live sites are read in the order of
the pinned ZF192 source. Source PC numbers appear in the theorem names.

`Replay.lean` interprets 47 physical cells with explicit bounds. A
12-bit field in a single natural number represents each action. The function
always takes at least one step and stops as soon as it reaches the required
control and head. On an arithmetic handoff the first visit to cell zero
must already have the required selector. Both zero and positive arithmetic
returns are evaluated starting from the *output* word of that decoder run.

To reproduce the checks, put the Lean 4.37.0-rc1 binaries on the path and
run `./check.sh`. The generator reads the digested physical table and source
codebook through the independent auditor. It creates the packed table and
all the numerical propositions afresh. The compiled range proofs use
`decide` without native evaluation. They establish the finite path identities.
The argument for unbounded unary registers and the implication for ZFC is
in the [construction](../README.md).

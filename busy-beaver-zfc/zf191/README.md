# A 191-state variant of ZF192

Under the challenge's arithmetic-soundness assumption, this machine gives
\(N_{\rm ZFC}\le 191\). It is a direct one-state reduction of James Chang's
ZF192. Chang's separate ZF186 construction gives a stronger published bound
of 186. [ZF186 paper](https://github.com/jamesyc/BusyBeaver/blob/cad4a97993a9fdcb1ea5d3bd7aaaa2cdf472367f/ZF186/paper/zf186.pdf)

This construction uses the ZF192 source program and table from Chang's
[upstream repository](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192). Max Petersen prepared this reduction with Codex. The upstream inputs
are vendored under [James Chang’s MIT license](../upstream/LICENSE).
[Machine](zf191.tm) · [Independent auditor](verify.py) ·
[Audit output](verification.txt)

## How one state disappears

ZF192 has two decoder leaves, numbered 38 and 86. On input zero both
perform the same increment dispatch. On input one they issue a decrement
of different registers. At that point the immediately preceding address
bit is one for register 2 and zero for register 6. The finite source
windows contain 84 register-2 sites and 345 register-6 sites taking these branches.

Place logical registers 5, 6 and 2 in consecutive physical slots 3, 4 and 5.
The complete logical-to-physical permutation, in order from register 0
through register 8, is

    0  2  5  8  1  3  4  7  6

Redirect all arrivals at 86 to 38. On its one branch, state 38 writes
zero and moves one cell **right**, putting the head back on the preceding
address bit in decrement-selector state D[8]. A decrement selector moves
left, preserves its input, and descends one level for each zero it sees.
For logical register 2 it crosses a one and the newly written zero,
arriving at D[7]. For register 6 it crosses two zeros and arrives at D[6].
These are precisely the selectors for physical slots 5 and 4. The ordinary
register-selection depth is the physical slot plus two. The same selector
has thereby read the distinguishing bit and selected the operand.

Retarget the other register dispatches to select the permuted physical
slots, accounting for any zeros still in the address. In particular,
the shared increment dispatch for logical registers 5 and 6 requires their
slots to be consecutive in that order. Remove state 86 and subtract one
from every larger state label. The table has 382 rows, working states
0 through 190, initial state 0, and separate halt 191. Its SHA-256 is
`dda915a0231d1f13cadf1095c860c9f0064193c46cc787d7d42cab2bfef9360a`.
[Construction script](../experiments/context_splice_merge/zf192_regperm_191.py)

## Why it runs the same program

Represent a source configuration by its address window and nine unary
register values laid out in the order above. Include arbitrary padding
beyond the 47-cell window and an arbitrary finite tail beyond its right
end, as in ZF192. These are the three obligations.

1. **Blank initialization.** The literal 191-state machine reaches the
   source's specified first instruction, PC 22, at transition 15,940.
   Its control is 156 and its head is at −22. The exact tape has 28
   padding ones beyond the window, gate zeros at −89 and −90, register
   values (2,0,0,0,0,0,0,0,0), blank cells beyond the register file,
   and the finite right tail listed in the audit output.
2. **Instruction windows.** For every one of the 3,379 live source sites,
   execute the decoder on the exact encoded window. A jump returns to the
   target frame. The halt site reaches label 191. Each of 1,733 increments
   and 1,303 decrements hands off on the correct guard bit, in the selector
   for the permuted operand. Starting back from the arithmetic routine,
   all 4,339 return cases recover the complete target window. Each test
   checks the control and head and confines every read and write to the
   window. This makes the paths valid for all exterior tape contents.
3. **Arbitrary register values.** Under label compaction, both rows
   of every selector and every internal register-arithmetic state, plus
   the two return-on-one padding rows, agree with ZF192. The existing
   register-file proof applies to any list split into the blocks before
   the operand, the selected block, and those after it. Taking the prefix
   to have length equal to the new physical slot instantiates precisely
   the same increment, positive-decrement, and zero-test lemmas. After
   the padding sweep, the finite return starts one cell to the right of
   the guard. A
   zero decrement preserves the padding length. Increments and positive
   decrements add one padding cell. Thus the next instruction again has
   a valid frame for every register value.
   [Upstream arbitrary-length register proof](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Simulation/RegisterFile/Macros.lean)

Thus each individual source instruction is implemented by a positive
finite segment of the physical run. The segment can end in the halt
state exactly at the source halt. Induction on the source history gives
the forward simulation. Determinism, positivity of segment lengths, and
termination of each unary routine give the reverse implication for a
finite physical halting history. These inductions are arithmetic and
can be carried out in ZFC. In particular the permutation is a fixed
nine-element lookup, the local path checks are finite computations,
and each scan uses induction on a register or padding length. This
gives the internal equivalence
\(\mathrm{ZFC}\vdash H_{191}\leftrightarrow H_{192}\), where each
\(H_i\) is the arithmetic assertion that its literal machine halts on the
blank tape. In particular the implication from nonhalting to the
consistency sentence used in ZF192's calibration transfers by composition.
[Upstream calibration](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Proof/Calibration.lean)
[Upstream simulation](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Simulation/Frames/Contracts.lean)

## From the machine to the bound

The published ZF192 theorem gives actual nonhalting and unprovability of
nonhalting in ZF under consistency of ZF. The halting assertion for a fixed machine
is arithmetic. ZFC is conservative over ZF for arithmetic sentences, by
relativizing to the constructible universe, which has the same natural
numbers. Consequently a ZFC proof of this new machine's nonhalting
would also give a ZFC proof of ZF192's nonhalting, and hence a ZF proof
contradicting the published theorem.
[ZF192 theorem](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Solution.lean)

Suppose ZFC proved a specific standard upper bound for the halting
times of all 191-state machines. One can verify in ZFC the finitely
many steps of this machine through that bound. Since it actually runs
forever, that verification and the assumed upper bound would prove its
nonhalting. This contradiction rules out a ZFC proof of the exact
step-count BB(191), giving the claimed bound.

From this directory run `python3 verify.py`. The verifier reads the
serialized machine, pins the ZF192 source and reference table by digest,
and checks the three concrete interfaces above. The transfer from those
interfaces to independence is the mathematical argument above.

## Lean certificates

The Lean kernel checked the complete 15,940-step blank initialization,
with the resulting tape expressed as a source frame with nine unary
registers. [Blank-to-PC-22 theorem](kernel/BlankFrame.lean)

The kernel also checked all 3,379 instruction windows and all 4,339
arithmetic return cases in 27 files, using ordinary `decide`. The
window checker uses the packed literal transition table, steps only
within 47 cells, and checks each complete target window. The Python
auditor independently derives the expected frames from the pinned
ZF192 source. [Finite window certificates](kernel/README.md) ·
[Literal-table comparison](../experiments/zf191_proof/check_literal_tables.py)

An additional theorem transports every trace of the 56 original
register-protocol rows, of arbitrary length and on an arbitrary
two-sided tape, to an equal-length run of the literal 191-state table.
The new machine's full independence claim uses the mathematical composition
above. [Register trace theorem](../experiments/zf191_proof/RegisterTrace191.lean) ·
[Register row checks](../experiments/zf191_proof/Protocol191.lean)

A second implementation checks all source entries in one Lean theorem
using native evaluation. Run `./kernel/check.sh` for the kernel startup
and window certificates, or `../experiments/zf191_proof/check.sh` for
the alternate startup, register and decoder certificates, with Lean
4.37.0-rc1 on the path.
[Single decoder theorem](../experiments/zf191_proof/Decoder191.lean)

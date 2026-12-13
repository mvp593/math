/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePullScan
import AdaptiveNativeStrokeFleet

/-! Bank lift of `StrokePullScan.run`, following `StrokeFeedBank` closely.

`StrokePullScan.run` already handles BOTH main digits uniformly: its
selector `b : I → Bool` picks the first-digit pull (`b = false`, via
`StrokeFirst.prePull`/`postPull`/`stridePull`/`gatePull`) or the
second-digit pull (`b = true`, via `StrokeSecond.preCountSecond`/
`postCountSecond`/`strideSecond`/`gateGatherSecond`), at a digit index
`j i : Fin (d i).m` and coefficient `(d i).coeff`, all varying freely
with the block record `d i : Dose Word` (hence all of `p k f m G S N R`,
the axis, `j`, `b` and the coefficient vary; nothing is hardcoded).

The control fields are preserved verbatim from
`StrokePullScan.fields d j b = StrokeTap.control (left d j b) (2^d.f)
(right d j b) (skip d j b) d.coeff.val`, i.e. the five tallies
(stride, coefficient, left count, digit radix, right count).

Via `StrokeFleet.applyBlocks` the scalar pull is lifted across an
arbitrary positive bank of `P i` rows per outer index `i`, keyed by
those pull control fields (depending only on the outer record, the
digit index and the first/second selector, never on the row data).
Both the flattened source serialization and the flattened target
serialization are the actual `List.flatten` of the row banks, and the
target row `q` is the actual pullback of the source row along
`StrokePullScan.gate (d i) (j i) (b i)` on the flattened row. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePullBank
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open AstraTri
open NativeAstraChart (serialize)
noncomputable section
set_option maxHeartbeats 650000
variable {I : Type} {P L : I → ℕ}

/-- The scalar pull over one block, with first/second selector `bb`
and digit index `jj` varying per block.  This is exactly
`StrokePullScan.run` with the inputs in `(fields, data)` order. -/
theorem blockRun (d : Across P → Dose Word)
    (jj : ∀ j, Fin (d j).m) (bb : Across P → Bool)
    (hm : ∀ j, 2 ≤ (d j).m) :
    Fast (Dose.R ∘ d) (Dose.N ∘ d)
      (fun j => (StrokePullScan.fields (d j) (jj j) (bb j), List.ofFn (d j).x))
      (fun j => List.ofFn ((d j).x ∘ pullback (d j).h (StrokePullScan.gate (d j) (jj j) (bb j)))) :=
  StrokePullScan.run d hm jj bb

/-- Uniform standalone pull over the full physical column.  Both
arrays may have arbitrary physical ordinals provided the displayed
prefix (row) order is the actual serialization.  The control fields
`StrokePullScan.fields (d i) (jj i) (bb i)` are independent of the
live row data; the digit index `jj i` and the first/second selector
`bb i` vary with the outer record. -/
theorem bankRun (hp : ∀ i, 0 < P i) (d : I → Dose Word)
    (jj : ∀ i, Fin (d i).m) (bb : I → Bool)
    (hm : ∀ i, 2 ≤ (d i).m)
    (x y : ∀ i, Fin (L i) → Word)
    (rows : ∀ i, Fin (P i) → Fin (d i).N → Word)
    (width : ∀ i q z, size (rows i q z) ≤ (d i).R)
    (src : ∀ i, (List.ofFn fun q => List.ofFn (rows i q)).flatten = List.ofFn (x i))
    (dst : ∀ i, (List.ofFn fun q => List.ofFn
        (rows i q ∘ pullback (d i).h (StrokePullScan.gate (d i) (jj i) (bb i)))).flatten =
        List.ofFn (y i)) :
    Fast (Dose.R ∘ d) (fun i => P i * (d i).N)
      (fun i => (tally (P i), tally (d i).N,
        StrokePullScan.fields (d i) (jj i) (bb i), serialize (x i)))
      (fun i => serialize (y i)) := by
  let block (j : Across P) : Dose Word :=
    { d j.1 with x := rows j.1 j.2, size_le := width j.1 j.2 }
  exact StrokeFleet.applyBlocks (R := Dose.R ∘ d) hp (fun i => (d i).live)
    (fun i => StrokePullScan.fields (d i) (jj i) (bb i))
    x y rows
    (fun i q => rows i q ∘ pullback (d i).h (StrokePullScan.gate (d i) (jj i) (bb i)))
    src dst
    (blockRun block (fun j => jj j.1) (fun j => bb j.1) (fun j => hm j.1))

#print axioms blockRun
#print axioms bankRun
end
end AdaptiveTape.NativeSite.AstraMint.StrokePullBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

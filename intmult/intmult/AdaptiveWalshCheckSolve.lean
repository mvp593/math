/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreeCheckVector
import AdaptiveWalshTapeRepairPredictors

/-!
# The check-degree vectors fed directly to the repair solver

`AdaptiveWalshPerDegreeCheckVector` produces, on tape, **all** check-degree
compensated Hermite fractions for one fixed production ordinal, real and
imaginary separately, in degree order.  `AdaptiveWalshTapeRepairPredictors`
contains the *check-based* repair solver
`generatedWalshCorrectionFromChecks_bounded` / `_correct`, whose check input is
`PackedWalshRepairChecks = Tally × (List HermiteFraction × List HermiteFraction)`:
a check **counter** and **two** rational vectors.

This file connects the two **directly** — no padding into a fake shift bank, no
positional shift reader, no `Fin` injection:

* `walshCheckRowInputOf` / `walshCheckVectorOf` / `walshCheckPayload` /
  `walshCheckSolve`: the solver payload is assembled from the row-level
  check-vector producer at the *check* count `walshRepairChecks k`, and the solver
  is then run on it.
* `walshCheckSolve_bounded`: the composed bounded task.  The header tree is an
  **input**, exactly as in the solver's own ABI; the budget keeps
  `walshRepairRowsScale` as a named ingredient (the packed-row width is not
  polynomial in the encoding size of `k`), matching
  `generatedWalshCorrectionFromChecks_bounded`.
* `walshCheckVectorOf_eq` / `walshCheckPayload_eq` / `walshCheckSolve_eq`: the
  exact ABI at the actual counters — each vector is `List.ofFn` over
  `Fin (walshRepairChecks k)`, entry `l` being degree `l`'s component fraction
  over degree `l`'s own shortened denominator, read at the *same* lane ordinal.
* `WalshCheckMomentPair`: **the relation between the two vectors, as an explicit
  proposition.**  For one frequency and one component the solver takes the check
  vector of the predictor-weighted row `p · x` and the check vector of the row `x`
  itself — **not** the real and imaginary parts of one row (those are two separate
  calls, `part := true` and `part := false`, each with its own pair of rows).  The
  relation is proved for the producer (`walshCheckMomentPair_of_rows`); it is
  *not* proved for the weighted row.
* `walshCheckSolve_correct`: the solver's own correctness applied to exactly these
  vectors — both output vectors are valid fractions and are literally `List.ofFn`
  of `binaryHermiteCorrection` at the decoded check vectors.
* `perDegreeCheckRowVector_getD_re` / `_im`, `…_valid`, `…_accuracy_re` / `_im`:
  on the **actual converted packet**, the plain row's check vector is exactly the
  fraction the consumer's shortened-denominator decoder reads
  (`compensatedReadbackRe` / `Im`), every entry is valid, and every entry is within
  `walshPinnedTarget k` of the pinned check value.  These are precisely the `h₂`
  obligation and the input accuracy premise of the solver on that side.

## What is *not* proved, and is therefore an input

* **The predictor-weighted row `p · x`.**  `perDegreeCheckRows` gives the
  converted packet rows of the plain lane data `x`; the lane has **no producer of
  the predictor-weighted lane data**, so the `p · x` row family is an *input*
  (`rowsPx`).  `WalshCheckMomentPair` assumes nothing about the two rows beyond
  "each vector is the check family of its own row at the same ordinal".
* **The sign word.**  The real interface is the word: `walshCheckSolve` consumes
  `Word` and the solver reads it with `walshTapeQuerySign` (`walshTapeQuerySign_correct`
  recovers `querySign sign` when the word is `List.ofFn (sign · == 1)`).  The
  producer of that word from a sign function is not proved here.
* **The packet adapter.**  The vector producer takes *already reshaped* degree
  rows (`List (List Dusk.Pair)`) plus counters; reshaping the converted packet's
  send tree into those rows is **not** done here — the rows are the input.
* **No accuracy of the correction.**  The check vectors are accurate to
  `walshPinnedTarget k` on the plain-row side, but nothing is claimed about the
  numerical accuracy of the solver's *output* on that input, no repair accuracy, no
  sign-dependent margin and no `3/4` reserve.
* No fit/headroom guard, no endpoint/runner/header/arena-ledger edit, no packet
  payload change, no child-contract change.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.PhysicalWalshBase
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.KernelScaleLayout
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.FixedPoint
open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private walshRepairHeader_dom from AdaptiveWalshTapeRepairSolve
open private querySign from AdaptiveWalshHermite
open OAI.LinearAlgebra.FiniteFourier

variable {a W : ℕ}

/-! ## 1. The solver payload, assembled from the row-level producer -/

/-- One row side of the check solve: the fixed-point tally, the packed-row-width
block, the converted packet rows, and the pair (lane ordinal, degree counter). -/
abbrev WalshCheckRowInput := (Tally × Tally × List (List Dusk.Pair)) × (Tally × Tally)

/-- The row side at the actual counters: check count `walshRepairChecks k`, degree
rows `rows`, lane ordinal `m`. -/
def walshCheckRowInputOf (k : ℕ) (rows : List (List Dusk.Pair)) (m : ℕ) :
    WalshCheckRowInput :=
  ((tally (fractionBits k), tally (walshPackedRowWidth k), rows),
    (tally m, tally (walshRepairChecks k)))

/-- Input of the check-based solve at one frequency and one component: the unary
counter of `k` with the sign word, and the two row sides (predictor-weighted
first, plain second).  The counter is unary so that the input is a plain tree. -/
abbrev WalshCheckSolveInput := (Tally × Word) × (WalshCheckRowInput × WalshCheckRowInput)

/-- The compact counters: `k` is read off the unary counter. -/
def walshCheckKey (p : WalshCheckSolveInput) : ℕ × Word := (p.1.1.length, p.1.2)

/-- One row side's check vector at the check count. -/
def walshCheckVectorOf (part : Bool) (q : WalshCheckRowInput) : WalshSampleBank :=
  walshPerDegreeCheckVectorOfRows part ((q.1, q.2.1), q.2.2)

theorem walshCheckVectorOf_poly (part : Bool) : Poly (walshCheckVectorOf part) :=
  (by fun_prop : Poly (fun q : WalshCheckRowInput => ((q.1, q.2.1), q.2.2))).compose
    (walshPerDegreeCheckVectorOfRows_poly part)

/-- **The solver's check payload** at one frequency: the (shared) degree counter
and the two check vectors — predictor-weighted row first, plain row second.  The
two vectors are *not* the real and imaginary parts of one row. -/
def walshCheckPayload (part : Bool) (q : WalshCheckRowInput × WalshCheckRowInput) :
    Tally × (List HermiteFraction × List HermiteFraction) :=
  (q.1.2.2, (walshCheckVectorOf part q.1, walshCheckVectorOf part q.2))

theorem walshCheckPayload_poly (part : Bool) : Poly (walshCheckPayload part) := by
  have first : Poly (fun q : WalshCheckRowInput × WalshCheckRowInput => q.1) := by fun_prop
  have second : Poly (fun q : WalshCheckRowInput × WalshCheckRowInput => q.2) := by fun_prop
  have deg : Poly (fun q : WalshCheckRowInput × WalshCheckRowInput => q.1.2.2) := by fun_prop
  have v₁ : Poly (fun q : WalshCheckRowInput × WalshCheckRowInput =>
      walshCheckVectorOf part q.1) := first.compose (walshCheckVectorOf_poly part)
  have v₂ : Poly (fun q : WalshCheckRowInput × WalshCheckRowInput =>
      walshCheckVectorOf part q.2) := second.compose (walshCheckVectorOf_poly part)
  exact deg.pair (v₁.pair v₂)

/-- **The check-based solve** at one frequency and one component: assemble the two
check vectors from the two row sides and run the repair solver on them. -/
def walshCheckSolve (part : Bool) (p : WalshCheckSolveInput) :
    List HermiteFraction × List HermiteFraction :=
  generatedWalshCorrectionFromChecks (walshCheckKey p, walshCheckPayload part (p.2.1, p.2.2))

/-! ## 2. The composed bounded task -/

/-- The payload is a polynomial-cost program in the two row sides. -/
theorem walshCheckPayload_bt (part : Bool) :
    Task.BT (fun p : WalshCheckSolveInput =>
        walshRepairRowsScale (walshCheckKey p) + size (p.2.1, p.2.2))
      (fun p => send (p.2.1, p.2.2))
      (fun p => send (walshCheckPayload part (p.2.1, p.2.2))) :=
  (walshCheckPayload_poly part).on
    (q := fun p : WalshCheckSolveInput => (p.2.1, p.2.2))
    ((Dom.base _).mono (fun _ => Nat.le_add_left _ _))

/-- **The composed bounded task.**  The header tree is an input (the solver's own
ABI takes it as input); the degree counter, the two check vectors and the solve are
generated from the compact counters, the sign word and the two row sides. -/
theorem walshCheckSolve_bounded (part : Bool) :
    ∃ C e : ℕ, BoundedTask
      (fun p : WalshCheckSolveInput => C *
        (walshRepairRowsScale (walshCheckKey p) + size (p.2.1, p.2.2) + 1) ^ e)
      (fun p => size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)) +
        C * (walshRepairRowsScale (walshCheckKey p) + size (p.2.1, p.2.2) + 1) ^ e)
      (fun p => send (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)))
      (fun p => send (walshCheckSolve part p)) := by
  let I := WalshCheckSolveInput
  let scale : I → ℕ := fun p => walshRepairRowsScale (walshCheckKey p) + size (p.2.1, p.2.2)
  -- the row measure and the header, both inside `scale`
  have rowsB : Dom scale (fun p : I => size (p.2.1, p.2.2)) :=
    (Dom.base scale).mono (fun p => Nat.le_add_left _ _)
  have keyScale : Dom scale (fun p : I => walshRepairRowsScale (walshCheckKey p)) :=
    (Dom.base scale).mono (fun p => Nat.le_add_right _ _)
  have hdr : Dom scale (fun p : I => size (generatedWalshRepairHeader (walshCheckKey p))) :=
    (walshRepairHeader_dom.map (fun p : I => walshCheckKey p)).sub keyScale
  -- the generated payload, kept on the right of the header tree
  obtain ⟨t, ht, tail⟩ := walshCheckPayload_bt part
  have tDom : Dom scale (fun p : I => t p) := ht
  have right := tail.right (fun p : I => send (generatedWalshRepairHeader (walshCheckKey p)))
  have rightDom : Dom scale (fun p : I =>
      size (generatedWalshRepairHeader (walshCheckKey p)) + t p) :=
    hdr.add tDom
  have prep : BoundedTask (fun p : I =>
        size (generatedWalshRepairHeader (walshCheckKey p)) + t p)
      (fun p => size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)) +
        (size (generatedWalshRepairHeader (walshCheckKey p)) + t p))
      (fun p => send (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)))
      (fun p => send (generatedWalshRepairHeader (walshCheckKey p),
        walshCheckPayload part (p.2.1, p.2.2))) :=
    (BoundedTask.of_time right).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => (send_prod (generatedWalshRepairHeader (walshCheckKey p),
        walshCheckPayload part (p.2.1, p.2.2))).symm)
  -- the solver, reindexed by the payload
  obtain ⟨Cs, es, hsolve⟩ := generatedWalshCorrectionFromChecks_bounded
  have composed := prep.compose
    (hsolve.on (fun p : I => (walshCheckKey p, walshCheckPayload part (p.2.1, p.2.2))))
  -- both of the solver's scales, inside `scale`
  have tailB : Dom scale (fun p : I => size (walshCheckPayload part (p.2.1, p.2.2))) :=
    ((Poly.length (walshCheckPayload_poly part)).map
      (fun p : I => (p.2.1, p.2.2))).sub rowsB
  have innerB : Dom scale (fun p : I =>
      walshRepairRowsScale (walshCheckKey p) +
        size (walshCheckPayload part (p.2.1, p.2.2))) :=
    keyScale.add tailB
  have invDom : Dom scale (fun p : I => Cs *
      (walshRepairRowsScale (walshCheckKey p) +
        size (walshCheckPayload part (p.2.1, p.2.2)) + 1) ^ es) := by
    have oneB : Dom scale (fun p : I =>
        walshRepairRowsScale (walshCheckKey p) +
          size (walshCheckPayload part (p.2.1, p.2.2)) + 1) :=
      (innerB.add (Dom.const scale 1)).mono (fun p => le_rfl)
    exact (Dom.const scale Cs).mul (oneB.pow es)
  have timeDom : Dom scale (fun p : I =>
      (size (generatedWalshRepairHeader (walshCheckKey p)) + t p) +
        Cs * (walshRepairRowsScale (walshCheckKey p) +
          size (walshCheckPayload part (p.2.1, p.2.2)) + 1) ^ es) :=
    rightDom.add invDom
  have spaceDom : Dom scale (fun p : I =>
      max (size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)) +
            (size (generatedWalshRepairHeader (walshCheckKey p)) + t p))
        (size (generatedWalshRepairHeader (walshCheckKey p),
              walshCheckPayload part (p.2.1, p.2.2)) +
            Cs * (walshRepairRowsScale (walshCheckKey p) +
              size (walshCheckPayload part (p.2.1, p.2.2)) + 1) ^ es)) := by
    have inB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2))) :=
      ((hdr.add rowsB).add (Dom.const scale 1)).mono (fun p => by
        have h : size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)) =
            size (generatedWalshRepairHeader (walshCheckKey p)) +
              size (p.2.1, p.2.2) + 1 := rfl
        omega)
    have outB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (walshCheckKey p),
          walshCheckPayload part (p.2.1, p.2.2))) :=
      ((hdr.add tailB).add (Dom.const scale 1)).mono (fun p => by
        have h : size (generatedWalshRepairHeader (walshCheckKey p),
            walshCheckPayload part (p.2.1, p.2.2)) =
            size (generatedWalshRepairHeader (walshCheckKey p)) +
              size (walshCheckPayload part (p.2.1, p.2.2)) + 1 := rfl
        omega)
    have leftB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (walshCheckKey p), (p.2.1, p.2.2)) +
          (size (generatedWalshRepairHeader (walshCheckKey p)) + t p)) :=
      inB.add rightDom
    have rightB : Dom scale (fun p : I =>
        size (generatedWalshRepairHeader (walshCheckKey p),
            walshCheckPayload part (p.2.1, p.2.2)) +
          Cs * (walshRepairRowsScale (walshCheckKey p) +
            size (walshCheckPayload part (p.2.1, p.2.2)) + 1) ^ es) :=
      outB.add invDom
    exact (leftB.add rightB).mono
      (fun p => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨e, C, hC⟩ := timeDom.add spaceDom
  refine ⟨C, e, ?_⟩
  refine composed.mono (fun p => ?_) (fun p => ?_)
  · exact (Nat.le_add_right _ _).trans (hC p)
  · exact ((Nat.le_add_left _ _).trans (hC p)).trans (Nat.le_add_left _ _)

/-! ## 3. The exact ABI at the check count -/

/-- **The row-level ABI.**  At the actual counters the vector of one row side is
`List.ofFn` over the *check* degrees `Fin (walshRepairChecks k)`: entry `l` is
degree `l`'s component fraction over degree `l`'s own shortened denominator, read
out of row `l` at the fixed in-range ordinal `m`.  No shift bank, no padding. -/
theorem walshCheckVectorOf_eq {k : ℕ} (part : Bool)
    (rows : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hm : ∀ l, m < (rows l).length) :
    walshCheckVectorOf part
        (walshCheckRowInputOf k (List.ofFn rows) m) =
      List.ofFn (fun l : Fin (walshRepairChecks k) =>
        walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (walshLiveSampleWord part ((rows l)[m]'(hm l)))) := by
  rw [walshCheckVectorOf, walshCheckRowInputOf,
    walshPerDegreeCheckVectorOfRows_eq part rows m hm]

/-- **The solver payload at the check count.**  The degree counter the solver sees
is the one that drove the schedule, and the two vectors are the two row sides'
check families at the *same* ordinal. -/
theorem walshCheckPayload_eq {k : ℕ} (part : Bool)
    (rowsPx rowsX : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hmPx : ∀ l, m < (rowsPx l).length) (hmX : ∀ l, m < (rowsX l).length) :
    walshCheckPayload part
        (walshCheckRowInputOf k (List.ofFn rowsPx) m,
          walshCheckRowInputOf k (List.ofFn rowsX) m) =
      (tally (walshRepairChecks k),
        (List.ofFn (fun l : Fin (walshRepairChecks k) =>
            walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
              (walshLiveSampleWord part ((rowsPx l)[m]'(hmPx l)))),
         List.ofFn (fun l : Fin (walshRepairChecks k) =>
            walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
              (walshLiveSampleWord part ((rowsX l)[m]'(hmX l)))))) := by
  rw [walshCheckPayload, walshCheckVectorOf_eq part rowsPx m hmPx,
    walshCheckVectorOf_eq part rowsX m hmX]
  rfl

/-- **The whole solve at the check count**, with the payload read out explicitly. -/
theorem walshCheckSolve_eq {k : ℕ} (part : Bool) (signWord : Word)
    (rowsPx rowsX : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ) :
    walshCheckSolve part
        ((tally k, signWord),
          (walshCheckRowInputOf k (List.ofFn rowsPx) m,
            walshCheckRowInputOf k (List.ofFn rowsX) m)) =
      generatedWalshCorrectionFromChecks
        ((k, signWord), walshCheckPayload part
          (walshCheckRowInputOf k (List.ofFn rowsPx) m,
            walshCheckRowInputOf k (List.ofFn rowsX) m)) := by
  rw [walshCheckSolve, walshCheckKey]
  simp only [tally, List.length_replicate]

/-! ## 4. The relation between the two vectors, as an explicit proposition -/

/-- **The moment relation of the two check vectors.**  For one frequency `m` and
one component `part` the solver is fed two vectors: `c₁`, the check vector of the
predictor-weighted row `p · x`, and `c₂`, the check vector of the row `x` itself.
They are *not* the real and imaginary parts of one row — those are two separate
calls (`part := true` and `part := false`), each with its own pair of rows.

The relation stated here is exactly what the solver consumes: each vector is the
degree-indexed Vandermonde family at the **check** count `walshRepairChecks k`,
read at the **same** lane ordinal from its own rows.  It is proved for the producer
(`walshCheckMomentPair_of_rows`); it is *not* proved that the first row family is
the converted packet of `p · x`, because the lane has no producer of the
predictor-weighted lane data. -/
def WalshCheckMomentPair (part : Bool) (k m : ℕ)
    (rowsPx rowsX : Fin (walshRepairChecks k) → List Dusk.Pair)
    (c₁ c₂ : Fin (walshRepairChecks k) → HermiteFraction) : Prop :=
  List.ofFn c₁ = walshCheckVectorOf part (walshCheckRowInputOf k (List.ofFn rowsPx) m) ∧
    List.ofFn c₂ = walshCheckVectorOf part (walshCheckRowInputOf k (List.ofFn rowsX) m)

theorem walshCheckMomentPair_of_rows {k : ℕ} (part : Bool)
    (rowsPx rowsX : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hmPx : ∀ l, m < (rowsPx l).length) (hmX : ∀ l, m < (rowsX l).length) :
    WalshCheckMomentPair part k m rowsPx rowsX
      (fun l => walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part ((rowsPx l)[m]'(hmPx l))))
      (fun l => walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part ((rowsX l)[m]'(hmX l)))) :=
  ⟨(walshCheckVectorOf_eq part rowsPx m hmPx).symm,
    (walshCheckVectorOf_eq part rowsX m hmX).symm⟩

/-! ## 5. The solver on exactly these vectors -/

/-- **The check-based repair solver, run on the generated check vectors.**

For every sign and every pair of in-range row sides, the solve at the actual
counters emits two vectors of **valid** Hermite fractions whose decoded values are
literally `List.ofFn` of `binaryHermiteCorrection` at the predicted values, the
query sign, the repair embedding and the decoded check vectors
`hermiteFractionValue ∘ c₁`, `hermiteFractionValue ∘ c₂`.

The labelled premises are the sign (`sign` used only through the sign word
`List.ofFn (fun i => sign i == 1)`, which is the real interface) and the
predictor-weighted row family `rowsPx` (an input: the lane has no producer of the
`p · x` lane data).  Nothing about the accuracy of the correction is claimed. -/
theorem walshCheckSolve_correct {k : ℕ} (part : Bool)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (rowsPx rowsX : Fin (walshRepairChecks k) → List Dusk.Pair) (m : ℕ)
    (hmPx : ∀ l, m < (rowsPx l).length) (hmX : ∀ l, m < (rowsX l).length) :
    let p : WalshCheckSolveInput :=
      ((tally k, List.ofFn (fun i => sign i == 1)),
        (walshCheckRowInputOf k (List.ofFn rowsPx) m,
          walshCheckRowInputOf k (List.ofFn rowsX) m))
    let c₁ : Fin (walshRepairChecks k) → HermiteFraction := fun l =>
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part ((rowsPx l)[m]'(hmPx l)))
    let c₂ : Fin (walshRepairChecks k) → HermiteFraction := fun l =>
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part ((rowsX l)[m]'(hmX l)))
    let out := walshCheckSolve part p
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn expected.1, List.ofFn expected.2) := by
  intro p c₁ c₂ out expected
  have hvec : walshCheckPayload part
      (walshCheckRowInputOf k (List.ofFn rowsPx) m,
        walshCheckRowInputOf k (List.ofFn rowsX) m) =
      (tally (walshRepairChecks k), (List.ofFn c₁, List.ofFn c₂)) :=
    walshCheckPayload_eq part rowsPx rowsX m hmPx hmX
  have hout : out = generatedWalshCorrectionFromChecks
      ((k, List.ofFn (fun i => sign i == 1)),
        (tally (walshRepairChecks k), (List.ofFn c₁, List.ofFn c₂))) := by
    show walshCheckSolve part
      ((tally k, List.ofFn (fun i => sign i == 1)),
        (walshCheckRowInputOf k (List.ofFn rowsPx) m,
          walshCheckRowInputOf k (List.ofFn rowsX) m)) = _
    rw [walshCheckSolve_eq part (List.ofFn (fun i => sign i == 1)) rowsPx rowsX m, hvec]
  rw [hout]
  exact generatedWalshCorrectionFromChecks_correct k sign c₁ c₂
    (fun i => walshLiveSampleFraction_valid (walshLiveSampleDenominator_valid _) _)
    (fun i => walshLiveSampleFraction_valid (walshLiveSampleDenominator_valid _) _)

/-! ## 6. The plain row side, on the actual converted packet -/

/-- The row side of the plain lane data at the actual converted packet. -/
noncomputable def perDegreeCheckRowInput {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    WalshCheckRowInput :=
  walshCheckRowInputOf k
    (List.ofFn (perDegreeCheckRows (a := a) (W := W) (k := k) hw (parent := parent) width x))
    m.val

/-- The produced vector at the actual converted packet *is* the check-degree
vector of the plain row: the row input is exactly the one
`perDegreeConvertedVector` uses. -/
theorem perDegreeConvertedVector_eq_checkVector {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    perDegreeConvertedVector (a := a) (W := W) (k := k) part hw parent width x m =
      walshCheckVectorOf part
        (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
          m) :=
  rfl

/-- **The real check vector of the plain row, on the actual converted packet**, is
exactly the fraction `compensatedReadbackRe` decodes — the consumer's own
shortened-denominator readback, entry by entry. -/
theorem perDegreeCheckRowVector_getD_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (d : HermiteFraction) :
    (walshCheckVectorOf true
        (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
          m)).getD l.val d =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).1 := by
  rw [← perDegreeConvertedVector_eq_checkVector (part := true) (a := a) (W := W) (k := k)
    hw parent width x m]
  exact perDegreeConvertedVector_getD_re (a := a) (W := W) (k := k) hw parent width x l m d

/-- The imaginary companion. -/
theorem perDegreeCheckRowVector_getD_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (d : HermiteFraction) :
    (walshCheckVectorOf false
        (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
          m)).getD l.val d =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).2 := by
  rw [← perDegreeConvertedVector_eq_checkVector (part := false) (a := a) (W := W) (k := k)
    hw parent width x m]
  exact perDegreeConvertedVector_getD_im (a := a) (W := W) (k := k) hw parent width x l m d

/-- **Every entry is a valid fraction**, so the solver's validity obligation on
this side is discharged on the actual converted packet. -/
theorem perDegreeCheckRowVector_valid {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    ∀ q ∈ walshCheckVectorOf part
        (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
          m), hermiteFractionValid q := by
  rw [← perDegreeConvertedVector_eq_checkVector (a := a) (W := W) (k := k) part hw parent
    width x m]
  exact perDegreeConvertedVector_valid (a := a) (W := W) (k := k) part hw parent width x m

/-- **The decoded real check entry is within target of the pinned check value**,
per degree, at the fixed production ordinal.  This is the *input* accuracy premise
of the solver on the plain-row side; the accuracy of the solver's *output* is not
claimed. -/
theorem perDegreeCheckRowVector_accuracy_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue ((walshCheckVectorOf true
          (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
            (laneOrdinal (a := a) (W := W) s hl g hg z t))).getD l.val d) : ℚ) : ℝ) -
        (((walshLiveCheckRe (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  rw [← perDegreeConvertedVector_eq_checkVector (part := true) (a := a) (W := W) (k := k)
    hw parent width x]
  exact perDegreeConvertedVector_accuracy_re (a := a) (W := W) hw parent hacc hpos hd hdepth
    hvol width x l d hcrit hsrc hx hl g hg t z

/-- The imaginary companion. -/
theorem perDegreeCheckRowVector_accuracy_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue ((walshCheckVectorOf false
          (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x
            (laneOrdinal (a := a) (W := W) s hl g hg z t))).getD l.val d) : ℚ) : ℝ) -
        (((walshLiveCheckIm (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  rw [← perDegreeConvertedVector_eq_checkVector (part := false) (a := a) (W := W) (k := k)
    hw parent width x]
  exact perDegreeConvertedVector_accuracy_im (a := a) (W := W) hw parent hacc hpos hd hdepth
    hvol width x l d hcrit hsrc hx hl g hg t z

/-! ## 7. The row adapter, named and specified -/

/-- **The packet adapter, as a specification.**  One converted lane row
(`Data s`, i.e. `ℕ → Dusk.Grain s.w`) read out lane by lane into the `Dusk.Pair`
row list the check producer consumes, over the layout's own `laneCount`.

This is a *definition*, not a tape program: the lane has no producer that reshapes
a packet's send tree into these row lists, so the rows are an input to
`walshCheckSolve` (see the header notes).  Recording it here fixes the interface
the missing adapter has to meet. -/
noncomputable def walshRowOfData {a W : ℕ} {s : Shape} {k : ℕ}
    (width : s.w = FixedPoint.componentBits k) (y : Data s) : List Dusk.Pair :=
  List.ofFn (fun m : Fin (laneCount a W s) => Dusk.mark (asRecord width (y m.val)))

/-- **The check rows are exactly the converted packet rows**, read through the
adapter.  So no reshaping is hidden: `perDegreeCheckRows` *is* the adapter applied
to the pinned converted row. -/
theorem perDegreeCheckRows_eq_rowOfData {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) :
    perDegreeCheckRows (a := a) (W := W) (k := k) hw (parent := parent) width x l =
      walshRowOfData (a := a) (W := W) (s := s) (k := k) width
        (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l) :=
  rfl

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDyadicGeometry

/-!
# Label header: the realized packet width `W = N * (R * C)` and its dyadic geometry

For a packet-description-regime realized row count `R` and clock count `C`
(both `WidePacket cutoff → ℕ` with `Staff.Realizes (descRegime cutoff)`
certificates), the batch width of chapter 01 of the completion-proof handoff
(`intmult-handoff/completion-proof/01-native-layout.md` §1: `J = R * C`,
`W = N * J`, `b = clog₂ W`, `L = 2^b`) is the concrete quantity

  `labelW parameter R C i = stageLabelCount parameter i.1.n * (R i * C i)`

i.e. `W i = N i * (R i * C i)` with `N i = stageLabelCount parameter i.1.n`
the Hamming label count at the packet width `i.1.n`.

This module constructs, with no extra hypotheses beyond realizability of
`R, C` and the dyadic fit bound `W i ≤ 2 ^ i.1.n`:

* `labelW`: the actual width function, realized in `descRegime cutoff` by
  composing the existing `stageLabelCount_realizes` (PivotHeader) with the
  given `R, C` realizability certificates via `Staff.Realizes.times`
  (`labelW_realizes`).
* `labelW_gt_one`: `1 < W i` pointwise, from `1 < stageLabelCount`
  (`stageLabelCount_gt_one`, proved below from positivity of the dyadic
  radix exponent: `labelRadixExponent m d = (m-1).log2 / d + 1 ≥ 1`, so the
  alphabet `q = 2^k > 1` and both powers `(q^(2p-1))^(2p-1)` exceed `1`)
  and positivity of `R, C`.
* `labelGeometry`: the actual `NativeGeometry cutoff parameter` obtained by
  feeding `labelW` through `dyadicGeometry`
  (`AdaptiveNativeDyadicGeometry`), with fragment
  `fun i => Nat.clog 2 (W i)`, realized by `labelW_realizes` and fitting
  by the supplied bound. Its fragment is positive (`labelGeometry_pos`)
  by `labelW_gt_one` and `Nat.clog_pos`.
* `labelW_le`: the label-count bound
  `N i ≤ (2 + stageArity parameter i.1.n) ^ 9200`
  (`stageLabelCount_poly_arity`, Generator), transported to
  `W i ≤ (2 + stageArity parameter i.1.n) ^ 9200 * (R i * C i)`.

## Exact residual hypotheses (not provable from positivity alone)

* `hRpos : ∀ i, 0 < R i` and `hCpos : ∀ i, 0 < C i` are needed for
  `1 < W i` (if `R i = 0` or `C i = 0` then `W i = 0`).
* The dyadic fit `hfit : ∀ i, W i ≤ 2 ^ i.1.n` is needed to build a
  `NativeGeometry` (its `fits` field is `Nat.clog 2 (W i) ≤ i.1.n`).
  This is the wide-branch guard `w ≥ b` of chapter 01 §1; it does not
  follow from realizability or positivity of `R, C` (arbitrarily large
  realized `R` would violate it), so it is kept as an explicit hypothesis
  of `labelGeometry` rather than hidden.
-/

namespace AdaptiveTape.InterchangeNativeLabelHeader

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeDyadicGeometry

noncomputable section

variable {cutoff parameter : ℕ} {R C : WidePacket cutoff → ℕ}

/-!## §1. The label width `W = N * (R * C)` -/

/-- **The label batch width** `W i = stageLabelCount parameter i.1.n * (R i * C i)`:
label count times the row-by-clock batch `J = R * C` (chapter 01 §1). -/
def labelW (parameter : ℕ) (R C : WidePacket cutoff → ℕ) :
    WidePacket cutoff → ℕ :=
  fun i => stageLabelCount parameter i.1.n * (R i * C i)

/-- Pointwise unfolding of `labelW`. -/
theorem labelW_apply (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) :
    labelW parameter R C i =
      stageLabelCount parameter i.1.n * (R i * C i) := rfl

/-!## §2. `1 < stageLabelCount`, hence `1 < W` for positive `R, C` -/

/-- The dyadic radix exponent is positive: by definition
`labelRadixExponent m d = (m - 1).log2 / d + 1 ≥ 1`
(`InterchangeOuterSize.lean`), and
`stageRadixExponent parameter w =
  adaptiveLabelRadixExponent (stagePrime parameter w) (stageArity parameter w)`. -/
theorem stageRadixExponent_pos (parameter w : ℕ) :
    0 < stageRadixExponent parameter w := by
  unfold stageRadixExponent adaptiveLabelRadixExponent labelRadixExponent
  generalize (stageArity parameter w *
      adaptiveRankSavingConstant (stagePrime parameter w) - 1).log2 /
    stagePrime parameter w ^ 2 = k
  omega

/-- The dyadic alphabet exceeds one: `1 < 2 ^ k` for `0 < k`. -/
theorem stageAlphabet_gt_one (parameter w : ℕ) :
    1 < stageAlphabet parameter w := by
  unfold stageAlphabet
  exact Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp (stageRadixExponent_pos parameter w))
    (by decide)

/-- **The label count exceeds one**, for every parameter and width:
`N = (q ^ (2p - 1)) ^ (2p - 1)` with `q > 1` (above), `p = stagePrime > 2`
(`stagePrime_spec`), so both exponents `2p - 1` are nonzero and each power
strictly exceeds `1`. -/
theorem stageLabelCount_gt_one (parameter w : ℕ) :
    1 < stageLabelCount parameter w := by
  have hq : 1 < stageAlphabet parameter w := stageAlphabet_gt_one parameter w
  have hp : 2 < stagePrime parameter w := (stagePrime_spec parameter w).2
  have h1 : 1 < (stageAlphabet parameter w) ^ (2 * stagePrime parameter w - 1) :=
    Nat.one_lt_pow (by omega) hq
  unfold stageLabelCount
  exact Nat.one_lt_pow (by omega) h1

/-- **Positivity of the label width:** if `R` and `C` are pointwise
positive then `1 < W i = N i * (R i * C i)` pointwise, since
`1 < N i` (`stageLabelCount_gt_one`) and `R i * C i ≥ 1`. -/
theorem labelW_gt_one (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    ∀ i : WidePacket cutoff, 1 < labelW parameter R C i := by
  intro i
  show 1 < stageLabelCount parameter i.1.n * (R i * C i)
  exact lt_of_lt_of_le (stageLabelCount_gt_one parameter i.1.n)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (hRpos i) (hCpos i)))

/-!## §3. `W` is realized in the description regime -/

/-- **The label width is realized in `descRegime cutoff`.** Compose the
existing `stageLabelCount_realizes` certificate for
`fun i => stageLabelCount parameter i.1.n` (PivotHeader) with the given
certificates for `R` and `C` via `Staff.Realizes.times`. -/
theorem labelW_realizes (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C) :
    Staff.Realizes (descRegime cutoff) (labelW parameter R C) :=
  (stageLabelCount_realizes cutoff parameter).times (hR.times hC)

/-!## §4. Label-count bound (`stageLabelCount_poly_arity`) -/

/-- **Label-count bound for `W`:** `W i ≤ (2 + stageArity parameter i.1.n) ^ 9200 * (R i * C i)`,
from `stageLabelCount_poly_arity` (`stageLabelCount parameter w ≤
(2 + stageArity parameter w) ^ 9200`) by monotonicity of multiplication. -/
theorem labelW_le (parameter : ℕ) (R C : WidePacket cutoff → ℕ) :
    ∀ i : WidePacket cutoff,
      labelW parameter R C i ≤
        (2 + stageArity parameter i.1.n) ^ 9200 * (R i * C i) :=
  fun i => Nat.mul_le_mul_right _ (stageLabelCount_poly_arity parameter i.1.n)

/-!## §5. The dyadic `NativeGeometry` for `W` -/

/-- **The label dyadic geometry**: the actual `NativeGeometry cutoff parameter`
whose fragment is `fun i => Nat.clog 2 (W i)` for
`W = labelW parameter R C`, obtained from `dyadicGeometry` fed with
`labelW_realizes` and the dyadic fit bound `hfit : ∀ i, W i ≤ 2 ^ i.1.n`
(the wide-branch guard `w ≥ b` of chapter 01 §1; see the header note). -/
def labelGeometry (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n) :
    NativeGeometry cutoff parameter :=
  dyadicGeometry (W := labelW parameter R C) (labelW_realizes parameter R C hR hC) hfit

/-- The fragment of the label geometry is `Nat.clog 2 (W i)`. -/
theorem labelGeometry_fragment (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n)
    (i : WidePacket cutoff) :
    (labelGeometry parameter R C hR hC hfit).fragment i =
      Nat.clog 2 (labelW parameter R C i) := rfl

/-- The fragment of the label geometry is realized in `descRegime cutoff`. -/
theorem labelGeometry_realizes (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n) :
    Staff.Realizes (descRegime cutoff)
      (labelGeometry parameter R C hR hC hfit).fragment :=
  dyadic_realizes (labelW_realizes parameter R C hR hC)

/-- The fragment of the label geometry fits inside the packet width. -/
theorem labelGeometry_fits (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n) :
    ∀ i : WidePacket cutoff,
      (labelGeometry parameter R C hR hC hfit).fragment i ≤
        i.1.n :=
  fun i => Nat.clog_le_of_le_pow (hfit i)

/-- **Positivity of the label geometry's fragment:** under pointwise
positivity of `R, C`, `0 < Nat.clog 2 (W i)` since `1 < W i`
(`labelW_gt_one`). -/
theorem labelGeometry_pos (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    ∀ i : WidePacket cutoff,
      0 < (labelGeometry parameter R C hR hC hfit).fragment i :=
  fun i => Nat.clog_pos (by decide) (labelW_gt_one parameter R C hRpos hCpos i)

/-- Upper dyadic bound for the label width: `W i ≤ 2 ^ fragment i`
(the padded length `L = 2 ^ fragment` dominates `W`). -/
theorem labelW_le_two_pow_fragment (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n)
    (i : WidePacket cutoff) :
    labelW parameter R C i ≤
      2 ^ (labelGeometry parameter R C hR hC hfit).fragment i :=
  Nat.le_pow_clog (by decide) _

/-!## §6. Packaged existential header -/

/-- **Packaged label header.** Given realized, pointwise positive `R, C` and
the dyadic fit bound, there is an actual `NativeGeometry cutoff parameter`
(the dyadic geometry of `labelW parameter R C`) whose fragment is
`Nat.clog 2 (stageLabelCount parameter i.1.n * (R i * C i))`, is realized in
`descRegime cutoff`, is positive, fits, and satisfies the label-count bound
`W i ≤ (2 + stageArity parameter i.1.n) ^ 9200 * (R i * C i)`. -/
theorem exists_labelGeometry (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hfit : ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n) :
    ∃ G : NativeGeometry cutoff parameter,
      (∀ i : WidePacket cutoff,
        G.fragment i =
          Nat.clog 2 (stageLabelCount parameter i.1.n * (R i * C i))) ∧
      Staff.Realizes (descRegime cutoff) G.fragment ∧
      (∀ i : WidePacket cutoff, 0 < G.fragment i) ∧
      (∀ i : WidePacket cutoff, G.fragment i ≤ i.1.n) ∧
      (∀ i : WidePacket cutoff,
        labelW parameter R C i ≤
          (2 + stageArity parameter i.1.n) ^ 9200 * (R i * C i)) := by
  refine ⟨labelGeometry parameter R C hR hC hfit,
    fun i => rfl,
    labelGeometry_realizes parameter R C hR hC hfit,
    labelGeometry_pos parameter R C hR hC hfit hRpos hCpos,
    labelGeometry_fits parameter R C hR hC hfit,
    labelW_le parameter R C⟩

#print axioms stageRadixExponent_pos
#print axioms stageAlphabet_gt_one
#print axioms stageLabelCount_gt_one
#print axioms labelW_gt_one
#print axioms labelW_realizes
#print axioms labelW_le
#print axioms labelGeometry
#print axioms labelGeometry_fragment
#print axioms labelGeometry_realizes
#print axioms labelGeometry_fits
#print axioms labelGeometry_pos
#print axioms labelW_le_two_pow_fragment
#print axioms exists_labelGeometry

end

end AdaptiveTape.InterchangeNativeLabelHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeAdaptiveTemplate
import InterchangeAdaptivePhysicalFamily
import InterchangeExecutableReference
import InterchangeExecutableReduction
import InterchangeExplicitCode
import AdaptiveCountPredictor

/-!
# Effective Width-Uniform Stage and Template Generator

This file replaces the existential per-width stage witnesses in
`InterchangeAdaptiveFamily.lean` (`exists_adaptive_stage_eventually`) and
`InterchangeAdaptivePhysicalFamily.lean` (`exists_adaptive_physical_rectangle`)
with an explicit, computable width-parameterized generator above a fixed cutoff.

For a width `w` (with schedule shift `parameter`, default `80`), the generator
deterministically produces:
1. The adaptive arity `m = interchangeArity parameter w`, Hamming prime
   `p = adaptivePrimeForArity m`, dyadic radix exponent
   `k = adaptiveLabelRadixExponent p m`, alphabet `q = 2^k`, reserve dimension
   `a = (2*p - 1) * q^(2*p - 1)`, and label count `N = (q^(2*p - 1))^(2*p - 1)`.
2. Explicit computable enumerations of all Hamming words and labels, and a
   choice-free reference point selector for every Hamming rectangle.
3. Explicit computable pivot star reduction (`finiteReductionOutput`) with at
   most `3 * r` star batches and a deterministic prime radix `b` and `Pinpoint b`
   coefficient table (`listCoefficientPrime`, `listCoefficientTable`).
4. Explicit predictor/repair clock parameters (`SwapRepair.order m`,
   `halfCode (p - 1)`, and the executable integer predictor `binaryPredictorValue`),
   plus the computable repair tape compiler from `InterchangeROMRepair.Raw`.
5. Explicit polynomial-in-`m` size/generation bounds and an explicit proof that
   every polynomial in `2 + m` is strictly below `exp((1 / 24) * log (2 + w))`
   above a concrete width cutoff.
6. The sharp one-frame ledger charge, logarithmic width drop, and eventual
   valid ROM / stage-kernel / physical-rectangle instantiations at the exact
   deterministic schedule `(m, p, k)`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace AdaptiveTape

open Filter Asymptotics
open NearSquareRoot.Interchange
open NearSquareRoot.Interchange.StageKernel
open NearSquareRoot.InterchangeROMBinary
open NearSquareRoot.InterchangeROMRepair
open IntegerMultiplication IntegerMultiplication.Port
open OAI.LinearAlgebra.FiniteFourier

/-! ## 1. Computable width-parameterized stage parameters -/

/-- Explicit width cutoff ensuring `(5 * 2^parameter)^2 ≤ Nat.log 2 (2 + w)`. -/
def stageWidthCutoff (parameter : ℕ) : ℕ :=
  2 ^ ((5 * 2 ^ parameter) ^ 2)

/-- Computable adaptive arity for width `w`. -/
def stageArity (parameter w : ℕ) : ℕ :=
  _root_.AdaptiveTape.interchangeArity parameter w

/-- Computable Hamming prime for width `w`. -/
def stagePrime (parameter w : ℕ) : ℕ :=
  adaptivePrimeForArity (stageArity parameter w)

/-- Computable dyadic radix exponent `k` for width `w`. -/
def stageRadixExponent (parameter w : ℕ) : ℕ :=
  adaptiveLabelRadixExponent (stagePrime parameter w) (stageArity parameter w)

/-- Computable dyadic alphabet size `q = 2^k` for width `w`. -/
def stageAlphabet (parameter w : ℕ) : ℕ :=
  2 ^ stageRadixExponent parameter w

/-- Computable reserve dimension `a = (2*p - 1) * q^(2*p - 1)` for width `w`. -/
def stageReserve (parameter w : ℕ) : ℕ :=
  (2 * stagePrime parameter w - 1) * (stageAlphabet parameter w) ^ (2 * stagePrime parameter w - 1)

/-- Computable Hamming label count `N = (q^(2*p - 1))^(2*p - 1)` for width `w`. -/
def stageLabelCount (parameter w : ℕ) : ℕ :=
  ((stageAlphabet parameter w) ^ (2 * stagePrime parameter w - 1)) ^ (2 * stagePrime parameter w - 1)

/-- Computable pencil order `Sizes.pencilOrder m` (equals `SwapRepair.order m`) for width `w`. -/
def stagePencilOrder (parameter w : ℕ) : ℕ :=
  InterchangeROMRepair.Sizes.pencilOrder (stageArity parameter w)

theorem stagePencilOrder_eq_swapRepair_order (parameter w : ℕ) :
    stagePencilOrder parameter w = SwapRepair.order (stageArity parameter w) :=
  InterchangeROMRepair.Sizes.pencilOrder_eq (stageArity parameter w)

/-- Computable inverse-of-2 code `(p + 1) / 2` in `ZMod p` for width `w`. -/
def stageHalfCode (parameter w : ℕ) : ℕ :=
  Raw.halfCode (stagePrime parameter w - 1)

theorem stageWidthCutoff_log_ge (parameter w : ℕ)
    (hw : stageWidthCutoff parameter ≤ w) :
    (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + w) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  exact hw.trans (Nat.le_add_left w 2)

theorem stageArity_ge_two (parameter w : ℕ) : 2 ≤ stageArity parameter w := by
  dsimp [stageArity, _root_.AdaptiveTape.interchangeArity]
  have hp : 1 ≤ 2 ^ _root_.AdaptiveTape.interchangeExponent parameter w :=
    Nat.one_le_pow _ 2 (by decide)
  omega

theorem stagePrime_spec (parameter w : ℕ) :
    (stagePrime parameter w).Prime ∧ 2 < stagePrime parameter w := by
  have hspec := adaptivePrimeForArity_spec (stageArity parameter w)
  have h3 : 3 ≤ max 3 (adaptiveScaleRoot
      (Nat.log 2 (2 + stageArity parameter w) /
        Nat.log 2 (2 + Nat.log 2 (2 + stageArity parameter w)))) :=
    le_max_left _ _
  refine ⟨hspec.2.2, ?_⟩
  change 2 < adaptivePrimeForArity (stageArity parameter w)
  omega

theorem stagePrime_ne_zero (parameter w : ℕ) : stagePrime parameter w ≠ 0 :=
  (stagePrime_spec parameter w).1.ne_zero

theorem stageReserve_eq_hammingReserve (parameter w : ℕ) :
    stageReserve parameter w =
      hammingReserve (stagePrime parameter w) (stageRadixExponent parameter w) := by
  simp [stageReserve, stageAlphabet, hammingReserve, Word, Fintype.card_fin]

theorem stageLabelCount_eq_card (parameter w : ℕ) :
    stageLabelCount parameter w =
      Fintype.card (HammingLabels (stagePrime parameter w) (stageRadixExponent parameter w)) := by
  simp [stageLabelCount, stageAlphabet, HammingLabels, Label, Word, Fintype.card_fin]

theorem stageHalfCode_spec (parameter w : ℕ) :
    2 * (stageHalfCode parameter w : ZMod (stagePrime parameter w)) = 1 := by
  have ⟨hp, hodd⟩ := stagePrime_spec parameter w
  unfold stageHalfCode
  generalize stagePrime parameter w = p at hp hodd ⊢
  cases p with
  | zero => omega
  | succ p' =>
    simpa using Raw.halfCode_spec (p := p') hp hodd

/-! ## 2. Concrete computable stage bundle -/

/-- All computable finite stage data generated deterministically from `(parameter, w)`.
Notice that no proof fields or `Classical.choice` calls enter the data fields. -/
structure GeneratedStageData (parameter w : ℕ) where
  arity : ℕ
  prime : ℕ
  radixExponent : ℕ
  alphabet : ℕ
  reserve : ℕ
  labelCount : ℕ
  pencilOrder : ℕ
  halfCode : ℕ
  words : List (Word prime alphabet)
  labels : List (Label prime alphabet)
  rectReference : (r : Rectangle (Label prime alphabet)) → Option (RectanglePoint r)
  reduceAddress : {r : ℕ} → Matrix (Fin r) (Fin r) ℚ → ReductionOutput (Fin r)
  coefficientRadix : ℕ → List ℚ → ℕ
  coefficientTable : (threshold : ℕ) → (cs : List ℚ) →
    ℚ → Pinpoint (listCoefficientPrime (max threshold reserve) cs).n
  predictorValue : ZMod 2 → ℕ → ℤ → ℤ

/-- Deterministic, computable generator producing the full stage bundle for width `w`. -/
def generateStageData (parameter w : ℕ) : GeneratedStageData parameter w :=
  let m := stageArity parameter w
  let p := stagePrime parameter w
  let k := stageRadixExponent parameter w
  let q := stageAlphabet parameter w
  let a := stageReserve parameter w
  let N := stageLabelCount parameter w
  let ord := stagePencilOrder parameter w
  let half := stageHalfCode parameter w
  { arity := m
    prime := p
    radixExponent := k
    alphabet := q
    reserve := a
    labelCount := N
    pencilOrder := ord
    halfCode := half
    words := hammingWordEnumeration p q
    labels := hammingLabelEnumeration p q
    rectReference := fun r => hammingRectangleReference? r
    reduceAddress := fun {r} M => finiteReductionOutput r M
    coefficientRadix := fun threshold cs => (listCoefficientPrime (max threshold a) cs).n
    coefficientTable := fun threshold cs => listCoefficientTable (max threshold a) cs
    predictorValue := fun phase count start => binaryPredictorValue phase count start ord }

/-! ## 3. Verified correctness of every generated component -/

theorem generateStageData_words_complete (parameter w : ℕ)
    (x : Word (stagePrime parameter w) (stageAlphabet parameter w)) :
    x ∈ (generateStageData parameter w).words :=
  hammingWordEnumeration_complete _ _ x

theorem generateStageData_words_length (parameter w : ℕ) :
    (generateStageData parameter w).words.length =
      (stageAlphabet parameter w) ^ (2 * stagePrime parameter w - 1) :=
  hammingWordEnumeration_length _ _

theorem generateStageData_labels_complete (parameter w : ℕ)
    (v : Label (stagePrime parameter w) (stageAlphabet parameter w)) :
    v ∈ (generateStageData parameter w).labels :=
  hammingLabelEnumeration_complete _ _ v

theorem generateStageData_labels_length (parameter w : ℕ) :
    (generateStageData parameter w).labels.length = stageLabelCount parameter w :=
  hammingLabelEnumeration_length _ _

theorem generateStageData_rectReference_some (parameter w : ℕ)
    (r : Rectangle (Label (stagePrime parameter w) (stageAlphabet parameter w)))
    (hne : Nonempty (RectanglePoint r)) :
    ∃ ref, (generateStageData parameter w).rectReference r = some ref :=
  hammingRectangleReference?_some r hne

theorem generateStageData_reduceAddress_spec (parameter w r : ℕ)
    (M : Matrix (Fin r) (Fin r) ℚ) :
    ((generateStageData parameter w).reduceAddress M).Spec M (3 * r) :=
  finiteReductionOutput_spec r M

theorem generateStageData_coefficientRadix_spec (parameter w threshold : ℕ) (cs : List ℚ) :
    let b := (generateStageData parameter w).coefficientRadix threshold cs
    let floor := listCoefficientFloor (max threshold (stageReserve parameter w)) cs
    b.Prime ∧ threshold < b ∧ stageReserve parameter w < b ∧
      floor < b ∧ b < Fifths.Modulus.rangeSize floor := by
  dsimp only [generateStageData]
  have hspec := listCoefficientPrime_spec (max threshold (stageReserve parameter w)) cs
  have hprime := (listCoefficientPrime (max threshold (stageReserve parameter w)) cs).prime
  have hfloor : max threshold (stageReserve parameter w) ≤
      listCoefficientFloor (max threshold (stageReserve parameter w)) cs := by
    dsimp [listCoefficientFloor]
    omega
  refine ⟨hprime, ?_, ?_, hspec.1, hspec.2⟩
  · exact lt_of_le_of_lt ((le_max_left _ _).trans hfloor) hspec.1
  · exact lt_of_le_of_lt ((le_max_right _ _).trans hfloor) hspec.1

theorem generateStageData_coefficientTable_spec (parameter w threshold : ℕ) (cs : List ℚ) :
    ∀ q ∈ cs,
      ((generateStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, Token q (((generateStageData parameter w).coefficientTable threshold cs q).stamp f) :=
  listCoefficientTable_spec (max threshold (stageReserve parameter w)) cs

/-- Combined coefficient stream for a finite catalog of rational address matrices. -/
def catalogCoefficientStream {r : ℕ} (Ms : List (Matrix (Fin r) (Fin r) ℚ)) : List ℚ :=
  (Ms.map fun M => (finiteReductionOutput r M).coefficientStream).flatten

theorem mem_catalogCoefficientStream {r : ℕ} {Ms : List (Matrix (Fin r) (Fin r) ℚ)}
    {M : Matrix (Fin r) (Fin r) ℚ} (hM : M ∈ Ms) {q : ℚ}
    (hq : q ∈ (finiteReductionOutput r M).coefficientStream) :
    q ∈ catalogCoefficientStream Ms := by
  unfold catalogCoefficientStream
  exact List.mem_flatten.mpr ⟨(finiteReductionOutput r M).coefficientStream,
    List.mem_map.mpr ⟨M, hM, rfl⟩, hq⟩

theorem generateStageData_catalog_code_spec (parameter w threshold r : ℕ)
    (Ms : List (Matrix (Fin r) (Fin r) ℚ)) :
    let cs := catalogCoefficientStream Ms
    ∀ M ∈ Ms, ∀ q ∈ (finiteReductionOutput r M).coefficientStream,
      ((generateStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, Token q (((generateStageData parameter w).coefficientTable threshold cs q).stamp f) := by
  intro cs M hM q hq
  exact generateStageData_coefficientTable_spec parameter w threshold cs q
    (mem_catalogCoefficientStream hM hq)

/-! ## 4. Polynomial-in-`m` size bounds for all generated stage parameters -/

private theorem two_pow_log2_le (n : ℕ) (hn : 0 < n) : 2 ^ Nat.log 2 n ≤ n :=
  Nat.pow_log_le_self 2 hn.ne'

private theorem rankSaving_exponent_le_two_thousand_log {m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    p ^ 2 * (1 + (p - 1) * (Nat.log 2 (2 * p) + 1)) ≤ 2000 * Nat.log 2 (2 + m) := by
  dsimp only
  let t := Nat.log 2 (2 + m)
  let L := Nat.log 2 (2 + t)
  let p := adaptivePrimeForArity m
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hLle : L ≤ t + 2 := by
    dsimp [L]
    calc
      Nat.log 2 (2 + t) ≤ 2 ^ (Nat.log 2 (2 + t)) :=
        Nat.le_of_lt (Nat.lt_two_pow_self (n := Nat.log 2 (2 + t)))
      _ ≤ 2 + t := Nat.pow_log_le_self 2 (by omega)
      _ = t + 2 := by omega
  have hp3 := adaptivePrimeForArity_cube_bound m
  have hp3' : p ^ 3 ≤ 216 + 64 * (t / L) := by simpa [p, t, L] using hp3
  have hpc := adaptivePrimeForArity_clog_two_mul hm
  have hpc' : Nat.clog 2 (2 * p) ≤ L + 5 := by simpa [p, t, L] using hpc
  have hpFact : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hlogp : Nat.log 2 (2 * p) ≤ L + 5 := by
    have hpos : 0 < 2 * p := by have := hpFact.out.two_le; omega
    have hl : Nat.log 2 (2 * p) ≤ Nat.clog 2 (2 * p) := by
      have h1 := Nat.pow_log_le_self 2 hpos.ne'
      have h2 := Nat.le_pow_clog (by decide : 1 < 2) (2 * p)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
    exact hl.trans hpc'
  have hfactor : 1 + (p - 1) * (Nat.log 2 (2 * p) + 1) ≤ p * (L + 8) := by
    have hu : Nat.log 2 (2 * p) + 1 ≤ L + 7 := by omega
    calc
      1 + (p - 1) * (Nat.log 2 (2 * p) + 1) ≤ 1 + (p - 1) * (L + 7) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) hu) 1
      _ ≤ 1 + p * (L + 7) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (L + 7) (Nat.sub_le p 1)) 1
      _ ≤ p * (L + 8) := by nlinarith [hpFact.out.two_le]
  have hcharge : p ^ 2 * (1 + (p - 1) * (Nat.log 2 (2 * p) + 1)) ≤ p ^ 3 * (L + 8) := by
    calc
      _ ≤ p ^ 2 * (p * (L + 8)) := Nat.mul_le_mul_left (p ^ 2) hfactor
      _ = p ^ 3 * (L + 8) := by ring
  have hquot : t / L * (L + 8) ≤ 9 * t := by
    have h1 : t / L * L ≤ t := Nat.div_mul_le_self _ _
    have h2 : t / L * 8 ≤ 8 * t := by
      calc t / L * 8 = 8 * (t / L) := by ring
        _ ≤ 8 * t := Nat.mul_le_mul_left 8 (Nat.div_le_self _ _)
    calc
      t / L * (L + 8) = t / L * L + t / L * 8 := by ring
      _ ≤ t + 8 * t := Nat.add_le_add h1 h2
      _ = 9 * t := by ring
  have htot : p ^ 3 * (L + 8) ≤ 216 * L + 1728 + 576 * t := by
    calc
      p ^ 3 * (L + 8) ≤ (216 + 64 * (t / L)) * (L + 8) := Nat.mul_le_mul_right _ hp3'
      _ = 216 * L + 1728 + 64 * (t / L * (L + 8)) := by ring
      _ ≤ 216 * L + 1728 + 64 * (9 * t) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 64 hquot) _
      _ = 216 * L + 1728 + 576 * t := by ring
  have hlin : 216 * L + 1728 + 576 * t ≤ 2000 * t := by omega
  exact hcharge.trans (htot.trans hlin)

/-- The Hamming rank-saving constant is polynomial in `2 + m` (explicit degree 2000). -/
theorem adaptiveRankSavingConstant_poly_arity {m : ℕ} (hm : 2 ≤ m) :
    adaptiveRankSavingConstant (adaptivePrimeForArity m) ≤ (2 + m) ^ 2000 := by
  let p := adaptivePrimeForArity m
  have : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hpow := adaptiveRankSavingConstant_le_pow2 p
  have hexp := rankSaving_exponent_le_two_thousand_log hm
  have hbase : 2 ^ Nat.log 2 (2 + m) ≤ 2 + m := two_pow_log2_le (2 + m) (by omega)
  calc
    adaptiveRankSavingConstant p
        ≤ 2 ^ (p ^ 2 * (1 + (p - 1) * (Nat.log 2 (2 * p) + 1))) := hpow
    _ ≤ 2 ^ (2000 * Nat.log 2 (2 + m)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    _ = (2 ^ Nat.log 2 (2 + m)) ^ 2000 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (2 + m) ^ 2000 := Nat.pow_le_pow_left hbase 2000

/-- `q^(p^2)` is polynomial in `2 + m` (explicit degree 2300). -/
theorem stageAlphabet_pow_sq_poly_arity {m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    let q := 2 ^ adaptiveLabelRadixExponent p m
    q ^ (p ^ 2) ≤ (2 + m) ^ 2300 := by
  dsimp only
  let p := adaptivePrimeForArity m
  let q := 2 ^ adaptiveLabelRadixExponent p m
  have : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hwin := (adaptive_radix_power_window (p := p) (m := m) hm).2
  have hrank := adaptiveRankSavingConstant_poly_arity hm
  have ht : 2 ≤ Nat.log 2 (2 + m) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num; omega
  have hp3 := adaptivePrimeForArity_cube_bound m
  have hp2_le : p ^ 2 ≤ 299 * Nat.log 2 (2 + m) := by
    have hdiv : Nat.log 2 (2 + m) / Nat.log 2 (2 + Nat.log 2 (2 + m)) ≤ Nat.log 2 (2 + m) :=
      Nat.div_le_self _ _
    have hp1 : 1 ≤ p := (adaptivePrimeForArity_spec m).2.2.one_lt.le
    have hle : p ^ 2 ≤ p ^ 3 := by
      calc p ^ 2 = p ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hp1
        _ = p ^ 3 := by ring
    have hp3_lin : p ^ 3 ≤ 216 + 64 * Nat.log 2 (2 + m) := by
      calc p ^ 3 ≤ 216 + 64 * (Nat.log 2 (2 + m) / Nat.log 2 (2 + Nat.log 2 (2 + m))) := hp3
        _ ≤ 216 + 64 * Nat.log 2 (2 + m) := Nat.add_le_add_left (Nat.mul_le_mul_left 64 hdiv) _
    omega
  have h2p2 : 2 ^ (p ^ 2) ≤ (2 + m) ^ 299 := by
    calc
      2 ^ (p ^ 2) ≤ 2 ^ (299 * Nat.log 2 (2 + m)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hp2_le
      _ = (2 ^ Nat.log 2 (2 + m)) ^ 299 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (2 + m) ^ 299 := Nat.pow_le_pow_left (two_pow_log2_le (2 + m) (by omega)) 299
  calc
    q ^ (p ^ 2) ≤ 2 ^ (p ^ 2) * (m * adaptiveRankSavingConstant p) := hwin.le
    _ ≤ (2 + m) ^ 299 * ((2 + m) * (2 + m) ^ 2000) :=
      Nat.mul_le_mul h2p2 (Nat.mul_le_mul (by omega) hrank)
    _ = (2 + m) ^ 2300 := by rw [← pow_succ', ← pow_add]

/-- The reserve dimension `a` is polynomial in `2 + m`. -/
theorem stageReserve_poly_arity (parameter w : ℕ) :
    stageReserve parameter w ≤ 8 * (2 + stageArity parameter w) ^ 2301 := by
  let m := stageArity parameter w
  let p := stagePrime parameter w
  let q := stageAlphabet parameter w
  have hm : 2 ≤ m := stageArity_ge_two parameter w
  have ⟨_, hodd⟩ := stagePrime_spec parameter w
  have hodd' : 2 < p := hodd
  have h2p1_le_p2 : 2 * p - 1 ≤ p ^ 2 := by
    have : 2 * p ≤ p ^ 2 := by nlinarith
    omega
  have hqpos : 0 < q := by dsimp [q, stageAlphabet]; positivity
  have hqpow : q ^ (2 * p - 1) ≤ q ^ (p ^ 2) := Nat.pow_le_pow_right hqpos h2p1_le_p2
  have hqp2 : q ^ (p ^ 2) ≤ (2 + m) ^ 2300 := stageAlphabet_pow_sq_poly_arity hm
  have hp_le : 2 * p - 1 ≤ 8 * (2 + m) := by
    have h4 := adaptivePrimeForArity_le_four_log hm
    have hlog : Nat.log 2 (2 + m) ≤ 2 + m :=
      (Nat.lt_two_pow_self.le).trans (two_pow_log2_le (2 + m) (by omega))
    change 2 * adaptivePrimeForArity m - 1 ≤ 8 * (2 + m)
    omega
  calc
    stageReserve parameter w = (2 * p - 1) * q ^ (2 * p - 1) := rfl
    _ ≤ (8 * (2 + m)) * (2 + m) ^ 2300 := Nat.mul_le_mul hp_le (hqpow.trans hqp2)
    _ = 8 * (2 + m) ^ 2301 := by rw [mul_assoc, ← pow_succ']

/-- The Hamming label count `N` is polynomial in `2 + m`. -/
theorem stageLabelCount_poly_arity (parameter w : ℕ) :
    stageLabelCount parameter w ≤ (2 + stageArity parameter w) ^ 9200 := by
  let m := stageArity parameter w
  let p := stagePrime parameter w
  let q := stageAlphabet parameter w
  have hm : 2 ≤ m := stageArity_ge_two parameter w
  have ⟨_, hodd⟩ := stagePrime_spec parameter w
  have hqpos : 0 < q := by dsimp [q, stageAlphabet]; positivity
  have hexp : (2 * p - 1) * (2 * p - 1) ≤ p ^ 2 * 4 := by
    have : 2 * p - 1 ≤ 2 * p := Nat.sub_le _ _
    nlinarith
  have hqp2 : q ^ (p ^ 2) ≤ (2 + m) ^ 2300 := stageAlphabet_pow_sq_poly_arity hm
  calc
    stageLabelCount parameter w = (q ^ (2 * p - 1)) ^ (2 * p - 1) := rfl
    _ = q ^ ((2 * p - 1) * (2 * p - 1)) := by rw [← pow_mul]
    _ ≤ q ^ (p ^ 2 * 4) := Nat.pow_le_pow_right hqpos hexp
    _ = (q ^ (p ^ 2)) ^ 4 := by rw [pow_mul]
    _ ≤ ((2 + m) ^ 2300) ^ 4 := Nat.pow_le_pow_left hqp2 4
    _ = (2 + m) ^ 9200 := by rw [← pow_mul]

/-- The pencil order `SwapRepair.order m` is sublinear in `m` (in particular
bounded by `O(√(m * (1 + log m)))`). -/
theorem stagePencilOrder_bound (parameter w : ℕ) :
    ((4 * stagePencilOrder parameter w : ℕ) : ℝ) ≤
      80 * Real.sqrt ((stageArity parameter w : ℝ) * (1 + Real.log (stageArity parameter w))) := by
  let m := stageArity parameter w
  have hm : 2 ≤ m := stageArity_ge_two parameter w
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmpos : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have hlog : Real.log (2 * (m : ℝ)) ≤ 1 + Real.log m := by
    rw [Real.log_mul (by norm_num) hmpos.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hmpos.le)
  have hs1 : 1 ≤ Real.sqrt ((m : ℝ) * (1 + Real.log m)) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hm'
      (by linarith [Real.log_nonneg hm'] : 1 ≤ 1 + Real.log m))
  have h := SwapRepair.pencil_stages_le hm
  rw [stagePencilOrder_eq_swapRepair_order]
  push_cast
  linarith

/-- Integer polynomial upper bound on `stagePencilOrder` (`≤ 20 * (2 + m)`). -/
theorem stagePencilOrder_poly_arity (parameter w : ℕ) :
    stagePencilOrder parameter w ≤ 20 * (2 + stageArity parameter w) := by
  let m := stageArity parameter w
  have hm : 2 ≤ m := stageArity_ge_two parameter w
  have hreal := stagePencilOrder_bound parameter w
  have hm' : (0 : ℝ) ≤ m := by positivity
  have hlog : Real.log (m : ℝ) ≤ m := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by exact_mod_cast (by omega : 0 < m))]
  have hrad : (m : ℝ) * (1 + Real.log m) ≤ ((2 + m : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hsqrt : Real.sqrt ((m : ℝ) * (1 + Real.log m)) ≤ ((2 + m : ℕ) : ℝ) := by
    calc
      Real.sqrt ((m : ℝ) * (1 + Real.log m)) ≤ Real.sqrt (((2 + m : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hrad
      _ = ((2 + m : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have h4 : (4 : ℝ) * (stagePencilOrder parameter w : ℝ) ≤ 80 * ((2 + m : ℕ) : ℝ) := by
    have h1 : ((4 * stagePencilOrder parameter w : ℕ) : ℝ) =
        (4 : ℝ) * (stagePencilOrder parameter w : ℝ) := by push_cast; rfl
    linarith [mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 80)]
  have hnat : (stagePencilOrder parameter w : ℝ) ≤ (20 * (2 + m) : ℕ) := by
    push_cast at h4 ⊢; linarith
  exact_mod_cast hnat

/-! ## 5. Every polynomial in `2 + m` is strictly below `exp((1 / 24) * log (2 + w))` -/

/-- Explicit upper bound on `Real.log (2 + stageArity parameter w)` in terms of
`Real.sqrt (Real.log (2 + w))`. -/
theorem log_two_add_stageArity_le (parameter w : ℕ) :
    Real.log (2 + (stageArity parameter w : ℝ)) ≤
      Real.sqrt (Real.log (2 + (w : ℝ))) + 2 := by
  let e := _root_.AdaptiveTape.interchangeExponent parameter w
  let L := Nat.log 2 (2 + w)
  have h2m : (2 + stageArity parameter w : ℕ) ≤ 2 ^ (e + 2) := by
    dsimp [stageArity, _root_.AdaptiveTape.interchangeArity, e]
    have hpow : 1 ≤ 2 ^ _root_.AdaptiveTape.interchangeExponent parameter w :=
      Nat.one_le_pow _ 2 (by decide)
    have hmul : 2 ^ (_root_.AdaptiveTape.interchangeExponent parameter w + 2) =
        4 * 2 ^ _root_.AdaptiveTape.interchangeExponent parameter w := by
      rw [pow_add]; norm_num; ring
    omega
  have h2mR : (2 + (stageArity parameter w : ℝ)) ≤ (2 : ℝ) ^ (e + 2) := by
    exact_mod_cast h2m
  have hlog : Real.log (2 + (stageArity parameter w : ℝ)) ≤ ((e : ℝ) + 2) * Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 + stageArity parameter w) h2mR
    rw [Real.log_pow] at h
    simpa [Nat.cast_add] using h
  have hsqNat : (2 ^ parameter * e) ^ 2 ≤ L :=
    (_root_.AdaptiveTape.interchangeExponent_squared_bounds parameter w).1
  have he2_le_L : e ^ 2 ≤ L := by
    have h1 : 1 ≤ 2 ^ parameter := Nat.one_le_pow _ 2 (by decide)
    have h2 : e ≤ 2 ^ parameter * e := Nat.le_mul_of_pos_left e h1
    exact (Nat.pow_le_pow_left h2 2).trans hsqNat
  have hLpow : (2 : ℕ) ^ L ≤ 2 + w := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log (2 + (w : ℝ)) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
      (by exact_mod_cast hLpow : ((2 : ℝ) ^ L) ≤ 2 + (w : ℝ))
    simpa [Real.log_pow] using h
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he_mul_sq : ((e : ℝ) * Real.log 2) ^ 2 ≤ Real.log (2 + (w : ℝ)) := by
    have he2R : (e : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast he2_le_L
    calc
      ((e : ℝ) * Real.log 2) ^ 2 = (e : ℝ) ^ 2 * Real.log 2 * Real.log 2 := by ring
      _ ≤ (L : ℝ) * Real.log 2 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right he2R hln2_pos.le) hln2_le_one hln2_pos.le
        positivity
      _ = (L : ℝ) * Real.log 2 := by ring
      _ ≤ Real.log (2 + (w : ℝ)) := hLlog
  have he_le_sqrt : (e : ℝ) * Real.log 2 ≤ Real.sqrt (Real.log (2 + (w : ℝ))) := by
    calc
      (e : ℝ) * Real.log 2 = Real.sqrt (((e : ℝ) * Real.log 2) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.log (2 + (w : ℝ))) := Real.sqrt_le_sqrt he_mul_sq
  nlinarith [hlog, he_le_sqrt, hln2_le_one]

/-- Every polynomial `C * (2 + stageArity parameter w)^D` is bounded by
`exp((1 / 24) * log (2 + w))` above an explicit width threshold. -/
theorem poly_stageArity_le_exp_twentyfourth (parameter D : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ W₀ : ℕ, ∀ w : ℕ, W₀ ≤ w →
      C * ((2 + stageArity parameter w : ℕ) : ℝ) ^ D ≤
        Real.exp ((1 / 24 : ℝ) * Real.log (2 + (w : ℝ))) := by
  let K : ℝ := 48 * (D : ℝ) + 48 * (Real.log C + 2 * (D : ℝ)) + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
    have h0 : 0 ≤ 48 * (D : ℝ) + 48 * (Real.log C + 2 * (D : ℝ)) := by positivity
    linarith
  let T : ℕ := Nat.ceil (K ^ 2 / Real.log 2) + 1
  refine ⟨2 ^ T, fun w hw => ?_⟩
  have h2w : (2 : ℝ) ^ T ≤ 2 + (w : ℝ) := by
    exact_mod_cast (hw.trans (Nat.le_add_left w 2))
  have hy_ge : (T : ℝ) * Real.log 2 ≤ Real.log (2 + (w : ℝ)) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ T) h2w
    simpa [Real.log_pow] using h
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2_le_y : K ^ 2 ≤ Real.log (2 + (w : ℝ)) := by
    have hceil : K ^ 2 / Real.log 2 ≤ (T : ℝ) := by
      dsimp [T]
      have hc := Nat.le_ceil (K ^ 2 / Real.log 2)
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_right hceil hln2.le
    rw [div_mul_cancel₀ _ hln2.ne'] at hmul
    exact hmul.trans hy_ge
  let y := Real.log (2 + (w : ℝ))
  have hy0 : 0 ≤ y := le_trans (by positivity) hK2_le_y
  have hK_le_sqrt : K ≤ Real.sqrt y := by
    calc
      K = Real.sqrt (K ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hK2_le_y
  have hsqrt_le : K * Real.sqrt y ≤ y := by
    have h1 := mul_le_mul_of_nonneg_right hK_le_sqrt (Real.sqrt_nonneg y)
    rwa [Real.mul_self_sqrt hy0] at h1
  have hDsqrt : (D : ℝ) * Real.sqrt y ≤ (1 / 48 : ℝ) * y := by
    have h48D : 48 * (D : ℝ) ≤ K := by
      dsimp [K]
      have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
      linarith
    have := mul_le_mul_of_nonneg_right h48D (Real.sqrt_nonneg y)
    linarith
  have hconst : Real.log C + 2 * (D : ℝ) ≤ (1 / 48 : ℝ) * y := by
    have h48C : 48 * (Real.log C + 2 * (D : ℝ)) ≤ K := by
      dsimp [K]
      linarith
    have hK_le_y : K ≤ y := by
      have : K ≤ K ^ 2 := by nlinarith
      exact this.trans hK2_le_y
    linarith
  have hm_pos : (0 : ℝ) < ((2 + stageArity parameter w : ℕ) : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < C := zero_lt_one.trans_le hC
  have hlog_lhs :
      Real.log (C * ((2 + stageArity parameter w : ℕ) : ℝ) ^ D) ≤ (1 / 24 : ℝ) * y := by
    rw [Real.log_mul hC_pos.ne' (pow_ne_zero D hm_pos.ne'), Real.log_pow]
    have hstep := log_two_add_stageArity_le parameter w
    have hstep' : Real.log ((2 + stageArity parameter w : ℕ) : ℝ) ≤ Real.sqrt y + 2 := by
      simpa [y, Nat.cast_add] using hstep
    have hmul := mul_le_mul_of_nonneg_left hstep' (Nat.cast_nonneg D)
    linarith
  calc
    C * ((2 + stageArity parameter w : ℕ) : ℝ) ^ D
        = Real.exp (Real.log (C * ((2 + stageArity parameter w : ℕ) : ℝ) ^ D)) :=
          (Real.exp_log (mul_pos hC_pos (pow_pos hm_pos D))).symm
    _ ≤ Real.exp ((1 / 24 : ℝ) * y) := Real.exp_le_exp.mpr hlog_lhs

/-- Concrete generation work envelope for the computable stage data
(reserve + label count + word enumeration + reduction batches + pencil order). -/
def stageGenerationBudget (parameter w : ℕ) : ℕ :=
  stageReserve parameter w +
    stageLabelCount parameter w +
    (generateStageData parameter w).words.length +
    3 * (stageReserve parameter w + 2) +
    stagePencilOrder parameter w

/-- The complete stage generation budget is polynomial in `2 + m`. -/
theorem stageGenerationBudget_poly_arity (parameter w : ℕ) :
    stageGenerationBudget parameter w ≤ 67 * (2 + stageArity parameter w) ^ 9200 := by
  let m := stageArity parameter w
  let B := (2 + m) ^ 9200
  have hres : stageReserve parameter w ≤ 8 * (2 + m) ^ 2301 :=
    stageReserve_poly_arity parameter w
  have hlab : stageLabelCount parameter w ≤ B :=
    stageLabelCount_poly_arity parameter w
  have hord : stagePencilOrder parameter w ≤ 20 * (2 + m) :=
    stagePencilOrder_poly_arity parameter w
  have hwords : (generateStageData parameter w).words.length ≤ stageReserve parameter w := by
    rw [generateStageData_words_length]
    have h2p1 : 1 ≤ 2 * stagePrime parameter w - 1 := by
      have := (stagePrime_spec parameter w).2; omega
    exact Nat.le_mul_of_pos_left _ h2p1
  have hpow1 : (2 + m) ^ 2301 ≤ B :=
    Nat.pow_le_pow_right (by omega) (by decide : 2301 ≤ 9200)
  have hpow2 : (2 + m) ≤ B := by
    calc 2 + m = (2 + m) ^ 1 := (pow_one _).symm
      _ ≤ B := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 9200)
  have hpow3 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  change stageReserve parameter w + stageLabelCount parameter w +
      (generateStageData parameter w).words.length +
      3 * (stageReserve parameter w + 2) + stagePencilOrder parameter w ≤ 67 * B
  omega

/-- Above an explicit width cutoff, the complete stage generation budget is
strictly below `exp((1 / 24) * log (2 + w))`. -/
theorem stageGenerationBudget_le_exp_twentyfourth (parameter : ℕ) :
    ∃ W₀ : ℕ, stageWidthCutoff parameter ≤ W₀ ∧
      ∀ w : ℕ, W₀ ≤ w →
        (stageGenerationBudget parameter w : ℝ) ≤
          Real.exp ((1 / 24 : ℝ) * Real.log (2 + (w : ℝ))) := by
  obtain ⟨W₁, hpoly⟩ := poly_stageArity_le_exp_twentyfourth parameter 9200 (C := 67) (by norm_num)
  refine ⟨max (stageWidthCutoff parameter) W₁, le_max_left _ _, fun w hw => ?_⟩
  have h1 : (stageGenerationBudget parameter w : ℝ) ≤
      (67 : ℝ) * ((2 + stageArity parameter w : ℕ) : ℝ) ^ 9200 := by
    exact_mod_cast stageGenerationBudget_poly_arity parameter w
  exact h1.trans (hpoly w ((le_max_right _ _).trans hw))

/-! ## 6. Sharp one-frame ledger, width contraction, and effective ROM/stage bridge -/

/-- Above `stageWidthCutoff 80`, the deterministic schedule `(m, p, k)` satisfies
the exact sharp one-frame excess bound required by `PacketFrames.sharpClock`. -/
theorem effective_stage_sharp_charge {w : ℕ} (hw : stageWidthCutoff 80 ≤ w) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess (stagePrime 80 w) (stageArity 80 w))) ≤
      _root_.AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2 + (w : ℝ))) :=
  adaptiveNativeSharpSelectorCharge_le_fixed_profile (stageWidthCutoff_log_ge 80 w hw)

/-- Above `stageWidthCutoff parameter`, every child of width at most `w / m`
satisfies the logarithmic width drop required by `PacketFrames.sharpClock` and
`PacketFrames.sharpArena`. -/
theorem effective_stage_log_drop {parameter w child : ℕ}
    (hw : stageWidthCutoff parameter ≤ w)
    (hchild : child * stageArity parameter w ≤ w) :
    (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ parameter)) * Real.sqrt (Real.log (2 + (w : ℝ))) ≤
      Real.log (2 + (w : ℝ)) - Real.log (2 + (child : ℝ)) :=
  _root_.AdaptiveTape.interchangeArity_log_drop (stageWidthCutoff_log_ge parameter w hw) hchild

/-- Above an explicit cutoff, the deterministic schedule `(m, p, k)` at shift 80
yields a valid finite ROM datum `x : Interchange.Template.Data` with the EXACT
generated arity `x.m = stageArity 80 w` and Hamming prime `x.p = stagePrime 80 w`,
together with the stage generation budget bounded by `exp((1 / 24) * log (2 + w))`. -/
theorem effective_adaptive_rom_eventually (j threshold : ℕ) :
    ∃ W₀ : ℕ, stageWidthCutoff 80 ≤ W₀ ∧
      ∀ w : ℕ, W₀ ≤ w →
        ∃ x : Interchange.Template.Data,
          x.Valid j threshold ∧
          x.m = stageArity 80 w ∧
          x.p = stagePrime 80 w ∧
          Real.log (3 * Real.exp (adaptiveNativeRawExcess (stagePrime 80 w) (stageArity 80 w))) ≤
            _root_.AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2 + (w : ℝ))) := by
  obtain ⟨W₁, hbudget⟩ := Filter.eventually_atTop.mp
    (adaptiveNativeSchedule_ledgerTheta_lt_target_eventually j)
  refine ⟨max (stageWidthCutoff 80) W₁, le_max_left _ _, fun w hw => ?_⟩
  have hcut : stageWidthCutoff 80 ≤ w := (le_max_left _ _).trans hw
  have hW₁ : W₁ ≤ w := (le_max_right _ _).trans hw
  have hm : 2 ≤ (adaptiveNativeSchedule 80 w).arity := stageArity_ge_two 80 w
  have hb : adaptiveNativeLedgerTheta (adaptiveNativeSchedule 80 w).prime
      (adaptiveNativeSchedule 80 w).arity <
      ((adaptiveNativeSchedule 80 w).arity : ℝ) ^ Generator.targetExponent j := by
    simpa [adaptiveNativeSchedule] using hbudget w hW₁
  obtain ⟨x, hvalid, hxm, hxp⟩ :=
    adaptiveNativeSchedule_exists_valid_rom_of_budget 80 w j threshold hm hb
  exact ⟨x, hvalid, hxm, hxp, effective_stage_sharp_charge hcut⟩

/-- Computable repair tape compiler specialized to the deterministic stage
schedule `(p, m)` at any width `w`. -/
theorem effective_stage_repair_compiler :
    ∃ tape : ℕ → ℕ → Raw.Tape, Computable₂ tape ∧
      ∀ parameter w,
        Raw.Valid (stagePrime parameter w - 1)
          (Raw.rowCount (stageArity parameter w))
          (Raw.checkCount (stageArity parameter w))
          (stageArity parameter w)
          (InterchangeROMRepair.Sizes.pencilOrder (stageArity parameter w))
          (stageHalfCode parameter w)
          (tape (stagePrime parameter w - 1) (stageArity parameter w)) := by
  obtain ⟨tape, hcomp, hvalid⟩ := Raw.exists_compiler
  refine ⟨tape, hcomp, fun parameter w => ?_⟩
  have ⟨hp, hodd⟩ := stagePrime_spec parameter w
  have hm := stageArity_ge_two parameter w
  have hsub : stagePrime parameter w - 1 + 1 = stagePrime parameter w := by omega
  exact hvalid (stagePrime parameter w - 1) (stageArity parameter w)
    (by simpa [hsub] using hp) (by simpa [hsub] using hodd) hm

/-- Effective width-uniform replacement for `exists_adaptive_stage_eventually`:
for every target exponent index `j` and radix threshold, above an explicit width
cutoff, the deterministic computable schedule `(stageArity 80 w, stagePrime 80 w,
stageRadixExponent 80 w)` realizes a full `StageKernel`, `RectangleAtlas`,
`RectangleAtlas.Frame`, sharp one-frame ledger bound, and sub-`exp((1/24)*log(2+w))`
stage generation budget. -/
theorem effective_adaptive_stage_eventually (j threshold : ℕ) :
    ∃ W₀ : ℕ, stageWidthCutoff 80 ≤ W₀ ∧
      ∀ w : ℕ, W₀ ≤ w →
        let m := stageArity 80 w
        let p := stagePrime 80 w
        let k := stageRadixExponent 80 w
        letI : Fact p.Prime := ⟨(stagePrime_spec 80 w).1⟩
        ∃ (K : StageKernel p k m)
          (atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k))
          (b : ℕ),
          b.Prime ∧ threshold < b ∧ w < b ∧ bankWidth p k m < b ∧
          Nonempty (RectangleAtlas.Frame atlas m b) ∧
          ((↑(K.calls atlas * BatchRows.groups b (bankWidth p k m)) : ℝ) / b +
            2 * hammingReserve p k) < (m : ℝ) ^ Generator.targetExponent j ∧
          Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
            _root_.AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2 + (w : ℝ))) ∧
          (stageGenerationBudget 80 w : ℝ) ≤
            Real.exp ((1 / 24 : ℝ) * Real.log (2 + (w : ℝ))) := by
  obtain ⟨W₁, hbudget⟩ := Filter.eventually_atTop.mp
    (adaptiveNativeSchedule_ledgerTheta_lt_target_eventually j)
  obtain ⟨W₂, hW₂cut, hgen⟩ := stageGenerationBudget_le_exp_twentyfourth 80
  refine ⟨max W₁ W₂, hW₂cut.trans (le_max_right _ _), fun w hw => ?_⟩
  have hW₁ : W₁ ≤ w := (le_max_left _ _).trans hw
  have hW₂ : W₂ ≤ w := (le_max_right _ _).trans hw
  have hcut : stageWidthCutoff 80 ≤ w := hW₂cut.trans hW₂
  dsimp only
  let m := stageArity 80 w
  let p := stagePrime 80 w
  let k := stageRadixExponent 80 w
  have : Fact p.Prime := ⟨(stagePrime_spec 80 w).1⟩
  have hodd : 2 < p := (stagePrime_spec 80 w).2
  have hm : 2 ≤ m := stageArity_ge_two 80 w
  obtain ⟨K⟩ := StageKernel.exists_kernel p k m hodd hm
  obtain ⟨atlas⟩ := Interchange.hamming_atlas p k (Fact.out : p.Prime).pos
  let W := bankWidth p k m
  obtain ⟨b, hb, hlarge, _code, _hcode, frame⟩ :=
    atlas.compile_frame m (max (max threshold w) W) ∅
  have hth : threshold < b :=
    lt_of_le_of_lt ((le_max_left threshold w).trans (le_max_left _ W)) hlarge
  have hwb : w < b :=
    lt_of_le_of_lt ((le_max_right threshold w).trans (le_max_left _ W)) hlarge
  have hWb : W < b := lt_of_le_of_lt (le_max_right _ W) hlarge
  have htheta := adaptive_native_theta_bound (p := p) (m := m) (b := b) hm
    (by simpa [W, bankWidth, HammingLabels, k, stageRadixExponent, p, m] using hWb.le) K atlas
  have hlt : adaptiveNativeLedgerTheta p m < (m : ℝ) ^ Generator.targetExponent j :=
    hbudget w hW₁
  have hcalls_lt :
      ((↑(K.calls atlas * BatchRows.groups b W) : ℝ) / b + 2 * hammingReserve p k) <
        (m : ℝ) ^ Generator.targetExponent j := by
    have htheta' :
        ((↑(K.calls atlas * BatchRows.groups b W) : ℝ) / b + 2 * hammingReserve p k) ≤
          adaptiveNativeLedgerTheta p m := by
      simpa [W, bankWidth, HammingLabels, k, stageRadixExponent, p, m,
        adaptiveNativeLedgerTheta, adaptiveNativeCallFactor,
        InterchangeROMRepair.Sizes.pencilOrder_eq] using htheta
    exact htheta'.trans_lt hlt
  exact ⟨K, atlas, b, hb, hth, hwb, hWb, frame, hcalls_lt,
    effective_stage_sharp_charge hcut, hgen w hW₂⟩

/-- Effective width-uniform replacement for `exists_adaptive_physical_rectangle`:
for every target exponent index `j`, above an explicit width cutoff, the
deterministic computable schedule `(stageArity 80 w, stagePrime 80 w,
stageRadixExponent 80 w)` yields a physical binary rectangle with
`RectPhysical physical (Generator.targetExponent j) D` and sub-`exp((1/24)*log(2+w))`
stage generation budget. -/
theorem effective_adaptive_physical_rectangle_eventually (j : ℕ) :
    ∃ W₀ : ℕ, stageWidthCutoff 80 ≤ W₀ ∧
      ∀ w : ℕ, W₀ ≤ w →
        let p := stagePrime 80 w
        letI : Fact p.Prime := ⟨(stagePrime_spec 80 w).1⟩
        ∃ b degree D native physical,
          b.Prime ∧ w < b ∧ Net.Shuttle.base ≤ b ∧
          Selected.Native b p degree (Generator.targetExponent j) native ∧
          RectPhysical physical (Generator.targetExponent j) D ∧
          (stageGenerationBudget 80 w : ℝ) ≤
            Real.exp ((1 / 24 : ℝ) * Real.log (2 + (w : ℝ))) := by
  obtain ⟨W₀, hcut, hstage⟩ := effective_adaptive_stage_eventually j Net.Shuttle.base
  refine ⟨W₀, hcut, fun w hw => ?_⟩
  dsimp only
  have : Fact (stagePrime 80 w).Prime := ⟨(stagePrime_spec 80 w).1⟩
  obtain ⟨K, atlas, b, hb, hth, hwb, hbank, frames, hbudget, _hsharp, hgen⟩ := hstage w hw
  have : NeZero b := ⟨hb.ne_zero⟩
  obtain ⟨frame⟩ := frames
  have hm : 2 ≤ stageArity 80 w := stageArity_ge_two 80 w
  obtain ⟨degree, D, native, physical, hnative, hphysical⟩ :=
    stageKernel_rectPhysical K atlas frame hm hbank (by omega)
      (Generator.targetExponent j) (by dsimp [Generator.targetExponent]; positivity) hbudget
  exact ⟨b, degree, D, native, physical, hb, hwb, (by omega), hnative, hphysical, hgen⟩

end AdaptiveTape
end NearSquareRoot
end Computability
end OAI

#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.generateStageData
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.generateStageData_rectReference_some
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.generateStageData_reduceAddress_spec
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.generateStageData_coefficientRadix_spec
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.generateStageData_coefficientTable_spec
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_poly_arity
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageLabelCount_poly_arity
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.poly_stageArity_le_exp_twentyfourth
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageGenerationBudget_poly_arity
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageGenerationBudget_le_exp_twentyfourth
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_stage_sharp_charge
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_stage_log_drop
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_adaptive_rom_eventually
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_stage_repair_compiler
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_adaptive_stage_eventually
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.effective_adaptive_physical_rectangle_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

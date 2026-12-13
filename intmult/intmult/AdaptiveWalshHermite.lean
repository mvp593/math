/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveCountPredictor
import AdaptiveHermiteSolve
import AdaptivePredictorWindow
import AdaptiveWalshParameters
import OAI.LinearAlgebra.FiniteFourier.PrimeWindowRepair
import Mathlib.Data.List.Nodup

/-! The rational Walsh predictor's actual compact row bank satisfies the
full-rate Hermite identity with the proposed check budget. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier Matrix

/-- Use an integer strictly above the square-root scale `√(m*v)`. -/
def walshWindowRadius (k : ℕ) : ℕ :=
  Nat.sqrt (walshQueryCount k * walshShiftMoment k) + 1

def walshWindowStart (k : ℕ) : ℤ :=
  ((walshQueryCount k / 2 : ℕ) : ℤ) - 2 * (walshWindowRadius k : ℤ)

def walshWindowDegree (k : ℕ) : ℕ := 4 * walshWindowRadius k

def walshRepairChecks (k : ℕ) : ℕ := walshShiftCount k / walshQueryCount k ^ 3

theorem walshShiftMoment_pos (k : ℕ) : 0 < walshShiftMoment k := by
  have ht : 0 < walshShiftDegree k := by
    change 0 < Nat.clog 2 (walshQueryCount k)
    rw [walshQueryCount_clog]
    omega
  unfold walshShiftMoment
  omega

theorem walshShiftIndex (k : ℕ) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ walshShiftDegree k) :
    Nonempty ((Fin (walshShiftMoment k) → F) ≃ Fin (walshShiftCount k)) := by
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  simp [walshShiftCount, hF]

variable {F : Type*} [Field F] [Fintype F]

theorem walshExceptionalShifts_card (k : ℕ) (hF : Fintype.card F = 2 ^ walshShiftDegree k)
    (project : F →+ ZMod 2) (hproject : Function.Surjective project)
    (node : Fin (walshQueryCount k) → F) (hnode : Function.Injective node)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    (compactExceptionalShifts (v := walshShiftMoment k) project node sign (walshWindowRadius k)).card ≤
      walshRepairChecks k := by
  have hr : 0 < walshWindowRadius k := Nat.succ_pos _
  have hscale : walshQueryCount k * walshShiftMoment k ≤ walshWindowRadius k ^ 2 :=
    (Nat.lt_succ_sqrt' _).le
  have even : Even (walshShiftMoment k) := by
    unfold walshShiftMoment
    exact ⟨3 * walshShiftDegree k, by omega⟩
  have size := compactExceptionalShifts_card project hproject node hnode sign
    (walshWindowRadius k) hr hscale (walshShiftMoment_pos k) even
  rw [hF, ← walshShiftCount] at size
  have hm : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have hmPow : walshQueryCount k ^ 3 ≤ 2 ^ walshShiftMoment k := calc
    walshQueryCount k ^ 3 ≤ walshQueryCount k ^ 6 := Nat.pow_le_pow_right hm (by decide)
    _ ≤ _ := walshQueryCount_pow_six_le k
  apply (Nat.le_div_iff_mul_le (pow_pos hm 3)).mpr
  exact (Nat.mul_le_mul_left _ hmPow).trans size

/-- The scalar used by the rational repair on an indexed shift. -/
def walshCompactPredictor (k : ℕ) (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (sign : Fin (walshQueryCount k) → ZMod 2) (c : Fin (walshShiftMoment k) → F) : ℤ :=
  let β := predictorShift project node c
  binaryPredictorValue ((walshWindowStart k : ZMod 2) - ∑ j, β j)
    (shiftedCount sign β) (walshWindowStart k) (walshWindowDegree k)

omit [Fintype F] in
theorem walshCompactPredictor_eq_eval {K : Type*} [Field K]
    (hζ : IsPrimitiveRoot (-1 : K) 2)
    (k : ℕ) (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (sign : Fin (walshQueryCount k) → ZMod 2) (c : Fin (walshShiftMoment k) → F) :
    let β := predictorShift project node c
    (walshCompactPredictor k project node sign c : K) =
      MvPolynomial.eval (queryPowerValues hζ sign)
        (countPredictor hζ β (walshWindowStart k) (walshWindowDegree k)) := by
  exact (eval_binaryPredictor_eq_intCast hζ (isUnit_iff_ne_zero.mpr hζ.neZero'.out)
    sign (predictorShift project node c) (walshWindowStart k) (walshWindowDegree k)).symm

theorem walshCompactPredictor_good {K : Type*} [Field K] (hζ : IsPrimitiveRoot (-1 : K) 2)
    (k : ℕ) (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (sign : Fin (walshQueryCount k) → ZMod 2) (c : Fin (walshShiftMoment k) → F)
    (good : c ∉ compactExceptionalShifts project node sign (walshWindowRadius k)) :
    (walshCompactPredictor k project node sign c : K) = countQueryProduct hζ sign := by
  classical
  let β := predictorShift project node c
  let count := shiftedCount sign β
  have h : (2 * (count : ℤ) - walshQueryCount k).natAbs ≤ 4 * walshWindowRadius k := by
    simpa [compactExceptionalShifts, count, β, not_lt] using good
  have h' : |2 * (count : ℤ) - walshQueryCount k| ≤ 4 * (walshWindowRadius k : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  obtain ⟨lo, hi⟩ := abs_le.mp h'
  rw [walshCompactPredictor_eq_eval hζ]
  apply eval_countPredictor hζ
  · change walshWindowStart k ≤ (count : ℤ)
    unfold walshWindowStart
    omega
  · change (count : ℤ) ≤ walshWindowStart k + walshWindowDegree k
    unfold walshWindowStart walshWindowDegree
    omega

abbrev WalshShiftOrder (k : ℕ) (F : Type*) :=
  Fin (walshShiftCount k) ≃ (Fin (walshShiftMoment k) → F)

/-- Enumerate the exceptional row numbers at the current sign pattern. -/
def walshExceptionalRows (k : ℕ) (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (row : WalshShiftOrder k F) (sign : Fin (walshQueryCount k) → ZMod 2) : List (Fin (walshShiftCount k)) :=
  (List.finRange (walshShiftCount k)).filter fun i =>
    let β := predictorShift project node (row i)
    decide (4 * walshWindowRadius k < (2 * (shiftedCount sign β : ℤ) - walshQueryCount k).natAbs)

omit [Fintype F] in
private theorem walshExceptionalRows_nodup (k : ℕ) (project : F →+ ZMod 2)
    (node : Fin (walshQueryCount k) → F) (row : WalshShiftOrder k F)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshExceptionalRows k project node row sign).Nodup :=
  (List.nodup_finRange _).filter _

theorem walshExceptionalRows_toFinset (k : ℕ) (project : F →+ ZMod 2)
    (node : Fin (walshQueryCount k) → F) (row : WalshShiftOrder k F)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshExceptionalRows k project node row sign).toFinset =
      (compactExceptionalShifts project node sign (walshWindowRadius k)).map row.symm.toEmbedding := by
  ext i
  simp [walshExceptionalRows, compactExceptionalShifts]

theorem walshExceptionalRows_length (k : ℕ) (hF : Fintype.card F = 2 ^ walshShiftDegree k)
    (project : F →+ ZMod 2) (hproject : Function.Surjective project)
    (node : Fin (walshQueryCount k) → F) (hnode : Function.Injective node)
    (row : WalshShiftOrder k F) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshExceptionalRows k project node row sign).length ≤ walshRepairChecks k := by
  rw [← List.toFinset_card_of_nodup (walshExceptionalRows_nodup k project node row sign),
    walshExceptionalRows_toFinset, Finset.card_map]
  exact walshExceptionalShifts_card k hF project hproject node hnode sign

private def walshExceptionalEmbedding (k : ℕ) (project : F →+ ZMod 2)
    (node : Fin (walshQueryCount k) → F) (row : WalshShiftOrder k F)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    Fin (walshExceptionalRows k project node row sign).length ↪ Fin (walshShiftCount k) :=
  ⟨(walshExceptionalRows k project node row sign).get,
    (walshExceptionalRows_nodup k project node row sign).injective_get⟩

private def querySign {m : ℕ} (sign : Fin m → ZMod 2) : ℤ :=
  (-1 : ℤ) ^ ∑ j, (sign j).val

private theorem querySign_eq_prod {K : Type*} [Field K] (hζ : IsPrimitiveRoot (-1 : K) 2)
    {m : ℕ} (sign : Fin m → ZMod 2) :
    (querySign sign : K) = countQueryProduct hζ sign := by
  simp only [querySign, Int.cast_pow, Int.cast_neg, Int.cast_one, countQueryProduct, digitPhase_apply,
    Finset.prod_pow_eq_pow_sum]

/-- Repair on demand with the exact list of exceptional row numbers and the
two restricted Vandermonde solves at this one sign pattern. -/
def walshHermiteAt {K : Type*} [Field K] (k : ℕ)
    (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (row : WalshShiftOrder k F) (ρ : Fin (walshShiftCount k) → K)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hfit : (walshExceptionalRows k project node row sign).length ≤ walshRepairChecks k)
    (checks : (Fin (walshRepairChecks k) → K) × (Fin (walshRepairChecks k) → K)) :
    (Fin (walshRepairChecks k) → K) × (Fin (walshRepairChecks k) → K) :=
  binaryHermiteCorrection ρ (fun i => (walshCompactPredictor k project node sign (row i) : K))
    (querySign sign : K) (walshExceptionalEmbedding k project node row sign) hfit checks

set_option maxHeartbeats 700000 in
/-- The on-demand correction computes the exact product multiplier with
`R / m³` checks on the compact bank, allowing repeated projected shifts. -/
theorem walshCompactHermite {K : Type*} [Field K] (hζ : IsPrimitiveRoot (-1 : K) 2)
    (k : ℕ) (hF : Fintype.card F = 2 ^ walshShiftDegree k)
    (project : F →+ ZMod 2) (hproject : Function.Surjective project)
    (node : Fin (walshQueryCount k) → F) (hnode : Function.Injective node)
    (row : WalshShiftOrder k F) (ρ : Fin (walshShiftCount k) → K) (hρ : Function.Injective ρ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (x : Fin (walshShiftCount k) → K)
    (i : Fin (walshShiftCount k)) :
    let s := walshRepairChecks k
    let p (j : Fin (walshShiftCount k)) : K := walshCompactPredictor k project node sign (row j)
    let H := repairCheck ρ s
    let hfit := walshExceptionalRows_length k hF project hproject node hnode row sign
    let t := walshHermiteAt k project node row ρ sign hfit (H *ᵥ (p * x), H *ᵥ x)
    (p i - (2 : K)⁻¹ * (p i ^ 3 - p i)) * x i - p i * (Hᵀ *ᵥ t.1) i + (Hᵀ *ᵥ t.2) i =
      countQueryProduct hζ sign * x i := by
  intro s p H hfit t
  let e := walshExceptionalEmbedding k project node row sign
  have hrows (j : Fin (walshShiftCount k)) (hi : j ∉ Set.range e) :
      p j = (querySign sign : K) := by
    rw [querySign_eq_prod hζ]
    apply walshCompactPredictor_good hζ
    intro hj
    apply hi
    change ∃ l, (walshExceptionalRows k project node row sign).get l = j
    apply List.mem_iff_get.mp
    rw [← List.mem_toFinset, walshExceptionalRows_toFinset, Finset.mem_map_equiv]
    exact hj
  have hz : (querySign sign : K) ^ 2 = 1 := by rw [querySign_eq_prod hζ, countQueryProduct_pow hζ]
  have answer := binaryHermiteCorrection_correct ρ p hρ (querySign sign : K) hz hζ.neZero'.out
    e hfit hrows x i
  simpa only [H, t, e, walshHermiteAt, querySign_eq_prod hζ] using answer

end AdaptiveTape

#print axioms AdaptiveTape.walshExceptionalShifts_card
#print axioms AdaptiveTape.walshCompactPredictor_good
#print axioms AdaptiveTape.walshExceptionalRows_length
#print axioms AdaptiveTape.walshCompactHermite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

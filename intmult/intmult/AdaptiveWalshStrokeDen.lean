/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteIntegerBasis
import AdaptiveWalshSolveError

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open Matrix
noncomputable section
set_option maxHeartbeats 480000
variable {w j s : ℕ}

def rowDen (w s : ℕ) := w.factorial ^ s

theorem rowDen_pos (w s : ℕ) : 0 < rowDen w s := Nat.pow_pos (Nat.factorial_pos _)

theorem basis_dvd (e : Fin j ↪ Fin w) (fit : j ≤ s) (i : Fin j) :
    hermiteBasisDenominator (fun r => ((e r).val : ℤ)) i ∣ (rowDen w s : ℤ) := by
  let T := Finset.univ.erase i
  have card : T.card ≤ s := (Finset.card_le_univ T).trans (by simpa using fit)
  unfold hermiteBasisDenominator rowDen
  push_cast
  apply dvd_trans _ (pow_dvd_pow (w.factorial : ℤ) card)
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro r hr
  have ne : (e i).val ≠ (e r).val := fun h => (Finset.mem_erase.mp hr).1 (e.injective (Fin.ext h)).symm
  let d := ((e i).val : ℤ) - (e r).val
  have hd : d.natAbs ∣ w.factorial := Nat.dvd_factorial (by unfold d; omega) (by unfold d; omega)
  change d ∣ _
  exact dvd_trans (Int.dvd_natAbs.mpr (dvd_refl d)) (Int.natCast_dvd_natCast.mpr hd)

theorem decode_integer (e : Fin j ↪ Fin w) (fit : j ≤ s) (i : Fin j) (t : Fin s) :
    ∃ z : ℤ, (rowDen w s : ℚ) * lagrangeCheckDecode (fun r => ((e r).val : ℚ)) fit i t = z := by
  let n := fun r => ((e r).val : ℤ)
  have hn : Function.Injective n := by
    intro a b h
    apply e.injective; apply Fin.ext
    unfold n at h; omega
  have he : (fun r => ((e r).val : ℚ)) = fun r => (n r : ℚ) := by funext; simp [n]
  rw [he]
  by_cases ht : t.val < j
  · let u : Fin j := ⟨t.val,ht⟩
    have hd : (hermiteBasisDenominator n i : ℚ) ≠ 0 := by
      exact_mod_cast hermiteBasisDenominator_ne_zero n hn i
    obtain ⟨a,ha⟩ := basis_dvd e fit i
    have hq : (rowDen w s : ℚ) = (hermiteBasisDenominator n i : ℚ) * a := by exact_mod_cast ha
    refine ⟨a * (hermiteBasisNumerator n i).coeff u.val,?_⟩
    rw [show t = u.castLE fit from Fin.ext rfl,hermiteDecodeCoefficient,hq,Int.cast_mul]
    field_simp
  · exact ⟨0,by rw [hermiteDecodeCoefficient_zero _ _ _ _ (not_lt.mp ht),mul_zero,Int.cast_zero]⟩

def matrixDen (w s f : ℕ) := rowDen w s * (2*f) * rowDen w s

theorem matrix_integer (e : Fin j ↪ Fin w) (fit : j ≤ s) (p : Fin w → ℚ) (z : ℤ) (f : ℕ)
    (hp : ∀ r, ∃ a : ℤ, (f : ℚ) * p r = a) (i t : Fin s) :
    let L := lagrangeCheckDecode (fun r => ((e r).val : ℚ)) fit
    let D := diagonal (fun r => -(p (e r) + 2*(z : ℚ)) / 2)
    ∃ a : ℤ, (matrixDen w s f : ℚ) * (Lᵀ * D * L) i t = a := by
  intro L D
  choose b hb using decode_integer e fit
  choose a ha using hp
  refine ⟨∑ r, b r i * (-(a (e r) + 2*z*f)) * b r t,?_⟩
  rw [Matrix.mul_apply,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold D L matrixDen
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  push_cast
  rw [← hb,← hb,← ha]
  ring

#print axioms matrix_integer
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

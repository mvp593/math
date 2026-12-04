import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

noncomputable def pSheetMulScale : ℂ :=
  ((ENNReal.ofReal Real.pi)⁻¹).toReal

theorem pCpow_mul_nonneg_aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s : ℂ) (hs : 0 < s.re) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  by_cases hx0 : x = 0
  · subst x
    have hsne : s ≠ 0 := by
      intro h
      subst s
      simp at hs
    simp [hsne]
  by_cases hy0 : y = 0
  · subst y
    have hsne : s ≠ 0 := by
      intro h
      subst s
      simp at hs
    simp [hsne]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hprod : 0 < x * y := mul_pos hxpos hypos
  have hlogProd : Complex.log ((x * y : ℝ) : ℂ) =
      ((Real.log x + Real.log y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hprod.le, Real.log_mul hxpos.ne' hypos.ne']
  have hlogX : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log hxpos.le).symm
  have hlogY : Complex.log (y : ℂ) = (Real.log y : ℂ) :=
    (Complex.ofReal_log hypos.le).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne'), hlogProd,
    hlogX, hlogY, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem pCpow_finset_prod_aux {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (z : ℂ) (hz : 0 < z.re) :
    ((∏ i ∈ s, q i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (q i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hqS : ∀ j ∈ s, 0 ≤ q j := fun j hj => hq j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      rw [pCpow_mul_nonneg_aux (q i) (∏ j ∈ s, q j)
        (hq i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun j hj => hqS j hj) z hz]
      rw [ih hqS]


end ArtinPrimitiveRoots.Proofs.a2_weights_p

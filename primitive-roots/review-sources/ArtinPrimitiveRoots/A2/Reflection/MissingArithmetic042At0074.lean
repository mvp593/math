import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
theorem reflectionAux_rf_chiIdealPow_primeProduct (s : Finset (FinPlace F)) (x : F) (e : ℤ)
    (hunit : ∀ v ∈ s, residue v x ≠ 0) :
    chiIdealPow D (∏ v ∈ s, v.asIdeal) x e = ∏ v ∈ s, chi D v x ^ e := by
  classical
  have hprod0 : ∀ s : Finset (FinPlace F), (∏ v ∈ s, v.asIdeal) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hvs ih =>
        rw [Finset.prod_insert hvs]
        intro h
        rcases (Ideal.mul_eq_bot.mp h) with hv | hs
        · exact v.ne_bot hv
        · exact ih hs
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      simp [chiIdealPow, ← Ideal.one_eq_top]
  | @insert v s hvs ih =>
      have hv0 : v.asIdeal ≠ (0 : Ideal (𝓞 F)) := by
        simpa only [Ideal.zero_eq_bot] using v.ne_bot
      have hs0 : (∏ w ∈ s, w.asIdeal) ≠ (0 : Ideal (𝓞 F)) := by
        simpa only [Ideal.zero_eq_bot] using hprod0 s
      have hprime : chiIdealPow D v.asIdeal x e = chi D v x ^ e := by
        have hvprime : Prime v.asIdeal := (Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime
        have hnorm : normalize v.asIdeal = v.asIdeal :=
          associated_iff_eq.mp (normalize_associated v.asIdeal)
        rw [chiIdealPow, UniqueFactorizationMonoid.normalizedFactors_irreducible
          hvprime.irreducible]
        rw [hnorm]
        simp only [Multiset.map_singleton, Multiset.prod_singleton]
        have hcond : v.asIdeal.IsPrime ∧ v.asIdeal ≠ ⊥ := ⟨v.isPrime, v.ne_bot⟩
        rw [dif_pos hcond]
        have hplace : (⟨v.asIdeal, hcond.1, hcond.2⟩ : FinPlace F) = v := by
          apply HeightOneSpectrum.ext
          rfl
        rw [hplace]
        simp [chiPow, hunit v (Finset.mem_insert_self v s)]
      calc
        chiIdealPow D (∏ w ∈ insert v s, w.asIdeal) x e =
            chiIdealPow D v.asIdeal x e *
              chiIdealPow D (∏ w ∈ s, w.asIdeal) x e := by
          rw [Finset.prod_insert hvs, chiIdealPow,
            UniqueFactorizationMonoid.normalizedFactors_mul hv0 hs0,
            Multiset.map_add, Multiset.prod_add]
          rfl
        _ = ∏ w ∈ insert v s, chi D w x ^ e := by
          rw [hprime, ih (fun w hw => hunit w (Finset.mem_insert_of_mem hw))]
          simp [Finset.prod_insert hvs]

end Reflection

end ArtinPrimitiveRoots.A2

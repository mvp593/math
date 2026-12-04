import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0044
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0124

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
theorem reflectionAux_rf_prime_product_ext (s : Finset (FinPlace F))
    (hgood : ∀ v ∈ s, v ∉ S.Sf) :
    ∃ I : S.ExtIdeal, I.1 = ∏ v ∈ s, v.asIdeal ∧
      S.IsGen ((∏ v ∈ s, primeGen R v : Fˣ) : F) I.1 ∧
      Bd.Allowed (∏ v ∈ s, primeGen R v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨R.exterior.one, ?_, ?_, ?_⟩
      · simp [R.exterior.one_val]
      · simpa [Finset.prod_empty, R.exterior.one_val] using reflectionAux_rf_isGen_one (S := S)
      · simpa only [Finset.prod_empty] using reflectionAux_rf_allowed_one (S := S)
  | @insert v s hvs ih =>
      have hvS : v ∉ S.Sf := hgood v (Finset.mem_insert_self v s)
      have hsGood : ∀ w ∈ s, w ∉ S.Sf := fun w hw =>
        hgood w (Finset.mem_insert_of_mem hw)
      obtain ⟨I, hIval, hIgen, hIallow⟩ := ih hsGood
      let J := R.exterior.prime v hvS
      have hπ : primeGen R v = bc.gen J := by simp [primeGen, J, hvS]
      have hJgen : S.IsGen (bc.gen J : F) J.1 := (bc.gen_spec J).1
      have hJallow : Bd.Allowed (bc.gen J) := (bc.gen_spec J).2
      let Inew := R.exterior.mul I J
      have hInewVal : Inew.1 = ∏ w ∈ insert v s, w.asIdeal := by
        rw [show Inew = R.exterior.mul I J by rfl, R.exterior.mul_val,
          hIval, show J.1 = v.asIdeal by simp [J, R.exterior.prime_val],
          Finset.prod_insert hvs]
        exact mul_comm _ _
      have hgenMul : S.IsGen (((∏ w ∈ s, primeGen R w) * bc.gen J : Fˣ) : F) Inew.1 := by
        simpa [Inew, hπ, mul_comm, mul_left_comm, mul_assoc] using
          (reflectionAux_rf_isGen_extMul (R := R) I J (∏ w ∈ s, primeGen R w) (bc.gen J)
            hIgen hJgen)
      have hgenEq : (∏ w ∈ insert v s, primeGen R w) =
          (∏ w ∈ s, primeGen R w) * bc.gen J := by
        rw [Finset.prod_insert hvs, hπ]
        ac_rfl
      have hallowMul : Bd.Allowed ((∏ w ∈ s, primeGen R w) * bc.gen J) := by
        change (cls (S.diagU ((∏ w ∈ s, primeGen R w) * bc.gen J)) : S.V) ∈ Bd.B
        rw [map_mul]
        exact Bd.B.mul_mem hIallow hJallow
      refine ⟨Inew, hInewVal, ?_, ?_⟩
      · simpa only [hgenEq] using hgenMul
      · simpa only [hgenEq] using hallowMul

theorem reflectionAux_rf_prime_product_not_le (v : FinPlace F) (s : Finset (FinPlace F))
    (hne : ∀ w ∈ s, w ≠ v) : ¬ (∏ w ∈ s, w.asIdeal) ≤ v.asIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro h
      exact v.isPrime.ne_top (top_le_iff.mp (by simpa using h))
  | @insert w s hws ih =>
      have hneq : ∀ z ∈ s, z ≠ v := fun z hz => hne z (Finset.mem_insert_of_mem hz)
      intro hle
      have hsplit : w.asIdeal ≤ v.asIdeal ∨ (∏ z ∈ s, z.asIdeal) ≤ v.asIdeal :=
        v.isPrime.mul_le.mp (by simpa [Finset.prod_insert hws] using hle)
      rcases hsplit with hw | hs
      · have heq : w.asIdeal = v.asIdeal := w.isMaximal.eq_of_le v.isPrime.ne_top hw
        exact hne w (Finset.mem_insert_self w s) (HeightOneSpectrum.ext heq)
      · exact ih hneq hs

theorem reflectionAux_rf_prime_product_coprime (v : FinPlace F) (s : Finset (FinPlace F))
    (hne : ∀ w ∈ s, w ≠ v) : IsCoprime (∏ w ∈ s, w.asIdeal) v.asIdeal := by
  apply Ideal.coprime_of_no_prime_ge
  intro P hprod hplace hP
  have hEq : P = v.asIdeal := (v.isMaximal.eq_of_le hP.ne_top hplace).symm
  subst P
  exact reflectionAux_rf_prime_product_not_le v s hne hprod

end Reflection

end ArtinPrimitiveRoots.A2

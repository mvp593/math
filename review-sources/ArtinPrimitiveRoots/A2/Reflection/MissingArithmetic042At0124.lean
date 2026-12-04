import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic038At0088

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
theorem reflectionAux_rf_isGen_one : S.IsGen (1 : F) (⊤ : Ideal (𝓞 F)) := by
  refine ⟨?_, one_ne_zero, ?_⟩
  · constructor
    · exact top_ne_bot
    · intro v hv hle
      exact v.isPrime.ne_top (top_le_iff.mp hle)
  · intro v hv
    simp [FractionalIdeal.spanSingleton_one]

theorem reflectionAux_rf_allowed_one : Bd.Allowed (1 : Fˣ) := by
  change (cls (S.diagU (1 : Fˣ)) : S.V) ∈ Bd.B
  simpa [cls] using (Bd.B.one_mem : (1 : S.V) ∈ Bd.B)

theorem reflectionAux_rf_isGen_US (e : S.US) : S.IsGen ((e : Fˣ) : F) (⊤ : Ideal (𝓞 F)) := by
  have htop : S.IsExterior (⊤ : Ideal (𝓞 F)) := by
    refine ⟨top_ne_bot, ?_⟩
    intro v hv hle
    exact v.isPrime.ne_top (top_le_iff.mp hle)
  refine ⟨htop, Units.ne_zero (e : Fˣ), ?_⟩
  intro v hv
  have hval : HeightOneSpectrum.valuation F v ((e : Fˣ) : F) = 1 :=
    Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) e hv
  rw [reflectionAux_rfpair_sol_count_spanSingleton_eq_neg_log_valuation v ((e : Fˣ) : F)
    (Units.ne_zero (e : Fˣ)), hval]
  simpa using (FractionalIdeal.count_one F v).symm

theorem reflectionAux_rf_allowed_six (e : Fˣ) : Bd.Allowed (e ^ (6 : ℕ)) := by
  change (cls (S.diagU (e ^ (6 : ℕ))) : S.V) ∈ Bd.B
  have hmem : (S.diagU e) ^ 6 ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range := by
    exact ⟨S.diagU e, rfl⟩
  have hclass : cls (S.diagU (e ^ (6 : ℕ))) = 1 := by
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff ((S.diagU e) ^ 6)).2 hmem
  rw [hclass]
  exact Bd.B.one_mem

theorem reflectionAux_rf_gamma_top_US (e : S.US) :
    gamma D S A 2 (⊤ : Ideal (𝓞 F)) (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) = 1 := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  let Q := 𝓞 F ⧸ (⊤ : Ideal (𝓞 F))
  have htop0 : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  letI : Finite Q := Ring.HasFiniteQuotients.finiteQuotient htop0
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Unique Q :=
    { default := 0
      uniq := fun x => by
        calc
          x = Ideal.Quotient.mk (⊤ : Ideal (𝓞 F)) x.out := (Ideal.Quotient.mk_out x).symm
          _ = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 Submodule.mem_top }
  have hterm (x : Q) :
      chiIdealPow D (⊤ : Ideal (𝓞 F)) (algebraMap (𝓞 F) F x.out) 2 *
        S.e A (S.diag (algebraMap (𝓞 F) F x.out /
          (((e ^ (6 : ℕ) : S.US) : Fˣ) : F))) = 1 := by
    have hchi : chiIdealPow D (⊤ : Ideal (𝓞 F))
        (algebraMap (𝓞 F) F x.out) 2 = 1 := by
      simp [chiIdealPow, ← Ideal.one_eq_top]
    have hvalA (v : FinPlace F) (hv : v ∉ S.Sf) :
        HeightOneSpectrum.valuation F v
          ((((e ^ (6 : ℕ) : S.US) : Fˣ) : F)) = 1 := by
      exact Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
        (e ^ (6 : ℕ)) hv
    have hlocal (v : FinPlace F) (hv : v ∉ S.Sf) :
        HeightOneSpectrum.valuation F v
          (algebraMap (𝓞 F) F x.out /
            (((e ^ (6 : ℕ) : S.US) : Fˣ) : F)) ≤ 1 := by
      have hxval : HeightOneSpectrum.valuation F v
          (algebraMap (𝓞 F) F x.out) ≤ 1 := v.valuation_le_one x.out
      calc
        HeightOneSpectrum.valuation F v
            (algebraMap (𝓞 F) F x.out /
              (((e ^ (6 : ℕ) : S.US) : Fˣ) : F)) =
            HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F x.out) /
              HeightOneSpectrum.valuation F v
                (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) := by rw [map_div₀]
        _ = HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F x.out) := by
              rw [hvalA v hv, div_one]
        _ ≤ 1 := hxval
    have he := SData.e_diag_eq S A
      (algebraMap (𝓞 F) F x.out /
        (((e ^ (6 : ℕ) : S.US) : Fˣ) : F)) 0
      (by
        intro v hv
        simpa using hlocal v hv)
      (by
        intro v hv
        simp)
    rw [hchi, he]
    simp
  rw [gamma]
  have hnorm : ((Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) = 1 := by
    simp
  rw [hnorm]
  rw [finsum_eq_sum_of_fintype]
  simp only [Fintype.sum_unique]
  simpa [Units.val_pow_eq_pow_val] using hterm (default : Q)


end Reflection

end ArtinPrimitiveRoots.A2

import ArtinPrimitiveRoots.A2.Poisson.MissingPart019

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
/-- po:C-local-values, 05:552–595. At J=t-1 use J+1-t, not saturated J-t+1. -/
lemma poissonAux_euler_generators_unit_ratio (I : Ideal (𝓞 F))
    (x y : F) (hx : S.IsGen x I) (hy : S.IsGen y I) :
    ∃ u : S.US, x = (u : Fˣ) * y := by
  have hxy0 : x / y ≠ 0 := div_ne_zero hx.2.1 hy.2.1
  let r : Fˣ := Units.mk0 (x / y) hxy0
  have hrVal : ∀ w : FinPlace F, w ∉ S.Sf →
      HeightOneSpectrum.valuation F w (r : Fˣ) = 1 := by
    intro w hw
    have hcountW : FractionalIdeal.count F w
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) = 0 := by
      rw [poissonAux_euler_count_spanSingleton_div w x y hx.2.1 hy.2.1,
        hx.2.2 w hw, hy.2.2 w hw]
      ring
    have hlogW : WithZero.log (HeightOneSpectrum.valuation F w (x / y)) = 0 := by
      have h := poissonAux_euler_count_spanSingleton_eq_neg_log_valuation w (x / y) hxy0
      rw [hcountW] at h
      omega
    have hne : HeightOneSpectrum.valuation F w (x / y) ≠ 0 :=
      (w.valuation F).ne_zero_iff.mpr hxy0
    calc
      HeightOneSpectrum.valuation F w (r : Fˣ) =
          WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F w (x / y))) := by
        change HeightOneSpectrum.valuation F w (x / y) = _
        exact (WithZero.exp_log hne).symm
      _ = 1 := by rw [hlogW]; simp
  have hrUnit : r ∈ S.US := by
    change r ∈ (S.Sf : Set (FinPlace F)).unit F
    exact hrVal
  refine ⟨⟨r, hrUnit⟩, ?_⟩
  change x = (r : Fˣ) * y
  dsimp [r]
  field_simp [hy.2.1]

lemma poissonAux_euler_residue_add_integral (v : FinPlace F) (x y : F)
    (hx : HeightOneSpectrum.valuation F v x ≤ 1)
    (hy : HeightOneSpectrum.valuation F v y ≤ 1) :
    residue v (x + y) = residue v x + residue v y := by
  letI := poissonAux_eulerResidueMaximal v
  letI := poissonAux_eulerResidueField v
  obtain ⟨a, b, hxb⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  obtain ⟨c, d, hyd⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
  have hbd : b.1 * d.1 ∉ v.asIdeal := by
    intro hmem
    rcases v.isPrime.mem_or_mem hmem with hb | hd
    · exact b.2 hb
    · exact d.2 hd
  have hsumrep : (x + y) * algebraMap (𝓞 F) F (b.1 * d.1) =
      algebraMap (𝓞 F) F (a * d.1 + c * b.1) := by
    calc
      (x + y) * algebraMap (𝓞 F) F (b.1 * d.1) =
          x * algebraMap (𝓞 F) F b.1 * algebraMap (𝓞 F) F d.1 +
            y * algebraMap (𝓞 F) F d.1 * algebraMap (𝓞 F) F b.1 := by
        rw [map_mul]
        ring
      _ = algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F d.1 +
            algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F b.1 := by
        rw [hxb, hyd]
      _ = algebraMap (𝓞 F) F (a * d.1 + c * b.1) := by
        rw [map_add, map_mul, map_mul]
  have hbnot : b.1 ∉ v.asIdeal := Ideal.mem_primeCompl_iff.mp b.property
  have hdnot : d.1 ∉ v.asIdeal := Ideal.mem_primeCompl_iff.mp d.property
  have hbq : Ideal.Quotient.mk v.asIdeal b.1 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hbnot
  have hdq : Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hdnot
  calc
    residue v (x + y) = Ideal.Quotient.mk v.asIdeal (a * d.1 + c * b.1) /
        Ideal.Quotient.mk v.asIdeal (b.1 * d.1) :=
      poissonAux_euler_residue_rep v (x + y) (a * d.1 + c * b.1) (b.1 * d.1) hbd hsumrep
    _ = residue v x + residue v y := by
      rw [poissonAux_euler_residue_rep v x a b.1 hbnot hxb,
        poissonAux_euler_residue_rep v y c d.1 hdnot hyd]
      simp only [map_add, map_mul]
      field_simp [hbq, hdq]

lemma poissonAux_euler_span_singleton_eq_of_generators (v : FinPlace F) (hv : v ∉ S.Sf)
    (I : Ideal (𝓞 F)) (x y : S.R)
    (hx : S.IsGen (x : F) I) (hy : S.IsGen (y : F) I) :
    Ideal.span ({x} : Set S.R) = Ideal.span {y} := by
  classical
  rcases poissonAux_euler_generators_unit_ratio I (x : F) (y : F) hx hy with ⟨u, hu⟩
  let uR : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F u
  have huF : (uR : F) = (u : Fˣ) := rfl
  have hrel : x = uR * y := by
    apply Subtype.ext
    change (x : F) = (uR : F) * (y : F)
    rw [huF]
    exact hu
  calc
    Ideal.span ({x} : Set S.R) = Ideal.span {uR * y} := by rw [hrel]
    _ = Ideal.span {y} := Ideal.span_singleton_mul_left_unit uR.isUnit y

lemma poissonAux_euler_prime_power_associated (v : FinPlace F) (hv : v ∉ S.Sf) (k : ℕ) :
    ∃ (u : S.US) (c : S.Rˣ),
      (primeGen R v : F) ^ k = (c : F) *
        (R.exterior.genR (R.exterior.pow (R.exterior.prime v hv) k) : F) := by
  classical
  let pi := R.exterior.prime v hv
  let I := R.exterior.pow pi k
  let p := primeGen R v
  have hp : S.IsGen (p : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [p, pi, primeGen, hv, R.exterior.prime_val] using h
  have hIideal : I.1 = v.asIdeal ^ k := by
    change (R.exterior.pow pi k).1 = _
    rw [R.exterior.pow_val, R.exterior.prime_val]
  have hIcoerce : (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ k := by
    calc
      (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
          ((v.asIdeal ^ k : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
        congrArg (fun J : Ideal (𝓞 F) =>
          (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) hIideal
      _ = (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ k :=
        FractionalIdeal.coeIdeal_pow (nonZeroDivisors (𝓞 F)) F v.asIdeal k
  have hpPow : S.IsGen ((p : F) ^ k) I.1 := by
    refine ⟨I.2, pow_ne_zero k hp.2.1, ?_⟩
    intro w hw
    have hsp : FractionalIdeal.count F w
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((p : F) ^ k)) =
        (k : ℤ) * FractionalIdeal.count F w
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) := by
      rw [← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
    calc
      FractionalIdeal.count F w
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((p : F) ^ k)) =
          (k : ℤ) * FractionalIdeal.count F w
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) := hsp
      _ = (k : ℤ) * FractionalIdeal.count F w
            (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
          rw [hp.2.2 w hw]
      _ = FractionalIdeal.count F w
            ((v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ k) := by
          rw [FractionalIdeal.count_pow]
      _ = FractionalIdeal.count F w
            (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by rw [← hIcoerce]
  have hgen : S.IsGen (R.exterior.genR I : F) I.1 := by
    rw [R.exterior.genR_val I]
    exact (bc.gen_spec I).1
  rcases poissonAux_euler_generators_unit_ratio I.1 ((p : F) ^ k)
      (R.exterior.genR I : F) hpPow hgen with ⟨u, hu⟩
  let c : S.Rˣ := Set.unitEquivUnitsInteger (S.Sf : Set (FinPlace F)) F u
  have hcF : (c : F) = (u : Fˣ) := rfl
  refine ⟨u, c, ?_⟩
  change (p : F) ^ k = (c : F) * (R.exterior.genR I : F)
  rw [hcF]
  exact hu

lemma poissonAux_euler_prime_power_quotient_generator (v : FinPlace F) (hv : v ∉ S.Sf)
    (k : ℕ) :
    ∃ (u : S.US) (c : S.Rˣ) (pR : S.R),
      (primeGen R v : F) ^ k = (pR : F) ∧
      pR = (c : S.R) * R.exterior.genR (R.exterior.pow (R.exterior.prime v hv) k) := by
  obtain ⟨u, c, hc⟩ := poissonAux_euler_prime_power_associated R v hv k
  refine ⟨u, c, (c : S.R) *
    R.exterior.genR (R.exterior.pow (R.exterior.prime v hv) k), ?_, rfl⟩
  exact hc

lemma poissonAux_euler_power_divisibility_iff (p : Fˣ) (k : ℕ) (pR : S.R)
    (hpR : (p : F) ^ k = (pR : F)) (A0 : S.R) :
    (∃ x : S.R, (A0 : F) = (p : F) ^ k * (x : F)) ↔
      A0 ∈ Ideal.span ({pR} : Set S.R) := by
  constructor
  · rintro ⟨x, hx⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change (A0 : F) = (pR : F) * (x : F)
    rw [← hpR]
    exact hx
  · intro hA
    rcases Ideal.mem_span_singleton.mp hA with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hxF : (A0 : F) = (pR : F) * (x : F) := congrArg (fun z : S.R => (z : F)) hx
    simpa [← hpR] using hxF


end PoissonSupplementary

end ArtinPrimitiveRoots.A2

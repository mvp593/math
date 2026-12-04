import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.EndpointRaySeries
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart051
import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.SelfDualMeasure
import ArtinPrimitiveRoots.A1.AddCharExists
import ArtinPrimitiveRoots.Hecke.Dictionary
import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability
import ArtinPrimitiveRoots.A2.Proofs.QS_ANALYTIC.RNDict
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup

set_option autoImplicit false
set_option maxHeartbeats 800000

open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory
open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A2 ArtinPrimitiveRoots.Hecke
open ArtinPrimitiveRoots.A1.Theta
open scoped Classical nonZeroDivisors
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_zf_top

theorem rayPrime_isCoprimeTo
    {F : Type} [Field F] [NumberField F]
    (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) : Hecke.IsCoprimeTo m v.asIdeal := by
  refine ⟨v.ne_bot, ?_⟩
  change ∀ w, w ∈ m.finitePart.support →
    FractionalIdeal.count F w
      ((Hecke.idealUnit v.asIdeal v.ne_bot : NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
  intro w hw
  have hwv : w ≠ v := by
    intro h
    subst w
    exact hv hw
  simpa [Hecke.idealUnit] using
    (FractionalIdeal.count_maximal_coprime F w (Ne.symm hwv))

theorem rayCharValue_one_at_prime
    {F : Type} [Field F] [NumberField F]
    (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) :
    Hecke.charValue (1 : RayClassGroup m →* ℂˣ) v.asIdeal = 1 := by
  have hcop := rayPrime_isCoprimeTo m v hv
  simp [Hecke.charValue, hcop]

theorem haLS_eq_liftedRay
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) {s : ℂ} (hs : 1 < s.re) :
    d.HA.LS d.S d.χ s = Hecke.LSeriesRay (liftedRayChar d) s := by
  classical
  let mS := enlargedModulus d
  let ηS := liftedRayChar d
  have hsup : mS.finitePart.support = d.S.Sf := enlargedModulus_support d
  by_cases hχ : d.χ = 1
  · have hχprimeOne (v : FinPlace (CyclotomicField n ℚ)) : d.χ.primeValue v = 1 := by
      rw [hχ]
      have hUnram : (1 : HeckeChar (CyclotomicField n ℚ)).UnramifiedAt v := by
        intro u hu hu'
        simp [HeckeChar.UnramifiedAt, HeckeChar.loc]
      unfold HeckeChar.primeValue
      simp [hUnram, HeckeChar.loc]
    have hηvals : ∀ v, v ∉ m.finitePart.support →
        Hecke.charValue η v.asIdeal =
          Hecke.charValue (1 : RayClassGroup m →* ℂˣ) v.asIdeal := by
      intro v hv
      have hp := (d.χ_prime v hv).2
      rw [hχprimeOne] at hp
      calc
        Hecke.charValue η v.asIdeal = 1 := hp.symm
        _ = Hecke.charValue (1 : RayClassGroup m →* ℂˣ) v.asIdeal := by
          exact (rayCharValue_one_at_prime m v hv).symm
    have hηone : η = (1 : RayClassGroup m →* ℂˣ) :=
      ArtinPrimitiveRoots.Dictionary.rayClassChar_eq_of_charValue
        η 1 m.finitePart.support hηvals
    have hηSone : ηS = (1 : RayClassGroup mS →* ℂˣ) := by
      ext x
      simp [ηS, liftedRayChar, hηone]
    let m0 : RayClassModulus (CyclotomicField n ℚ) := ⟨0, ∅⟩
    let η0 : RayClassGroup m0 →* ℂˣ := 1
    have hIval : ∀ I : Ideal (𝓞 (CyclotomicField n ℚ)), I ≠ ⊥ →
        (1 : HeckeChar (CyclotomicField n ℚ)).idealValue I =
          Hecke.charValue η0 I := by
      intro I hI
      have hcop : Hecke.IsCoprimeTo m0 I := by
        refine ⟨hI, ?_⟩
        intro v hv
        simp [m0] at hv
      have hleft : (1 : HeckeChar (CyclotomicField n ℚ)).idealValue I = 1 := by
        unfold HeckeChar.idealValue
        apply Multiset.prod_eq_one
        intro z hz
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hz
        by_cases h : P.IsPrime ∧ P ≠ ⊥
        · have hp : (1 : HeckeChar (CyclotomicField n ℚ)).primeValue
              ⟨P, h.1, h.2⟩ = 1 := by
            simpa [hχ] using hχprimeOne ⟨P, h.1, h.2⟩
          simp [h, hp]
        · simp [h]
      have hright : Hecke.charValue η0 I = 1 := by
        simp [Hecke.charValue, hcop, η0]
      exact hleft.trans hright.symm
    have hqsa : heckeLSeries (1 : HeckeChar (CyclotomicField n ℚ)) s =
        Hecke.LSeriesRay η0 s :=
      ArtinPrimitiveRoots.A2.qsa_heckeLSeries_eq_LSeriesRay
        (1 : HeckeChar (CyclotomicField n ℚ)) η0 hIval hs
    have hHAraw := d.HA.property.1 d.χ s hs
    have hHArawOne : d.HA.L (1 : HeckeChar (CyclotomicField n ℚ)) s =
        heckeLSeries (1 : HeckeChar (CyclotomicField n ℚ)) s := by
      simpa [HeckeAnalysis.L, hχ] using hHAraw
    have hFull : d.HA.L d.χ s = Hecke.LSeriesRay η0 s := by
      calc
        d.HA.L d.χ s = d.HA.L (1 : HeckeChar (CyclotomicField n ℚ)) s := by rw [hχ]
        _ = heckeLSeries (1 : HeckeChar (CyclotomicField n ℚ)) s := hHArawOne
        _ = Hecke.LSeriesRay η0 s := hqsa
    have hAgree : ∀ v : FinPlace (CyclotomicField n ℚ),
        v ∉ mS.finitePart.support →
          Hecke.charValue ηS v.asIdeal = Hecke.charValue η0 v.asIdeal := by
      intro v hv
      have hvS : v ∉ d.S.Sf := by simpa [hsup] using hv
      rw [hηSone]
      have h1 := rayCharValue_one_at_prime mS v (by simpa [hsup] using hv)
      have h0 := rayCharValue_one_at_prime m0 v (by simp [m0])
      exact h1.trans h0.symm
    have hchange := Hecke.LSeriesRay_change_modulus
      (m := mS) (n := m0) ηS η0 hAgree hs
    have hprod :
        (∏ v ∈ mS.finitePart.support,
          (1 - Hecke.charValue η0 v.asIdeal *
            ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) =
        ∏ v ∈ d.S.Sf,
          (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
      rw [hsup]
      apply Finset.prod_congr rfl
      intro v hv
      have h0 := rayCharValue_one_at_prime m0 v (by simp [m0])
      rw [h0]
      ring
    have hchange' : Hecke.LSeriesRay ηS s =
        Hecke.LSeriesRay η0 s *
          ∏ v ∈ d.S.Sf,
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
      rw [hchange, hprod]
    calc
      d.HA.LS d.S d.χ s =
          d.HA.L d.χ s * ∏ v ∈ d.S.Sf,
            (1 - d.χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := rfl
      _ = Hecke.LSeriesRay η0 s * ∏ v ∈ d.S.Sf,
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
          rw [hFull]
          congr 1
          apply Finset.prod_congr rfl
          intro v hv
          rw [hχprimeOne v]
          ring
      _ = Hecke.LSeriesRay ηS s := hchange'.symm
  · obtain ⟨K⟩ := ArtinPrimitiveRoots.A2.incompleteDictionary_exists d.χ d.U d.HA
    have htwist : d.χ * (d.U.kummer d.U.one)⁻¹ = d.χ := by
      ext x
      have hkx : d.U.kummer d.U.one x = 1 := by
        have h := congrArg (fun f : HeckeChar (CyclotomicField n ℚ) => f x)
          d.U.kummer_one
        simpa using h
      change (((d.χ x : ℂˣ) * (d.U.kummer d.U.one x)⁻¹ : ℂˣ) : ℂ) =
        ((d.χ x : ℂˣ) : ℂ)
      rw [hkx]
      simp
    have hω : d.U.omega d.U.one = d.χ := by
      calc
        d.U.omega d.U.one = d.χ * (d.U.kummer d.U.one)⁻¹ :=
          d.U.omega_induces_twist d.U.one
        _ = d.χ := htwist
    have hωne : d.U.omega d.U.one ≠ 1 := by
      rw [hω]
      exact hχ
    have h997 : 997 / 1000 < s.re := by linarith
    have hvalue := K.incomplete_eq d.U.one hωne s h997
    have hagree := (K.incomplete d.U.one hωne).agrees s hs
    have hinc : (K.incomplete d.U.one hωne).value s =
        ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S d.χ s := by
      calc
        _ = ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S
            (d.χ * (d.U.kummer d.U.one)⁻¹) s := hagree
        _ = ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S d.χ s :=
          congrArg (fun ψ => ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S ψ s) htwist
    have hvalue' : (K.incomplete d.U.one hωne).value s = d.HA.LS d.S d.χ s := by
      calc
        _ = d.HA.LS d.S (d.χ * (d.U.kummer d.U.one)⁻¹) s := hvalue
        _ = d.HA.LS d.S d.χ s := congrArg (fun ψ => d.HA.LS d.S ψ s) htwist
    calc
      d.HA.LS d.S d.χ s = (K.incomplete d.U.one hωne).value s := hvalue'.symm
      _ = ArtinPrimitiveRoots.A2.incompleteHeckeLSeries d.S d.χ s := hinc
      _ = Hecke.LSeriesRay (liftedRayChar d) s :=
        (liftedRaySeries_eq_incompleteHeckeLSeries d hs).symm

theorem finiteRayFactor_differentiable
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) :
    Differentiable ℂ (finiteRayFactor d) := by
  classical
  unfold finiteRayFactor
  refine Differentiable.fun_finsetProd ?_
  intro v hv
  have hNnat : Ideal.absNorm v.asIdeal ≠ 0 := by
    intro h
    exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNnat
  have hpow : Differentiable ℂ
      (fun s : ℂ => ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    intro s
    exact (differentiableAt_id.neg).const_cpow (Or.inl hN)
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (d.χ.primeValue v)).mul hpow)

theorem finiteRayFactor_ne_zero
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) {s : ℂ} (hs : 0 < s.re) :
    finiteRayFactor d s ≠ 0 := by
  classical
  unfold finiteRayFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  apply sub_ne_zero.mpr
  intro hzero
  have hterm : d.χ.primeValue v *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := hzero.symm
  have hnormOne : ‖d.χ.primeValue v *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ = 1 := by
    rw [hterm]
    norm_num
  have hNne : Ideal.absNorm v.asIdeal ≠ 0 := by
    intro h
    exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hNnat : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero hNne
  have hNgt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hNpos : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have hcpowNorm :
      ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
    simpa using Complex.norm_natCast_cpow_of_pos hNnat (-s)
  have htermNorm : ‖d.χ.primeValue v *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpowNorm]
    calc
      ‖d.χ.primeValue v‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right
              (heckeChar_primeValue_norm_le_one d.χ d.χ_finite v) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hNgt (neg_lt_zero.mpr hs)
  exact (ne_of_lt htermNorm) hnormOne

noncomputable def rayDeletion_from_context
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) :
    ArtinPrimitiveRoots.A2.RayDeletion d.S d.χ m η d.HA := by
  classical
  let mS := enlargedModulus d
  let ηS := liftedRayChar d
  have hsup : mS.finitePart.support = d.S.Sf := enlargedModulus_support d
  have hAgree : ∀ v : FinPlace (CyclotomicField n ℚ),
      v ∉ mS.finitePart.support →
        Hecke.charValue ηS v.asIdeal = Hecke.charValue η v.asIdeal := by
    intro v hv
    have hvS : v ∉ d.S.Sf := by simpa [hsup] using hv
    exact liftedRayChar_primeValue_eq d v hvS
  have hchange (s : ℂ) (hs : 1 < s.re) := Hecke.LSeriesRay_change_modulus
    (m := mS) (n := m) (s := s) ηS η hAgree hs
  have hfactorProd (s : ℂ) :
      (∏ v ∈ mS.finitePart.support,
        (1 - Hecke.charValue η v.asIdeal *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) = finiteRayFactor d s := by
    rw [hsup]
    let A := m.finitePart.support
    let B := d.S.Sf \ A
    have hdecomp : A ∪ B = d.S.Sf := Finset.union_sdiff_of_subset d.modulusSupport_subset
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact (Finset.mem_sdiff.mp hvB).2 hvA
    rw [← hdecomp, Finset.prod_union hdisj]
    have hA : ∏ v ∈ A,
        (1 - Hecke.charValue η v.asIdeal *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      rw [ArtinPrimitiveRoots.Dictionary.charValue_eq_zero_of_mem_support η hv]
      ring
    have hB : ∏ v ∈ B,
        (1 - Hecke.charValue η v.asIdeal *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) =
        ∏ v ∈ B,
          (1 - d.χ.primeValue v *
            ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hvM : v ∉ m.finitePart.support := (Finset.mem_sdiff.mp hv).2
      rw [← d.χ_prime v hvM |>.2]
    rw [hA, hB]
    simp [finiteRayFactor, B, A]
  refine {
    factor := finiteRayFactor d
    factor_holomorphic := finiteRayFactor_differentiable d
    factor_nonzero := fun s hs => finiteRayFactor_ne_zero d hs
    agrees := ?_ }
  intro s hs
  calc
    d.HA.LS d.S d.χ s = Hecke.LSeriesRay ηS s := haLS_eq_liftedRay d hs
    _ = Hecke.LSeriesRay η s * finiteRayFactor d s := by
      rw [hchange s hs, hfactorProd s]


end ArtinPrimitiveRoots.Proofs.a2_zf_top

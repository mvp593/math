import ArtinPrimitiveRoots.A2.Poisson.MissingPart024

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
theorem poissonLocalCPositiveHigh (v : FinPlace F) (hv : v ∉ S.Sf) (J t : ℕ) (ht : 0 < t) :
  ∀ k : ℕ, 2 ≤ k → localC R v hv t k J = 0 := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let pi := R.exterior.prime v hv
  let I0 := R.exterior.pow pi 0
  let Q0 := ResidueRing R.exterior I0
  letI : Fintype Q0 := R.exterior.residueFinite I0
  have hcard0 : Fintype.card Q0 = 1 := by
    have h := poissonAux_euler_residue_card_pow R v hv 0
    simpa [Q0, I0, pi] using h
  letI : Unique Q0 := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hcard0)
  obtain ⟨_, cJ, pRJ, hpJ, hpJgen⟩ := poissonAux_euler_prime_power_quotient_generator R v hv J
  have hcondition (d : Q0) : ∃ x : S.R,
      (primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d.out : F) =
        (primeGen R v : F) ^ 0 * (x : F) := by
    refine ⟨pRJ - d.out, ?_⟩
    rw [hpJ]
    simp
  have hphase (d x : Q0) : A.ψ v (algebraMap F (v.adicCompletion F)
      (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d.out : F)) *
        (x.out : F) / (primeGen R v : F) ^ (0 + 0)))) = 1 := by
    let z : S.R := (pRJ - d.out) * x.out
    have hz : -(((primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d.out : F)) *
        (x.out : F) / (primeGen R v : F) ^ (0 + 0)) = (-(z : S.R) : F) := by
      rw [hpJ]
      simp [z]
    rw [hz]
    exact poissonAux_euler_addchar_one_of_S_R v hv (-z)
  let p : Fˣ := primeGen R v
  let SB := a2_bridge_SYMBOL D S
  have hpVal : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ) := by
    simpa [p] using poissonAux_euler_primeGen_valuation R v hv
  have hpValLt : HeightOneSpectrum.valuation F v (p : F) < 1 := by
    rw [hpVal]
    simp
  have hpValLe : HeightOneSpectrum.valuation F v (p : F) ≤ 1 := hpValLt.le
  have hvalPowLe (n : ℕ) : HeightOneSpectrum.valuation F v ((p : F) ^ n) ≤ 1 := by
    obtain ⟨_, _, pRn, hpRn, _⟩ := poissonAux_euler_prime_power_quotient_generator R v hv n
    rw [hpRn]
    exact pRn.property v hv
  have hvalPowLt (n : ℕ) (hn : 0 < n) :
      HeightOneSpectrum.valuation F v ((p : F) ^ n) < 1 := by
    rw [(v.valuation F).map_pow]
    exact pow_lt_one₀ zero_le hpValLt hn.ne'
  have hresOne : residue v (1 : F) = 1 := by
    simpa using SB.residue_algebraMap v (1 : 𝓞 F)
  have hresPow : ∀ n : ℕ, residue v ((p : F) ^ n) = residue v (p : F) ^ n := by
    intro n
    induction n with
    | zero => simp [hresOne]
    | succ n ih =>
      calc
        residue v ((p : F) ^ (n + 1)) =
            residue v ((p : F) ^ n * (p : F)) := by rw [pow_succ]
        _ = residue v ((p : F) ^ n) * residue v (p : F) :=
          SB.residue_mul v _ _ (hvalPowLe n) hpValLe
        _ = residue v (p : F) ^ n * residue v (p : F) := by rw [ih]
        _ = residue v (p : F) ^ (n + 1) := by rw [pow_succ]
  have hresPzero : residue v (p : F) = 0 := by
    by_contra hne
    have hvalOne := (SB.residue_ne_zero v (p : F) hpValLe).mp hne
    have hexpOne : WithZero.exp (-1 : ℤ) = 1 := hpVal.symm.trans hvalOne
    have hlog := congrArg WithZero.log hexpOne
    simp at hlog
  have hresPowZero (n : ℕ) (hn : 0 < n) : residue v ((p : F) ^ n) = 0 := by
    rw [hresPow, hresPzero]
    simp [hn.ne']
  have hchiOne : chi D v (1 : F) = 1 := by
    have hresne : residue v (1 : F) ≠ 0 := by rw [hresOne]; exact one_ne_zero
    have hnorm := SB.chi_norm v (1 : F) hresne
    have hχne : chi D v (1 : F) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hnorm]
      norm_num
    have hmul := SB.chi_mul v hv (1 : F) 1
      (v.valuation_le_one (1 : 𝓞 F)) (v.valuation_le_one (1 : 𝓞 F))
    have hmul' : chi D v (1 : F) * 1 = chi D v (1 : F) * chi D v (1 : F) := by
      simpa using hmul
    exact (mul_left_cancel₀ hχne hmul').symm
  let It := R.exterior.pow pi t
  let Qt := ResidueRing R.exterior It
  let Q1 := ResidueRing R.exterior pi
  letI : Fintype Qt := R.exterior.residueFinite It
  letI : Fintype Q1 := R.exterior.residueFinite pi
  obtain ⟨rho, hrho, hrhoMk⟩ := poissonAux_euler_primePower_reduction R v hv t ht
  let f : Qt →+ Q1 := rho.toAddMonoidHom
  have hcardQt : Fintype.card Qt = Ideal.absNorm v.asIdeal ^ t := by
    simpa [Qt, It, pi] using poissonAux_euler_residue_card_pow R v hv t
  have hcardQ1 : Fintype.card Q1 = Ideal.absNorm v.asIdeal := by
    change @Fintype.card _ (R.exterior.residueFinite pi) = _
    rw [R.exterior.residue_card, R.exterior.prime_val]
  obtain ⟨resEq, hresEqBij, hresEqMk⟩ := poissonAux_euler_residueRing_bijective R v hv
  have hresReduce (x : Qt) : resEq (rho x) = residue v (x.out : F) := by
    have hxmk : rho x = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) x.out := by
      calc
        rho x = rho (Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) x.out) :=
          congrArg rho (Ideal.Quotient.mk_out x).symm
        _ = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) x.out := hrhoMk x.out
    rw [hxmk]
    exact hresEqMk x.out
  have hcardSum := poissonAux_euler_addHom_card_eq_card_mul_fiber f hrho
  rw [hcardQt, hcardQ1] at hcardSum
  have hpow : Ideal.absNorm v.asIdeal ^ t =
      Ideal.absNorm v.asIdeal * Ideal.absNorm v.asIdeal ^ (t - 1) := by
    have ht' : (t - 1) + 1 = t := by omega
    calc
      _ = Ideal.absNorm v.asIdeal ^ ((t - 1) + 1) :=
        congrArg (fun n : ℕ => Ideal.absNorm v.asIdeal ^ n) ht'.symm
      _ = Ideal.absNorm v.asIdeal ^ (t - 1) * Ideal.absNorm v.asIdeal := by
        rw [pow_succ]
      _ = _ := Nat.mul_comm _ _
  have hfiber0 : Fintype.card {x : Qt // f x = 0} =
      Ideal.absNorm v.asIdeal ^ (t - 1) := by
    have hqpos : 0 < Ideal.absNorm v.asIdeal := by
      exact lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)
    rw [hpow] at hcardSum
    exact Nat.mul_left_cancel hqpos hcardSum.symm
  have hfiber (a : Q1) : Fintype.card {x : Qt // rho x = a} =
      Ideal.absNorm v.asIdeal ^ (t - 1) := by
    simpa [f] using (poissonAux_euler_addHom_fiber_card f hrho a).trans hfiber0
  let d₀ : Q0 := 0
  obtain ⟨_, cT, pRT, hpT, hpTgen⟩ := poissonAux_euler_prime_power_quotient_generator R v hv t
  intro k hk
  have hkpos : 0 < k := by omega
  have hkne : k ≠ 0 := by omega
  let Ik := R.exterior.pow pi k
  let Qk := ResidueRing R.exterior Ik
  letI : Fintype Qk := R.exterior.residueFinite Ik
  let p : Fˣ := primeGen R v
  obtain ⟨_, cK, pRK, hpK, hpKgen⟩ :=
    poissonAux_euler_prime_power_quotient_generator R v hv k
  have hspanK : Ideal.span ({pRK} : Set S.R) =
      Ideal.span {R.exterior.genR Ik} := by
    rw [hpKgen]
    exact Ideal.span_singleton_mul_left_unit cK.isUnit
      (R.exterior.genR Ik)
  obtain ⟨rhoK, hrhoK, hrhoKMk⟩ :=
    poissonAux_euler_primePower_reduction R v hv k hkpos
  have hresReduceK (d : Qk) : resEq (rhoK d) =
      residue v (d.out : F) := by
    have hmk : rhoK d = Ideal.Quotient.mk
        (Ideal.span {R.exterior.genR pi}) d.out := by
      calc
        rhoK d = rhoK (Ideal.Quotient.mk
            (Ideal.span {R.exterior.genR Ik}) d.out) :=
          congrArg rhoK (Ideal.Quotient.mk_out d).symm
        _ = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) d.out :=
          hrhoKMk d.out
    rw [hmk]
    exact hresEqMk d.out
  obtain ⟨_, cKm1, pRKm1, hpRKm1, _⟩ :=
    poissonAux_euler_prime_power_quotient_generator R v hv (k - 1)
  obtain ⟨_, cTm1, pRTm1, hpRTm1, _⟩ :=
    poissonAux_euler_prime_power_quotient_generator R v hv (t - 1)
  have hpCross : (pRT : F) * (pRKm1 : F) =
      (pRK : F) * (pRTm1 : F) := by
    calc
      _ = (p : F) ^ t * (p : F) ^ (k - 1) := by
        rw [hpT, hpRKm1]
      _ = (p : F) ^ (t + (k - 1)) := by rw [← pow_add]
      _ = (p : F) ^ (k + (t - 1)) := by congr 1 <;> omega
      _ = (p : F) ^ k * (p : F) ^ (t - 1) := by rw [pow_add]
      _ = _ := by rw [← hpK, ← hpRTm1]
  let supports : Qk → Prop := fun d =>
    ∃ y : S.R, (p : F) ^ J - (p : F) ^ t * (d.out : F) =
      (p : F) ^ k * (y : F)
  have hsupportMem (d : Qk) : supports d ↔
      pRJ - pRT * d.out ∈ Ideal.span ({pRK} : Set S.R) := by
    have hdiv := poissonAux_euler_power_divisibility_iff p k pRK hpK
      (pRJ - pRT * d.out)
    constructor
    · rintro ⟨y, hy⟩
      apply hdiv.mp
      refine ⟨y, ?_⟩
      change (pRJ : F) - (pRT : F) * (d.out : F) =
        (p : F) ^ k * (y : F)
      calc
        _ = (p : F) ^ J - (p : F) ^ t * (d.out : F) := by
          rw [hpJ, hpT]
        _ = _ := hy
    · intro hmem
      rcases hdiv.mpr hmem with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      calc
        (p : F) ^ J - (p : F) ^ t * (d.out : F) =
            (pRJ : F) - (pRT : F) * (d.out : F) := by
          rw [hpJ, hpT]
        _ = (p : F) ^ k * (y : F) := hy
  have hsupportQuot (d : Qk) : supports d ↔
      Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik}) pRJ =
        Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik})
          (pRT * d.out) := by
    calc
      _ ↔ pRJ - pRT * d.out ∈ Ideal.span {pRK} := hsupportMem d
      _ ↔ pRJ - pRT * d.out ∈
          Ideal.span {R.exterior.genR Ik} := by rw [hspanK]
      _ ↔ _ :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem pRJ (pRT * d.out)).symm
  let arg (d : Qk) (x : Qt) : F :=
    -(((p : F) ^ J - (p : F) ^ t * (d.out : F)) *
      (x.out : F) / (p : F) ^ (k + t))
  have hCsum : localC R v hv t k J =
      ∑ x : Qt, chiPow D v (x.out : F) t *
        ∑ d : Qk, (if supports d then
            chiPow D v (d.out : F) k *
            A.ψ v (algebraMap F (v.adicCompletion F) (arg d x))
          else 0) := by
    unfold localC
    simp_rw [finsum_eq_sum_of_fintype]
    simp only [if_neg hkne, if_neg (Nat.ne_of_gt ht)]
    calc
      _ = ∑ d : Qk, ∑ x : Qt,
          (if supports d then chiPow D v (d.out : F) k *
            (chiPow D v (x.out : F) t *
              A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)))
           else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hs : supports d
        · have hsRaw : ∃ y : S.R, (p : F) ^ J -
              (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F) := by
            change ∃ y : S.R, (p : F) ^ J -
              (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F)
            exact hs
          conv_lhs => rw [if_pos hsRaw]
          conv_rhs => simp only [if_pos hs]
          rw [Finset.mul_sum]
        · have hsRaw : ¬ (∃ y : S.R, (p : F) ^ J -
              (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F)) := by
            change ¬ (∃ y : S.R, (p : F) ^ J -
              (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F))
            exact hs
          conv_lhs => rw [if_neg hsRaw]
          conv_rhs => simp only [if_neg hs]
          simp
      _ = ∑ x : Qt, ∑ d : Qk,
          (if supports d then chiPow D v (d.out : F) k *
            (chiPow D v (x.out : F) t *
              A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)))
           else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        calc
          _ = ∑ d : Qk, chiPow D v (x.out : F) t *
              (if supports d then chiPow D v (d.out : F) k *
                A.ψ v (algebraMap F (v.adicCompletion F) (arg d x))
               else 0) := by
            apply Finset.sum_congr rfl
            intro d hd
            by_cases hs : supports d
            · have hsRaw : ∃ y : S.R, (p : F) ^ J -
                  (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F) := by
                change ∃ y : S.R, (p : F) ^ J -
                  (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F)
                exact hs
              conv_lhs => rw [if_pos hs]
              conv_rhs => simp only [if_pos hs]
              ring
            · have hsRaw : ¬ (∃ y : S.R, (p : F) ^ J -
                  (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F)) := by
                change ¬ (∃ y : S.R, (p : F) ^ J -
                  (p : F) ^ t * (d.out : F) = (p : F) ^ k * (y : F))
                exact hs
              conv_lhs => rw [if_neg hs]
              conv_rhs => simp only [if_neg hs]
              simp
          _ = _ := by rw [Finset.mul_sum]
  have hpGen : S.IsGen (p : F) v.asIdeal := by
    have h := (bc.gen_spec pi).1
    simpa [p, pi, primeGen, hv, R.exterior.prime_val] using h
  obtain ⟨_, _, hpsi⟩ := a2_bridge_FINITE_CHAR D S A v hv p hpGen
  obtain ⟨ψ, hψprim, hψeval⟩ := hpsi
  let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun a =>
    ⟨algebraMap (𝓞 F) F a.out, fun w hw => w.valuation_le_one a.out⟩
  have hresLift (a : 𝓞 F ⧸ v.asIdeal) :
      residue v ((liftResidue a : S.R) : F) = a := by
    change residue v (algebraMap (𝓞 F) F a.out) = a
    calc
      _ = Ideal.Quotient.mk v.asIdeal a.out :=
        (a2_bridge_SYMBOL D S).residue_algebraMap v a.out
      _ = a := Ideal.Quotient.mk_out a
  have hresZero : residue v (0 : F) = 0 := by
    simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v (0 : 𝓞 F)
  have hresEqZero : resEq (0 : Q1) = 0 := by
    have hmk0 : Ideal.Quotient.mk
        (Ideal.span {R.exterior.genR pi}) (0 : S.R) = (0 : Q1) := by simp
    rw [← hmk0]
    exact (hresEqMk 0).trans hresZero
  have hresRhoDelta (deltaR : S.R)
      (hdelta : residue v (deltaR : F) = 0) :
      rhoK (Ideal.Quotient.mk
        (Ideal.span {R.exterior.genR Ik}) deltaR) = 0 := by
    apply hresEqBij.1
    calc
      resEq (rhoK (Ideal.Quotient.mk
          (Ideal.span {R.exterior.genR Ik}) deltaR)) =
          residue v (deltaR : F) := by
        rw [hrhoKMk, hresEqMk]
      _ = 0 := hdelta
      _ = resEq 0 := hresEqZero.symm
  have hresPkm1 : residue v (pRKm1 : F) = 0 := by
    rw [← hpRKm1, hresPowZero (k - 1) (by omega)]
  have hcoeffDelta :
      (p : F) ^ t * (pRKm1 : F) / (p : F) ^ (k + t) =
        1 / (p : F) := by
    rw [← hpRKm1]
    have hexp : k + t = t + (k - 1) + 1 := by omega
    calc
      _ = (p : F) ^ (t + (k - 1)) / (p : F) ^ (k + t) := by
        rw [← pow_add]
      _ = (p : F) ^ (t + (k - 1)) /
          (p : F) ^ (t + (k - 1) + 1) := by rw [hexp]
      _ = _ := by
        rw [pow_succ]
        field_simp [Units.ne_zero p]
  have hcoeffError :
      (p : F) ^ t * (pRK : F) / (p : F) ^ (k + t) = 1 := by
    rw [← hpK]
    calc
      _ = (p : F) ^ (t + k) / (p : F) ^ (k + t) := by
        rw [← pow_add]
      _ = _ := by rw [Nat.add_comm t k]; field_simp [Units.ne_zero p]
  let supportsD : Qk → Prop := supports
  have hDsumZero (x : Qt)
      (hxmask : chiPow D v (x.out : F) t ≠ 0) :
      (∑ d : Qk, (if supportsD d then chiPow D v (d.out : F) k *
        A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)) else 0)) = 0 := by
    let a : 𝓞 F ⧸ v.asIdeal := resEq (rho x)
    have hresx : residue v (x.out : F) = a := (hresReduce x).symm
    have hresxNe : residue v (x.out : F) ≠ 0 := by
      intro hzero
      have hzpow := SB.chiPow_zero v (x.out : F) (t : ℤ) hzero
      rw [hzpow] at hxmask
      exact hxmask rfl
    have ha : a ≠ 0 := by rw [← hresx]; exact hresxNe
    have hψshiftNe : ψ.mulShift a ≠ 1 := hψprim ha
    have hψwitness : ∃ b : 𝓞 F ⧸ v.asIdeal, ψ.mulShift a b ≠ 1 := by
      by_contra h
      push_neg at h
      apply hψshiftNe
      ext b
      exact h b
    obtain ⟨b, hb⟩ := hψwitness
    let c : ℂ := ψ.mulShift a b
    have hcne : c ≠ 1 := hb
    have hcval : c = ψ (b * a) := by
      change ψ (a * b) = ψ (b * a)
      exact congrArg ψ (mul_comm a b)
    let lambdaR : S.R := liftResidue b
    let prodLift : S.R := liftResidue b * liftResidue a
    let prodR : S.R := liftResidue b * x.out
    have hresProdR : residue v (prodR : F) = b * a := by
      change residue v ((liftResidue b : S.R) * x.out : F) = b * a
      rw [SB.residue_mul v (liftResidue b : F) (x.out : F)
        ((liftResidue b).property v hv) (x.out.property v hv),
        hresLift, hresx]
    have hresProdLift : residue v (prodLift : F) = b * a := by
      change residue v ((liftResidue b : S.R) *
        (liftResidue a : S.R) : F) = b * a
      rw [SB.residue_mul v (liftResidue b : F) (liftResidue a : F)
        ((liftResidue b).property v hv) ((liftResidue a).property v hv),
        hresLift, hresLift]
    have hψevalProd : ψ (b * a) =
        A.ψ v (algebraMap F (v.adicCompletion F)
          ((prodLift : F) / (p : F))) := by
      have hprodLift : (prodLift : F) =
          (liftResidue b : F) * (liftResidue a : F) := by
        rfl
      calc
        ψ (b * a) = ψ (a * b) := by congr 1 <;> exact (mul_comm b a)
        _ = A.ψ v (algebraMap F (v.adicCompletion F)
              (((liftResidue b : F) * (liftResidue a : F)) / (p : F))) :=
          hψeval a b
        _ = _ := by rw [← hprodLift]
    have hphaseValue :
        A.ψ v (algebraMap F (v.adicCompletion F)
          ((prodR : F) / (p : F))) = c := by
      have hresProd : residue v (prodR : F) = residue v (prodLift : F) :=
        hresProdR.trans hresProdLift.symm
      calc
        _ = A.ψ v (algebraMap F (v.adicCompletion F)
              ((prodLift : F) / (p : F))) :=
          poissonAux_euler_addchar_div_residue_congr D A v hv p hpVal
            prodR prodLift hresProd
        _ = ψ (b * a) := hψevalProd.symm
        _ = c := hcval.symm
    let deltaR : S.R := pRKm1 * lambdaR
    have hresDelta : residue v (deltaR : F) = 0 := by
      change residue v ((pRKm1 : F) * (lambdaR : F)) = 0
      rw [SB.residue_mul v (pRKm1 : F) (lambdaR : F)
        (pRKm1.property v hv) (lambdaR.property v hv), hresPkm1]
      simp
    let δ : Qk := Ideal.Quotient.mk
      (Ideal.span {R.exterior.genR Ik}) deltaR
    have hrhoδ : rhoK δ = 0 := hresRhoDelta deltaR hresDelta
    let τ : Qk ≃ Qk := {
      toFun := fun d => d + δ
      invFun := fun d => d - δ
      left_inv := by intro d; simp
      right_inv := by intro d; simp }
    have hresτ (d : Qk) :
        residue v ((τ d).out : F) = residue v (d.out : F) := by
      have hredτ : rhoK (τ d) = rhoK d := by
        calc
          rhoK (τ d) = rhoK (d + δ) := rfl
          _ = rhoK d + rhoK δ := rhoK.map_add d δ
          _ = rhoK d := by rw [hrhoδ]; simp
      calc
        _ = resEq (rhoK (τ d)) := (hresReduceK (τ d)).symm
        _ = resEq (rhoK d) := by rw [hredτ]
        _ = _ := hresReduceK d
    have hquotτ (d : Qk) :
        Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik}) (τ d).out =
          Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik})
            (d.out + deltaR) := by
      calc
        _ = τ d := Ideal.Quotient.mk_out (τ d)
        _ = d + δ := rfl
        _ = _ := by simp [δ]
    have hmemK (d : Qk) :
        (τ d).out - (d.out + deltaR) ∈
          Ideal.span ({pRK} : Set S.R) := by
      have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (τ d).out (d.out + deltaR)).mp (hquotτ d)
      exact hspanK.symm ▸ hm
    let aLift (d : Qk) : S.R :=
      Classical.choose (Ideal.mem_span_singleton.mp (hmemK d))
    have haLift (d : Qk) :
        (τ d).out - (d.out + deltaR) = pRK * aLift d :=
      Classical.choose_spec (Ideal.mem_span_singleton.mp (hmemK d))
    have hdelta (d : Qk) :
        (τ d).out - d.out = deltaR + pRK * aLift d := by
      calc
        _ = ((τ d).out - (d.out + deltaR)) + deltaR := by ring
        _ = pRK * aLift d + deltaR := by rw [haLift]
        _ = _ := by ring
    have hmulDiff (d : Qk) :
        pRT * (τ d).out - pRT * d.out ∈
          Ideal.span ({pRK} : Set S.R) := by
      apply Ideal.mem_span_singleton.mpr
      refine ⟨pRTm1 * lambdaR + pRT * aLift d, ?_⟩
      apply Subtype.ext
      calc
        ((pRT * (τ d).out - pRT * d.out : S.R) : F) =
            (pRT : F) * (((τ d).out : F) - (d.out : F)) := by
          simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]
          ring
        _ = (pRT : F) *
              ((deltaR : F) + (pRK : F) * (aLift d : F)) := by
          have hdeltaF := congrArg (fun y : S.R => (y : F)) (hdelta d)
          change ((τ d).out : F) - (d.out : F) =
            (deltaR : F) + (pRK : F) * (aLift d : F) at hdeltaF
          rw [hdeltaF]
        _ = (pRK : F) *
              ((pRTm1 : F) * (lambdaR : F) +
                (pRT : F) * (aLift d : F)) := by
          dsimp [deltaR]
          calc
            _ = ((pRT : F) * (pRKm1 : F)) * (lambdaR : F) +
                ((pRT : F) * (pRK : F)) * (aLift d : F) := by ring
            _ = ((pRK : F) * (pRTm1 : F)) * (lambdaR : F) +
                ((pRT : F) * (pRK : F)) * (aLift d : F) := by rw [hpCross]
            _ = _ := by ring
    have hsupportτ (d : Qk) : supports (τ d) ↔ supports d := by
      have hmkMul :
          Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik})
              (pRT * (τ d).out) =
            Ideal.Quotient.mk (Ideal.span {R.exterior.genR Ik})
              (pRT * d.out) := by
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
        have hmemMul : pRT * (τ d).out - pRT * d.out ∈
            Ideal.span {R.exterior.genR Ik} := by
          simpa only [hspanK] using hmulDiff d
        exact hmemMul
      rw [hsupportQuot (τ d), hsupportQuot d]
      constructor
      · intro h
        exact h.trans hmkMul
      · intro h
        exact h.trans hmkMul.symm
    let f : Qk → ℂ := fun d =>
      if supportsD d then chiPow D v (d.out : F) k *
        A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)) else 0
    have hphaseTrans (d : Qk) :
        A.ψ v (algebraMap F (v.adicCompletion F) (arg (τ d) x)) =
          c * A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)) := by
      have hpne : (p : F) ≠ 0 := Units.ne_zero p
      have hcoeffDelta :
          (p : F) ^ t * (pRKm1 : F) / (p : F) ^ (k + t) =
            1 / (p : F) := by
        rw [← hpRKm1]
        have hexp : k + t = t + (k - 1) + 1 := by omega
        calc
          _ = (p : F) ^ (t + (k - 1)) / (p : F) ^ (k + t) := by
            rw [← pow_add]
          _ = (p : F) ^ (t + (k - 1)) /
              (p : F) ^ (t + (k - 1) + 1) := by rw [hexp]
          _ = _ := by rw [pow_succ]; field_simp [hpne]
      have hcoeffError :
          (p : F) ^ t * (pRK : F) / (p : F) ^ (k + t) = 1 := by
        rw [← hpK]
        calc
          _ = (p : F) ^ (t + k) / (p : F) ^ (k + t) := by
            rw [← pow_add]
          _ = _ := by rw [Nat.add_comm t k]; field_simp [hpne]
      have hscaleDelta :
          (p : F) ^ t * (deltaR : F) / (p : F) ^ (k + t) =
            (lambdaR : F) / (p : F) := by
        dsimp [deltaR]
        calc
          _ = ((p : F) ^ t * (pRKm1 : F) /
              (p : F) ^ (k + t)) * (lambdaR : F) := by ring
          _ = _ := by rw [hcoeffDelta]; ring
      have hargDiff (d : Qk) :
          arg (τ d) x - (arg d x +
              (prodR : F) / (p : F)) =
            ((aLift d * x.out : S.R) : F) := by
        calc
          _ = (((p : F) ^ t * (deltaR : F) /
                (p : F) ^ (k + t)) * (x.out : F)) +
              (((p : F) ^ t * (pRK : F) /
                (p : F) ^ (k + t)) * (aLift d : F) * (x.out : F)) -
              (prodR : F) / (p : F) := by
            dsimp [arg]
            have hrep : (τ d).out = d.out + deltaR + pRK * aLift d := by
              calc
                _ = ((τ d).out - d.out) + d.out := by ring
                _ = deltaR + pRK * aLift d + d.out := by rw [hdelta]
                _ = _ := by ring
            rw [hrep]
            dsimp [prodR]
            field_simp [hpne]
            ring
          _ = ((aLift d * x.out : S.R) : F) := by
            rw [hscaleDelta, hcoeffError]
            dsimp [prodR]
            ring
      have hargVal (d : Qk) :
          HeightOneSpectrum.valuation F v
            (arg (τ d) x - (arg d x + (prodR : F) / (p : F))) ≤ 1 := by
        rw [hargDiff d]
        exact (aLift d * x.out).property v hv
      calc
        _ = A.ψ v (algebraMap F (v.adicCompletion F)
            (arg d x + (prodR : F) / (p : F))) :=
          poissonAux_euler_addchar_congr_integral A v (arg (τ d) x)
            (arg d x + (prodR : F) / (p : F)) (hargVal d)
        _ = A.ψ v (algebraMap F (v.adicCompletion F) (arg d x)) *
            A.ψ v (algebraMap F (v.adicCompletion F)
              ((prodR : F) / (p : F))) := by
          rw [← (A.ψ v).map_add_eq_mul]
          simp
        _ = _ := by rw [hphaseValue]; ring
    have htrans (d : Qk) : f (τ d) = c * f d := by
      by_cases hs : supportsD d
      · have hsτ : supportsD (τ d) := (hsupportτ d).2 hs
        have hchi := poissonAux_euler_chiPow_residue_congr D S v
          ((τ d).out : F) (d.out : F) k (hresτ d)
        simp only [f, if_pos hsτ, if_pos hs]
        rw [hchi, hphaseTrans]
        ring
      · have hsτ : ¬ supportsD (τ d) := by
          intro h
          exact hs ((hsupportτ d).1 h)
        simp [f, hs, hsτ]
    have hsumShift : (∑ d : Qk, f d) = ∑ d : Qk, f (τ d) := by
      exact Fintype.sum_equiv τ.symm _ _ (by intro d; simp)
    have hsumMul : (∑ d : Qk, f (τ d)) = c * ∑ d : Qk, f d := by
      calc
        _ = ∑ d : Qk, c * f d := by
          apply Finset.sum_congr rfl
          intro d hd
          exact htrans d
        _ = _ := by rw [Finset.mul_sum]
    have hsumEq : (∑ d : Qk, f d) = c * ∑ d : Qk, f d :=
      hsumShift.trans hsumMul
    have hsumZero : (∑ d : Qk, f d) = 0 := by
      have hmul : (1 - c) * (∑ d : Qk, f d) = 0 := by
        calc
          _ = (∑ d : Qk, f d) - c * ∑ d : Qk, f d := by ring
          _ = 0 := by rw [← hsumEq]; ring
      have hcnz : 1 - c ≠ 0 := by
        intro heq
        exact hcne (sub_eq_zero.mp heq).symm
      exact (mul_eq_zero.mp hmul).resolve_left hcnz
    exact hsumZero
  have hresSum : localC R v hv t k J = 0 := by
    rw [hCsum]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hχx : chiPow D v (x.out : F) t = 0
    · simp [hχx]
    · rw [hDsumZero x hχx]
      simp
  exact hresSum

end PoissonSupplementary

end ArtinPrimitiveRoots.A2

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
theorem poissonLocalCPositiveOne (v : FinPlace F) (hv : v ∉ S.Sf) (J t : ℕ) (ht : 0 < t) :
  localC R v hv t 1 J = (if t ≤ J then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (t - 1) *
    localT R v ((t : ℤ) - 1) ((primeGen R v : F) ^ (J - t)) else 0) := by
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
  have hC1 : localC R v hv t 1 J =
      (if t ≤ J then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (t - 1) *
        localT R v ((t : ℤ) - 1) ((primeGen R v : F) ^ (J - t)) else 0) := by
    by_cases hJ0 : J = 0
    · subst J
      let I1 := R.exterior.pow pi 1
      let Q1local := ResidueRing R.exterior I1
      letI : Fintype Q1local := R.exterior.residueFinite I1
      let p : Fˣ := primeGen R v
      have hpValLocal : HeightOneSpectrum.valuation F v (p : F) =
          WithZero.exp (-1 : ℤ) := by simpa [p] using poissonAux_euler_primeGen_valuation R v hv
      have hpLtLocal : HeightOneSpectrum.valuation F v (p : F) < 1 := by
        rw [hpValLocal]
        simp
      obtain ⟨_, _, pRTprev, hpRTprev, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv (t - 1)
      have hpTfactor : (p : F) ^ t = (p : F) * (pRTprev : F) := by
        have ht' : t = 1 + (t - 1) := by omega
        rw [ht', pow_add, hpRTprev]
        simp [p]
      have hnoSupport (d : Q1local) :
          ¬ ∃ z : S.R, (p : F) ^ 0 - (p : F) ^ t * (d.out : F) =
            (p : F) ^ 1 * (z : F) := by
        rintro ⟨z, hz⟩
        have hz' : 1 - (p : F) ^ t * (d.out : F) =
            (p : F) * (z : F) := by simpa [pow_zero, pow_one] using hz
        let w : S.R := z + pRTprev * d.out
        have hw : (p : F) * (w : F) = 1 := by
          dsimp [w]
          have hz'' := hz'
          rw [hpTfactor] at hz''
          calc
            (p : F) * ((z : F) + (pRTprev : F) * (d.out : F)) =
                (p : F) * (z : F) +
                  (p : F) * ((pRTprev : F) * (d.out : F)) := by rw [mul_add]
            _ = 1 := by
              rw [← mul_assoc, ← hz'']
              exact sub_add_cancel _ _
        have hwVal : HeightOneSpectrum.valuation F v (w : F) ≤ 1 := w.property v hv
        have hwProd : HeightOneSpectrum.valuation F v ((p : F) * (w : F)) < 1 := by
          rw [(v.valuation F).map_mul]
          by_cases hw0 : HeightOneSpectrum.valuation F v (w : F) = 0
          · rw [hw0, mul_zero]
            exact zero_lt_one
          · have hwpos : 0 < HeightOneSpectrum.valuation F v (w : F) :=
              lt_of_le_of_ne zero_le (Ne.symm hw0)
            calc
              _ < 1 * HeightOneSpectrum.valuation F v (w : F) :=
                mul_lt_mul_of_pos_right hpLtLocal hwpos
              _ ≤ 1 := by simpa using hwVal
        rw [hw] at hwProd
        simp at hwProd
      unfold localC
      rw [finsum_eq_sum_of_fintype]
      change (∑ d ∈ (Finset.univ : Finset Q1local),
          (if ∃ z : S.R, (primeGen R v : F) ^ 0 -
              (primeGen R v : F) ^ t * (d.out : F) =
                (primeGen R v : F) ^ 1 * (z : F) then
            (if 1 = 0 then 1 else chiPow D v (d.out : F) 1) *
              ∑ᶠ z : Qt,
                (if t = 0 then 1 else chiPow D v (z.out : F) t) *
                  A.ψ v (algebraMap F (v.adicCompletion F)
                    (-(((primeGen R v : F) ^ 0 - (primeGen R v : F) ^ t *
                        (d.out : F)) * (z.out : F) /
                      (primeGen R v : F) ^ (1 + t)))) else 0)) =
        if t ≤ 0 then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (t - 1) *
          localT R v ((t : ℤ) - 1) ((primeGen R v : F) ^ (0 - t)) else 0
      rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro d hd
      have hcond : ¬ ∃ z : S.R,
          (primeGen R v : F) ^ 0 - (primeGen R v : F) ^ t * (d.out : F) =
            (primeGen R v : F) ^ 1 * (z : F) := by
        simpa only [p, pow_zero, pow_one] using hnoSupport d
      change (if ∃ z : S.R,
          (primeGen R v : F) ^ 0 - (primeGen R v : F) ^ t * (d.out : F) =
            (primeGen R v : F) ^ 1 * (z : F) then
          (if 1 = 0 then 1 else chiPow D v (d.out : F) 1) *
            ∑ᶠ z : Qt,
              (if t = 0 then 1 else chiPow D v (z.out : F) t) *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  (-(((primeGen R v : F) ^ 0 - (primeGen R v : F) ^ t *
                      (d.out : F)) * (z.out : F) /
                    (primeGen R v : F) ^ (1 + t)))) else 0) = 0
      rw [if_neg hcond]
    · have hJpos : 0 < J := by omega
      let I1 := R.exterior.pow pi 1
      let Q1local := ResidueRing R.exterior I1
      letI : Fintype Q1local := R.exterior.residueFinite I1
      let p : Fˣ := primeGen R v
      have hpne : (p : F) ≠ 0 := Units.ne_zero _
      have hpValLocal : HeightOneSpectrum.valuation F v (p : F) =
          WithZero.exp (-1 : ℤ) := by simpa [p] using poissonAux_euler_primeGen_valuation R v hv
      obtain ⟨_, _, pRJm1, hpRJm1, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv (J - 1)
      obtain ⟨_, _, pRTm1, hpRTm1, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv (t - 1)
      have hpJfactor : (p : F) ^ J = (p : F) * (pRJm1 : F) := by
        have hJ' : J = 1 + (J - 1) := by omega
        rw [hJ', pow_add, hpRJm1]
        simp [p]
      have hpTfactor1 : (p : F) ^ t = (p : F) * (pRTm1 : F) := by
        have ht' : t = 1 + (t - 1) := by omega
        rw [ht', pow_add, hpRTm1]
        simp [p]
      obtain ⟨rho1, hrho1, hrho1Mk⟩ :=
        poissonAux_euler_primePower_reduction R v hv 1 (by norm_num)
      have hcardQ1local : Fintype.card Q1local = Ideal.absNorm v.asIdeal := by
        simpa [Q1local, I1, pi] using poissonAux_euler_residue_card_pow R v hv 1
      have hcardSame : Fintype.card Q1local = Fintype.card Q1 :=
        hcardQ1local.trans hcardQ1.symm
      have hbij1 : Function.Bijective rho1 :=
        (Fintype.bijective_iff_surjective_and_card rho1).2 ⟨hrho1, hcardSame⟩
      let e1 : Q1local ≃ Q1 := Equiv.ofBijective rho1 hbij1
      have hredMk1 (d : Q1local) :
          rho1 d = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) d.out := by
        calc
          rho1 d = rho1 (Ideal.Quotient.mk
              (Ideal.span {R.exterior.genR I1}) d.out) :=
            congrArg rho1 (Ideal.Quotient.mk_out d).symm
          _ = Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) d.out :=
            hrho1Mk d.out
      have hresD1 (d : Q1local) :
          residue v (d.out : F) = residue v ((rho1 d).out : F) := by
        calc
          residue v (d.out : F) =
              resEq (Ideal.Quotient.mk (Ideal.span {R.exterior.genR pi}) d.out) :=
            (hresEqMk d.out).symm
          _ = resEq (rho1 d) := by rw [hredMk1]
          _ = resEq (Ideal.Quotient.mk
              (Ideal.span {R.exterior.genR pi}) (rho1 d).out) := by
            rw [Ideal.Quotient.mk_out]
          _ = residue v ((rho1 d).out : F) := hresEqMk (rho1 d).out
      have houterLocal (x₀ : Qt) (hx₀ : residue v (x₀.out : F) ≠ 0) :
          (∑ d : Q1local, chiPow D v (d.out : F) 1 *
            A.ψ v (algebraMap F (v.adicCompletion F)
              ((d.out : F) * (x₀.out : F) / (p : F)))) =
            localT R v 1 1 * star (chi D v (x₀.out : F)) := by
        let f₁ : Q1 → ℂ := fun b =>
          chiPow D v (b.out : F) 1 * A.ψ v (algebraMap F (v.adicCompletion F)
            ((b.out : F) * (x₀.out : F) / (p : F)))
        have hterm (d : Q1local) :
            chiPow D v (d.out : F) 1 * A.ψ v (algebraMap F (v.adicCompletion F)
              ((d.out : F) * (x₀.out : F) / (p : F))) = f₁ (rho1 d) := by
          have hchi := poissonAux_euler_chiPow_residue_congr D S v
            (d.out : F) ((rho1 d).out : F) 1 (hresD1 d)
          have hresProd : residue v ((d.out * x₀.out : S.R) : F) =
              residue v (((rho1 d).out * x₀.out : S.R) : F) := by
            calc
              _ = residue v (d.out : F) * residue v (x₀.out : F) :=
                SB.residue_mul v (d.out : F) (x₀.out : F)
                  (d.out.property v hv) (x₀.out.property v hv)
              _ = residue v ((rho1 d).out : F) * residue v (x₀.out : F) := by
                rw [hresD1]
              _ = _ := (SB.residue_mul v ((rho1 d).out : F) (x₀.out : F)
                ((rho1 d).out.property v hv) (x₀.out.property v hv)).symm
          have hpsi := poissonAux_euler_addchar_div_residue_congr D A v hv p hpValLocal
            (d.out * x₀.out) ((rho1 d).out * x₀.out) hresProd
          have hpsi' : A.ψ v (algebraMap F (v.adicCompletion F)
              ((d.out : F) * (x₀.out : F) / (p : F))) =
              A.ψ v (algebraMap F (v.adicCompletion F)
              (((rho1 d).out : F) * (x₀.out : F) / (p : F))) := by
            simpa only [Subalgebra.coe_mul] using hpsi
          calc
            _ = chiPow D v ((rho1 d).out : F) 1 *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  ((d.out : F) * (x₀.out : F) / (p : F))) := by rw [hchi]
            _ = _ := by rw [hpsi']
        calc
          _ = ∑ d : Q1local, f₁ (rho1 d) := by
            apply Finset.sum_congr rfl
            intro d hd
            exact hterm d
          _ = ∑ b : Q1, f₁ b := by
            exact Fintype.sum_equiv e1 (fun d => f₁ (e1 d)) f₁
              (by intro d; rfl)
          _ = localT R v 1 1 * star (chi D v (x₀.out : F)) :=
            poissonAux_euler_localD_gauss_sum R v hv x₀.out hx₀
      let yD : Q1local → S.R := fun d => pRJm1 - pRTm1 * d.out
      have hnum (d : Q1local) :
          (p : F) ^ J - (p : F) ^ t * (d.out : F) =
            (p : F) * (yD d : F) := by
        rw [hpJfactor, hpTfactor1]
        dsimp [yD]
        ring
      have hsupport (d : Q1local) : ∃ z : S.R,
          (primeGen R v : F) ^ J - (primeGen R v : F) ^ t * (d.out : F) =
            (primeGen R v : F) ^ 1 * (z : F) := by
        refine ⟨yD d, ?_⟩
        simpa [p, pow_one] using hnum d
      have hargSplit (d : Q1local) (z : Qt) :
          -(((p : F) ^ J - (p : F) ^ t * (d.out : F)) * (z.out : F) /
              (p : F) ^ (1 + t)) =
            -((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)) +
              (d.out : F) * (z.out : F) / (p : F) := by
        field_simp [hpne]
        ring
      have hphaseFactor (d : Q1local) (z : Qt) :
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-(((p : F) ^ J - (p : F) ^ t * (d.out : F)) * (z.out : F) /
                (p : F) ^ (1 + t)))) =
            A.ψ v (algebraMap F (v.adicCompletion F)
                (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) *
          A.ψ v (algebraMap F (v.adicCompletion F)
              ((d.out : F) * (z.out : F) / (p : F))) := by
        have hmap : algebraMap F (v.adicCompletion F)
            (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)) +
              (d.out : F) * (z.out : F) / (p : F)) =
            algebraMap F (v.adicCompletion F)
                (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t))) +
              algebraMap F (v.adicCompletion F)
                ((d.out : F) * (z.out : F) / (p : F)) := by simp
        rw [hargSplit]
        rw [hmap]
        exact (A.ψ v).map_add_eq_mul _ _
      have hCsum : localC R v hv t 1 J =
          ∑ d : Q1local, chiPow D v (d.out : F) 1 *
            ∑ z : Qt, (if t = 0 then 1 else chiPow D v (z.out : F) t) *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-(((p : F) ^ J - (p : F) ^ t * (d.out : F)) *
                    (z.out : F) / (p : F) ^ (1 + t)))) := by
        unfold localC
        simp_rw [finsum_eq_sum_of_fintype]
        apply Finset.sum_congr rfl
        intro d hd
        have hs := hsupport d
        change (if ∃ z : S.R,
            (primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
              (d.out : F) = (primeGen R v : F) ^ 1 * (z : F) then
            (if 1 = 0 then 1 else chiPow D v (d.out : F) 1) *
              ∑ z : Qt, (if t = 0 then 1 else chiPow D v (z.out : F) t) *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
                      (d.out : F)) * (z.out : F) /
                    (primeGen R v : F) ^ (1 + t)))) else 0) =
          chiPow D v (d.out : F) 1 *
            ∑ z : Qt, (if t = 0 then 1 else chiPow D v (z.out : F) t) *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
                    (d.out : F)) * (z.out : F) /
                  (primeGen R v : F) ^ (1 + t))))
        rw [if_pos hs]
        simp only [if_neg (by norm_num : (1 : ℕ) ≠ 0)]
      have hsumRearrange :
          (∑ d : Q1local, chiPow D v (d.out : F) 1 *
            ∑ z : Qt, (if t = 0 then 1 else chiPow D v (z.out : F) t) *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-(((p : F) ^ J - (p : F) ^ t * (d.out : F)) *
                    (z.out : F) / (p : F) ^ (1 + t))))) =
            ∑ z : Qt, chiPow D v (z.out : F) t *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) *
              ∑ d : Q1local, chiPow D v (d.out : F) 1 *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  ((d.out : F) * (z.out : F) / (p : F))) := by
        simp only [if_neg (Nat.ne_of_gt ht)]
        simp_rw [hphaseFactor]
        calc
          _ = ∑ d : Q1local, ∑ z : Qt,
              chiPow D v (d.out : F) 1 *
                (chiPow D v (z.out : F) t *
                  (A.ψ v (algebraMap F (v.adicCompletion F)
                    (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) *
                    A.ψ v (algebraMap F (v.adicCompletion F)
                      ((d.out : F) * (z.out : F) / (p : F))))) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.mul_sum]
          _ = ∑ z : Qt, ∑ d : Q1local,
              chiPow D v (d.out : F) 1 *
                (chiPow D v (z.out : F) t *
                  (A.ψ v (algebraMap F (v.adicCompletion F)
                    (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) *
                    A.ψ v (algebraMap F (v.adicCompletion F)
                      ((d.out : F) * (z.out : F) / (p : F))))) :=
            Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro z hz
            conv_rhs => rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            ring
      have houter (z : Qt) (hz : residue v (z.out : F) ≠ 0) :
          (∑ d : Q1local, chiPow D v (d.out : F) 1 *
            A.ψ v (algebraMap F (v.adicCompletion F)
              ((d.out : F) * (z.out : F) / (p : F)))) =
            localT R v 1 1 * star (chi D v (z.out : F)) := by
        exact houterLocal z hz
      have hcharTimes (z : Qt) :
          chiPow D v (z.out : F) t * star (chi D v (z.out : F)) =
            chiPow D v (z.out : F) ((t : ℤ) - 1) := by
        by_cases hz : residue v (z.out : F) = 0
        · rw [SB.chiPow_zero v (z.out : F) t hz,
            SB.chiPow_zero v (z.out : F) ((t : ℤ) - 1) hz]
          simp
        · rw [SB.chiPow_nonzero v (z.out : F) t hz,
            SB.chiPow_nonzero v (z.out : F) ((t : ℤ) - 1) hz]
          have hstar : star (chi D v (z.out : F)) =
              (chi D v (z.out : F))⁻¹ := by
            exact (Complex.inv_eq_conj
              (SB.chi_norm v (z.out : F) hz)).symm
          have hchiNe : chi D v (z.out : F) ≠ 0 := by
            apply norm_ne_zero_iff.mp
            rw [SB.chi_norm v (z.out : F) hz]
            norm_num
          rw [hstar]
          rw [← zpow_neg_one]
          rw [show (t : ℤ) - 1 = (t : ℤ) + (-1 : ℤ) by omega]
          conv_rhs => rw [zpow_add₀ hchiNe]
      have hcollapsed :
          (∑ z : Qt, chiPow D v (z.out : F) t *
            A.ψ v (algebraMap F (v.adicCompletion F)
              (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) *
            ∑ d : Q1local, chiPow D v (d.out : F) 1 *
              A.ψ v (algebraMap F (v.adicCompletion F)
                ((d.out : F) * (z.out : F) / (p : F)))) =
          localT R v 1 1 *
            ∑ z : Qt, chiPow D v (z.out : F) ((t : ℤ) - 1) *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)))) := by
        calc
          _ = ∑ z : Qt, localT R v 1 1 *
              (chiPow D v (z.out : F) ((t : ℤ) - 1) *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t))))) := by
            apply Finset.sum_congr rfl
            intro z hz
            by_cases hz0 : residue v (z.out : F) = 0
            · rw [SB.chiPow_zero v (z.out : F) t hz0,
                SB.chiPow_zero v (z.out : F) ((t : ℤ) - 1) hz0]
              simp
            · rw [houter z hz0]
              calc
                _ = localT R v 1 1 *
                    ((chiPow D v (z.out : F) t *
                        star (chi D v (z.out : F))) *
                      A.ψ v (algebraMap F (v.adicCompletion F)
                        (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t))))) := by
                  ring
                _ = _ := by rw [hcharTimes]
          _ = _ := by rw [Finset.mul_sum]
      by_cases hcut1 : t ≤ J
      · let m : ℕ := J - t
        obtain ⟨_, _, pRm, hpm, _⟩ :=
          poissonAux_euler_prime_power_quotient_generator R v hv m
        have hm : J = t + m := by
          dsimp [m]
          omega
        have hpNum : (p : F) ^ J = (p : F) ^ t * (pRm : F) := by
          rw [hm, pow_add, hpm]
        have hpDen : (p : F) ^ (1 + t) = (p : F) ^ t * (p : F) := by
          rw [show 1 + t = t + 1 by omega, pow_succ]
        have hpne : (p : F) ≠ 0 := Units.ne_zero _
        have hbase (z : Qt) :
            -((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t)) =
              -((pRm : F) * (z.out : F) / (p : F)) := by
          rw [hpNum, hpDen]
          field_simp [hpne]
        have hlocalSum :
            (∑ z : Qt, chiPow D v (z.out : F) ((t : ℤ) - 1) *
              A.ψ v (algebraMap F (v.adicCompletion F)
                (-((p : F) ^ J * (z.out : F) / (p : F) ^ (1 + t))))) =
              (qI v.asIdeal : ℂ) ^ (t - 1) *
                localT R v ((t : ℤ) - 1) (pRm : F) := by
          calc
            _ = ∑ z : Qt, chiPow D v (z.out : F) ((t : ℤ) - 1) *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  (-((pRm : F) * (z.out : F) / (p : F)))) := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [hbase z]
            _ = _ := by
              simpa [Qt, It, pi] using
                (poissonAux_euler_primePower_localT_sum R v hv t ht ((t : ℤ) - 1) pRm)
        rw [hCsum, hsumRearrange, hcollapsed, hlocalSum, if_pos hcut1]
        rw [hpm]
        ring
      · let r : ℕ := t - J
        have hr : 0 < r := by dsimp [r]; omega
        have hJr : J + r = t := by dsimp [r]; omega
        obtain ⟨_, _, pRr, hpRr, _⟩ :=
          poissonAux_euler_prime_power_quotient_generator R v hv r
        obtain ⟨_, cTt, pRTt, hpRTt, hpRTtgen⟩ :=
          poissonAux_euler_prime_power_quotient_generator R v hv t
        have hspanT : Ideal.span ({pRTt} : Set S.R) =
            Ideal.span {R.exterior.genR It} := by
          rw [hpRTtgen]
          exact Ideal.span_singleton_mul_left_unit cTt.isUnit
            (R.exterior.genR It)
        have hpGen' : S.IsGen (p : F) v.asIdeal := by
          have h := (bc.gen_spec pi).1
          simpa [p, pi, primeGen, hv, R.exterior.prime_val] using h
        obtain ⟨_, _, hpsi⟩ :=
          a2_bridge_FINITE_CHAR D S A v hv p hpGen'
        obtain ⟨ψ, hψprim, hψeval⟩ := hpsi
        have hψne : ψ ≠ (1 : AddChar (𝓞 F ⧸ v.asIdeal) ℂ) := by
          intro hψone
          have hshift : ψ.mulShift (1 : 𝓞 F ⧸ v.asIdeal) = 1 := by
            ext z
            simp [AddChar.mulShift_apply, hψone]
          exact (hψprim one_ne_zero) hshift
        have hψwitness : ∃ z : 𝓞 F ⧸ v.asIdeal, ψ z ≠ 1 := by
          by_contra h
          push_neg at h
          apply hψne
          ext z
          exact h z
        obtain ⟨z, hz⟩ := hψwitness
        have hz0 : z ≠ 0 := by
          intro hz0
          subst z
          simpa using hz
        let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun a =>
          ⟨algebraMap (𝓞 F) F a.out, fun w hw => w.valuation_le_one a.out⟩
        have hresLift (a : 𝓞 F ⧸ v.asIdeal) :
            residue v ((liftResidue a : S.R) : F) = a := by
          change residue v (algebraMap (𝓞 F) F a.out) = a
          calc
            _ = Ideal.Quotient.mk v.asIdeal a.out :=
              SB.residue_algebraMap v a.out
            _ = a := Ideal.Quotient.mk_out a
        let lambdaR : S.R := liftResidue z
        let posProdR : S.R := liftResidue 1 * liftResidue z
        let c : ℂ := ψ z
        have hresPosProd : residue v (posProdR : F) = z := by
          change residue v ((liftResidue 1 : S.R) *
            (liftResidue z : S.R) : F) = z
          rw [SB.residue_mul v (liftResidue 1 : F) (liftResidue z : F)
            ((liftResidue 1).property v hv) ((liftResidue z).property v hv),
            hresLift, hresLift]
          simp
        have hψevalLambda :
            A.ψ v (algebraMap F (v.adicCompletion F)
              ((lambdaR : F) / (p : F))) = c := by
          have hψevalProd : ψ z = A.ψ v (algebraMap F (v.adicCompletion F)
              ((posProdR : F) / (p : F))) := by
            simpa [posProdR, liftResidue, p] using
              hψeval z (1 : 𝓞 F ⧸ v.asIdeal)
          calc
            _ = A.ψ v (algebraMap F (v.adicCompletion F)
                ((posProdR : F) / (p : F))) :=
              (poissonAux_euler_addchar_div_residue_congr D A v hv p hpValLocal
                posProdR lambdaR (hresPosProd.trans (hresLift z).symm)).symm
            _ = ψ z := hψevalProd.symm
            _ = c := rfl
        have hpRrRes : residue v (pRr : F) = 0 := by
          rw [← hpRr, hresPowZero r hr]
        let deltaR : S.R := pRr * lambdaR
        have hresDelta : residue v (deltaR : F) = 0 := by
          change residue v ((pRr : F) * (lambdaR : F)) = 0
          rw [SB.residue_mul v (pRr : F) (lambdaR : F)
            (pRr.property v hv) (lambdaR.property v hv), hpRrRes]
          simp
        have hresZero : residue v (0 : F) = 0 := by
          simpa using SB.residue_algebraMap v (0 : 𝓞 F)
        have hresEqZero : resEq (0 : Q1) = 0 := by
          have hmk0 : Ideal.Quotient.mk
              (Ideal.span {R.exterior.genR pi}) (0 : S.R) = (0 : Q1) := by simp
          rw [← hmk0]
          exact (hresEqMk 0).trans hresZero
        let δ : Qt := Ideal.Quotient.mk
          (Ideal.span {R.exterior.genR It}) deltaR
        have hresRhoδ : resEq (rho δ) = 0 := by
          have hmkδ : rho δ = Ideal.Quotient.mk
              (Ideal.span {R.exterior.genR pi}) deltaR := by
            dsimp [δ]
            exact hrhoMk deltaR
          rw [hmkδ, hresEqMk]
          exact hresDelta
        have hrhoδ : rho δ = 0 :=
          hresEqBij.1 (hresRhoδ.trans hresEqZero.symm)
        let τ : Qt ≃ Qt := {
          toFun := fun x => x - δ
          invFun := fun x => x + δ
          left_inv := by intro x; simp
          right_inv := by intro x; simp }
        have hredτ (x : Qt) : rho (τ x) = rho x := by
          calc
            rho (τ x) = rho (x - δ) := rfl
            _ = rho x - rho δ := rho.map_sub x δ
            _ = rho x := by rw [hrhoδ]; simp
        have hresτ (x : Qt) :
            residue v ((τ x).out : F) = residue v (x.out : F) := by
          calc
            _ = resEq (rho (τ x)) := (hresReduce (τ x)).symm
            _ = resEq (rho x) := by rw [hredτ]
            _ = _ := hresReduce x
        have hquotτ (x : Qt) :
            Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) (τ x).out =
              Ideal.Quotient.mk (Ideal.span {R.exterior.genR It})
                (x.out - deltaR) := by
          calc
            _ = τ x := Ideal.Quotient.mk_out (τ x)
            _ = x - δ := rfl
            _ = _ := by simp [δ]
        have hmemT (x : Qt) :
            (τ x).out - (x.out - deltaR) ∈
              Ideal.span ({pRTt} : Set S.R) := by
          have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem
            (τ x).out (x.out - deltaR)).mp (hquotτ x)
          exact hspanT.symm ▸ hm
        let aLift (x : Qt) : S.R :=
          Classical.choose (Ideal.mem_span_singleton.mp (hmemT x))
        have haLift (x : Qt) :
            (τ x).out - (x.out - deltaR) = pRTt * aLift x :=
          Classical.choose_spec (Ideal.mem_span_singleton.mp (hmemT x))
        have hdelta (x : Qt) :
            ((τ x).out : F) - (x.out : F) =
              -((deltaR : F)) + (pRTt : F) * (aLift x : F) := by
          have haF := congrArg (fun y : S.R => (y : F)) (haLift x)
          change ((τ x).out : F) - ((x.out : F) - (deltaR : F)) =
            (pRTt : F) * (aLift x : F) at haF
          calc
            _ = (((τ x).out : F) - ((x.out : F) - (deltaR : F))) -
                (deltaR : F) := by ring
            _ = (pRTt : F) * (aLift x : F) - (deltaR : F) := by rw [haF]
            _ = _ := by ring
        have hpPowShift : (p : F) ^ J * (p : F) ^ r = (p : F) ^ t := by
          calc
            _ = (p : F) ^ (J + r) := by rw [← pow_add]
            _ = _ := by rw [hJr]
        have hscaleDelta :
            (p : F) ^ J * (deltaR : F) / (p : F) ^ (1 + t) =
              (lambdaR : F) / (p : F) := by
          dsimp [deltaR]
          rw [← hpRr, show 1 + t = t + 1 by omega, pow_succ]
          rw [show (p : F) ^ J * ((p : F) ^ r * (lambdaR : F)) =
            ((p : F) ^ J * (p : F) ^ r) * (lambdaR : F) by ring,
            hpPowShift]
          field_simp [hpne]
        have hscaleError :
            (p : F) ^ J * (pRTt : F) / (p : F) ^ (1 + t) =
              (p : F) ^ (J - 1) := by
          rw [← hpRTt, show 1 + t = t + 1 by omega]
          have hexp : J + t = (J - 1) + (t + 1) := by omega
          calc
            _ = (p : F) ^ (J + t) / (p : F) ^ (t + 1) := by
              rw [← pow_add]
            _ = ((p : F) ^ (J - 1) * (p : F) ^ (t + 1)) /
                (p : F) ^ (t + 1) := by rw [hexp, pow_add]
            _ = _ := by
              rw [pow_succ]
              field_simp [hpne]
        have hscaleErrorMul (x : Qt) :
            (p : F) ^ J * (pRTt : F) * (aLift x : F) /
                (p : F) ^ (1 + t) =
              (p : F) ^ (J - 1) * (aLift x : F) := by
          calc
            _ = ((p : F) ^ J * (pRTt : F) /
                (p : F) ^ (1 + t)) * (aLift x : F) := by ring
            _ = _ := by rw [hscaleError]
        have hdeltaPoint (x : Qt) :
            ((τ x).out : F) =
              (x.out : F) - (deltaR : F) +
                (pRTt : F) * (aLift x : F) := by
          calc
            _ = (((τ x).out : F) - (x.out : F)) + (x.out : F) := by ring
            _ = (-((deltaR : F)) + (pRTt : F) * (aLift x : F)) +
                (x.out : F) := by rw [hdelta]
            _ = _ := by ring
        let arg (x : Qt) : F :=
          -((p : F) ^ J * (x.out : F) / (p : F) ^ (1 + t))
        have hargDiff (x : Qt) :
            arg (τ x) - (arg x + (lambdaR : F) / (p : F)) =
              -((pRJm1 * aLift x : S.R) : F) := by
          calc
            _ = (p : F) ^ J * (deltaR : F) / (p : F) ^ (1 + t) -
                (p : F) ^ J * (pRTt : F) * (aLift x : F) /
                  (p : F) ^ (1 + t) - (lambdaR : F) / (p : F) := by
              dsimp [arg]
              rw [hdeltaPoint x]
              field_simp [hpne]
              ring
            _ = (lambdaR : F) / (p : F) -
                (p : F) ^ (J - 1) * (aLift x : F) -
                  (lambdaR : F) / (p : F) := by
              rw [hscaleDelta, hscaleErrorMul]
            _ = -((pRJm1 * aLift x : S.R) : F) := by
              rw [hpRJm1]
              simp
        have hargVal (x : Qt) :
            HeightOneSpectrum.valuation F v
              (arg (τ x) - (arg x + (lambdaR : F) / (p : F))) ≤ 1 := by
          rw [hargDiff x]
          exact (-(pRJm1 * aLift x)).property v hv
        have hphaseTrans (x : Qt) :
            A.ψ v (algebraMap F (v.adicCompletion F) (arg (τ x))) =
              c * A.ψ v (algebraMap F (v.adicCompletion F) (arg x)) := by
          calc
            _ = A.ψ v (algebraMap F (v.adicCompletion F)
                (arg x + (lambdaR : F) / (p : F))) :=
              poissonAux_euler_addchar_congr_integral A v (arg (τ x))
                (arg x + (lambdaR : F) / (p : F)) (hargVal x)
            _ = A.ψ v (algebraMap F (v.adicCompletion F) (arg x)) *
                A.ψ v (algebraMap F (v.adicCompletion F)
                  ((lambdaR : F) / (p : F))) := by
              rw [← (A.ψ v).map_add_eq_mul]
              simp
            _ = _ := by rw [hψevalLambda]; dsimp [c]; ring
        let g : Qt → ℂ := fun x =>
          chiPow D v (x.out : F) ((t : ℤ) - 1) *
            A.ψ v (algebraMap F (v.adicCompletion F) (arg x))
        have htrans (x : Qt) : g (τ x) = c * g x := by
          have hchi := poissonAux_euler_chiPow_residue_congr D S v
            (x.out : F) ((τ x).out : F) ((t : ℤ) - 1) (hresτ x).symm
          dsimp [g]
          rw [hchi, hphaseTrans]
          ring
        have hsumShift : (∑ x : Qt, g x) = ∑ x : Qt, g (τ x) := by
          exact Fintype.sum_equiv τ.symm _ _ (by intro x; simp)
        have hsumMul : (∑ x : Qt, g (τ x)) = c * ∑ x : Qt, g x := by
          calc
            _ = ∑ x : Qt, c * g x := by
              apply Finset.sum_congr rfl
              intro x hx
              exact htrans x
            _ = _ := by rw [Finset.mul_sum]
        have hsumEq : (∑ x : Qt, g x) = c * ∑ x : Qt, g x :=
          hsumShift.trans hsumMul
        have hsumZero : (∑ x : Qt, g x) = 0 := by
          have hmul : (1 - c) * (∑ x : Qt, g x) = 0 := by
            calc
              _ = (∑ x : Qt, g x) - c * ∑ x : Qt, g x := by ring
              _ = 0 := by rw [← hsumEq]; ring
          have hcnz : 1 - c ≠ 0 := by
            apply sub_ne_zero.mpr
            intro heq
            apply hz
            simpa [c] using heq.symm
          exact (mul_eq_zero.mp hmul).resolve_left hcnz
        have hbaseZero :
            (∑ x : Qt, chiPow D v (x.out : F) ((t : ℤ) - 1) *
              A.ψ v (algebraMap F (v.adicCompletion F) (arg x))) = 0 := by
          simpa [g] using hsumZero
        rw [hCsum, hsumRearrange, hcollapsed, if_neg hcut1]
        rw [hbaseZero]
        simp
  exact hC1

end PoissonSupplementary

end ArtinPrimitiveRoots.A2

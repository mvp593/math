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
theorem poissonLocalCPositiveZero (v : FinPlace F) (hv : v ∉ S.Sf) (J t : ℕ) (ht : 0 < t) :
  localC R v hv t 0 J = (if t - 1 ≤ J then
    (qI v.asIdeal : ℂ) ^ (t - 1) * localT R v t ((primeGen R v : F) ^ (J + 1 - t)) else 0) := by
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
  have houterCond (d : Q0) : ∃ x : S.R,
      (primeGen R v : F) ^ J - (primeGen R v : F) ^ t * (d.out : F) =
        (primeGen R v : F) ^ 0 * (x : F) := by
    refine ⟨pRJ - pRT * d.out, ?_⟩
    rw [hpJ, hpT, pow_zero]
    simp
  have hlocalC0 : localC R v hv t 0 J =
      ∑ᶠ x : Qt, (if t = 0 then 1 else chiPow D v (x.out : F) t) *
        A.ψ v (algebraMap F (v.adicCompletion F)
          (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t * (d₀.out : F)) *
            (x.out : F) / (primeGen R v : F) ^ t))) := by
    unfold localC
    rw [finsum_eq_sum_of_fintype]
    rw [Finset.sum_eq_single_of_mem d₀ (Finset.mem_univ _) (by
      intro d hd hne
      exact False.elim (hne (Subsingleton.elim d d₀)))]
    split
    · simp only [if_pos (by norm_num : (0 : ℕ) = 0), one_mul]
      simp [Qt, It, pi]
    · rename_i hfalse
      exact False.elim (hfalse (houterCond d₀))
  have h0 : localC R v hv t 0 J = (if t - 1 ≤ J then
      (qI v.asIdeal : ℂ) ^ (t - 1) *
        localT R v t ((primeGen R v : F) ^ (J + 1 - t)) else 0) := by
    by_cases hcut : t - 1 ≤ J
    · let m : ℕ := J + 1 - t
      have hm : m + t = J + 1 := by
        dsimp [m]
        omega
      have hm' : t + m = J + 1 := by omega
      obtain ⟨_, _, pRm, hpm, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv m
      have hfrac : (primeGen R v : F) ^ J / (primeGen R v : F) ^ t =
          (primeGen R v : F) ^ m / (primeGen R v : F) := by
        have hpne : (primeGen R v : F) ≠ 0 := Units.ne_zero _
        field_simp [hpne]
        rw [← pow_succ, ← pow_add, hm']
      have hbase (x : Qt) :
          -((primeGen R v : F) ^ J * (x.out : F) /
            (primeGen R v : F) ^ t) =
          -((pRm : F) * (x.out : F) / (primeGen R v : F)) := by
        have hmul : (primeGen R v : F) ^ J * (x.out : F) /
            (primeGen R v : F) ^ t =
            ((primeGen R v : F) ^ J / (primeGen R v : F) ^ t) * (x.out : F) := by
          ring
        rw [hmul, hfrac, hpm]
        ring
      have harg (x : Qt) :
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
                (d₀.out : F)) * (x.out : F) /
              (primeGen R v : F) ^ t))) =
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((pRm : F) * (x.out : F) / (primeGen R v : F)))) := by
        have hpne : (primeGen R v : F) ≠ 0 := Units.ne_zero _
        let a := -(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
          (d₀.out : F)) * (x.out : F) / (primeGen R v : F) ^ t)
        let b := -((primeGen R v : F) ^ J * (x.out : F) /
          (primeGen R v : F) ^ t)
        have hab : a - b = (d₀.out * x.out : S.R) := by
          dsimp [a, b]
          field_simp [hpne]
          ring
        have habVal : HeightOneSpectrum.valuation F v (a - b) ≤ 1 := by
          rw [hab]
          exact (d₀.out * x.out).property v hv
        calc
          A.ψ v (algebraMap F (v.adicCompletion F) a) =
              A.ψ v (algebraMap F (v.adicCompletion F) b) :=
            poissonAux_euler_addchar_congr_integral A v a b habVal
          _ = A.ψ v (algebraMap F (v.adicCompletion F)
                (-((pRm : F) * (x.out : F) / (primeGen R v : F)))) := by
            rw [← hbase x]
      let g : Qt → ℂ := fun x =>
        chiPow D v (x.out : F) t * A.ψ v (algebraMap F (v.adicCompletion F)
          (-((pRm : F) * (x.out : F) / (primeGen R v : F))))
      have hCsum : localC R v hv t 0 J = ∑ x : Qt, g x := by
        rw [hlocalC0, finsum_eq_sum_of_fintype]
        apply Finset.sum_congr rfl
        intro x hx
        change (if t = 0 then 1 else chiPow D v (x.out : F) t) *
            A.ψ v (algebraMap F (v.adicCompletion F)
              (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
                  (d₀.out : F)) * (x.out : F) /
                (primeGen R v : F) ^ t))) = g x
        rw [if_neg (Nat.ne_of_gt ht), harg x]
      have hconst (x y : Qt) (hxy : rho x = rho y) : g x = g y := by
        have hres : residue v (x.out : F) = residue v (y.out : F) := by
          rw [← hresReduce x, hxy, hresReduce y]
        simpa [g] using poissonAux_euler_localFactor_residue_congr R v hv pRm x.out y.out t hres
      let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun z =>
        ⟨algebraMap (𝓞 F) F z.out, fun w hw => w.valuation_le_one z.out⟩
      have hresLift (z : 𝓞 F ⧸ v.asIdeal) :
          residue v ((liftResidue z : S.R) : F) = z := by
        change residue v (algebraMap (𝓞 F) F z.out) = z
        calc
          _ = Ideal.Quotient.mk v.asIdeal z.out :=
            (a2_bridge_SYMBOL D S).residue_algebraMap v z.out
          _ = z := Ideal.Quotient.mk_out z
      have hresEqLift (z : 𝓞 F ⧸ v.asIdeal) :
          resEq (Ideal.Quotient.mk
            (Ideal.span {R.exterior.genR pi}) (liftResidue z)) = z := by
        rw [hresEqMk, hresLift]
      let G : (𝓞 F ⧸ v.asIdeal) → ℂ := fun z =>
        chiPow D v ((liftResidue z : S.R) : F) t *
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((pRm : F) * ((liftResidue z : S.R) : F) /
              (primeGen R v : F))))
      have hfiberSum : ∑ x : Qt, g x =
          ∑ b : Q1,
            (Fintype.card {x : Qt // rho x = b} : ℂ) *
              g (Classical.choose (hrho b)) := by
        calc
          _ = ∑ b : Q1,
                Fintype.card {x : Qt // rho x = b} •
                  g (Classical.choose (hrho b)) :=
            poissonAux_euler_sum_fiberwise_const rho hrho g hconst
          _ = _ := by
            apply Finset.sum_congr rfl
            intro b hb
            simp
      have hcardComplex (b : Q1) :
          (Fintype.card {x : Qt // rho x = b} : ℂ) =
            (qI v.asIdeal : ℂ) ^ (t - 1) := by
        rw [hfiber b]
        simp [qI]
      have hpoint (b : Q1) :
          g (Classical.choose (hrho b)) = G (resEq b) := by
        let x : Qt := Classical.choose (hrho b)
        have hx : rho x = b := Classical.choose_spec (hrho b)
        have hres : residue v (x.out : F) =
            residue v ((liftResidue (resEq b) : S.R) : F) := by
          calc
            residue v (x.out : F) = resEq (rho x) := (hresReduce x).symm
            _ = resEq b := by rw [hx]
            _ = residue v ((liftResidue (resEq b) : S.R) : F) :=
              (hresLift (resEq b)).symm
        simpa [g, G, x] using
          poissonAux_euler_localFactor_residue_congr R v hv pRm x.out
            (liftResidue (resEq b)) t hres
      have hreindex :
          ∑ b : Q1, g (Classical.choose (hrho b)) =
            ∑ z : 𝓞 F ⧸ v.asIdeal, G z := by
        exact Fintype.sum_equiv (Equiv.ofBijective resEq hresEqBij)
          _ _ hpoint
      have hfactor :
          ∑ b : Q1,
            (Fintype.card {x : Qt // rho x = b} : ℂ) *
              g (Classical.choose (hrho b)) =
            (qI v.asIdeal : ℂ) ^ (t - 1) *
              ∑ z : 𝓞 F ⧸ v.asIdeal, G z := by
        calc
          _ = ∑ b : Q1,
                (qI v.asIdeal : ℂ) ^ (t - 1) *
                  g (Classical.choose (hrho b)) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hcardComplex]
          _ = (qI v.asIdeal : ℂ) ^ (t - 1) *
                ∑ b : Q1, g (Classical.choose (hrho b)) := by
            rw [Finset.mul_sum]
          _ = _ := by rw [hreindex]
      have hG : ∑ z : 𝓞 F ⧸ v.asIdeal, G z =
          localT R v t (pRm : F) := by
        unfold localT
        rw [a2_bridge_FINITE_CHAR_finsum]
      rw [hCsum, hfiberSum, hfactor, hG]
      rw [if_pos (by omega)]
      rw [← hpm]
    · let gl : Qt → ℂ := fun x =>
        chiPow D v (x.out : F) t *
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((primeGen R v : F) ^ J * (x.out : F) /
              (primeGen R v : F) ^ t)))
      have hphaseBase (x : Qt) :
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
                (d₀.out : F)) * (x.out : F) /
              (primeGen R v : F) ^ t))) =
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((primeGen R v : F) ^ J * (x.out : F) /
              (primeGen R v : F) ^ t))) := by
        have hpne : (primeGen R v : F) ≠ 0 := Units.ne_zero _
        let a := -(((primeGen R v : F) ^ J - (primeGen R v : F) ^ t *
          (d₀.out : F)) * (x.out : F) / (primeGen R v : F) ^ t)
        let b := -((primeGen R v : F) ^ J * (x.out : F) /
          (primeGen R v : F) ^ t)
        have hab : a - b = (d₀.out * x.out : S.R) := by
          dsimp [a, b]
          field_simp [hpne]
          ring
        have habVal : HeightOneSpectrum.valuation F v (a - b) ≤ 1 := by
          rw [hab]
          exact (d₀.out * x.out).property v hv
        exact poissonAux_euler_addchar_congr_integral A v a b habVal
      have hCsumLow : localC R v hv t 0 J = ∑ x : Qt, gl x := by
        rw [hlocalC0, finsum_eq_sum_of_fintype]
        apply Finset.sum_congr rfl
        intro x hx
        rw [if_neg (Nat.ne_of_gt ht), hphaseBase x]
      obtain ⟨hchars, hchiSix, hpsi⟩ :=
        a2_bridge_FINITE_CHAR D S A v hv (primeGen R v) (by
          have h := (bc.gen_spec pi).1
          simpa [pi, primeGen, hv, R.exterior.prime_val] using h)
      obtain ⟨ψ, hψprim, hψeval⟩ := hpsi
      have hψne : ψ ≠ (1 : AddChar (𝓞 F ⧸ v.asIdeal) ℂ) := by
        intro h
        have hshift : ψ.mulShift (1 : 𝓞 F ⧸ v.asIdeal) = 1 := by
          ext z
          simp [AddChar.mulShift_apply, h]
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
            (a2_bridge_SYMBOL D S).residue_algebraMap v a.out
          _ = a := Ideal.Quotient.mk_out a
      let posProdR : S.R := liftResidue 1 * liftResidue z
      have hresPosProd : residue v (posProdR : F) = z := by
        change residue v ((liftResidue 1 : S.R) * (liftResidue z : S.R) : F) = z
        rw [(a2_bridge_SYMBOL D S).residue_mul v
          (liftResidue 1 : F) (liftResidue z : F)
          ((liftResidue 1).property v hv) ((liftResidue z).property v hv),
          hresLift, hresLift]
        simp
      let negProdR : S.R := -posProdR
      have hresZero : residue v (0 : F) = 0 := by
        simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v (0 : 𝓞 F)
      have hresNegProd : residue v (negProdR : F) = -z := by
        have hsum := poissonAux_euler_residue_add_integral v
          (negProdR : F) (posProdR : F)
          ((negProdR).property v hv) ((posProdR).property v hv)
        have hident : (negProdR : F) + (posProdR : F) = 0 := by
          dsimp [negProdR]
          ring
        rw [hident, hresZero, hresPosProd] at hsum
        exact eq_neg_iff_add_eq_zero.mpr hsum.symm
      let lambdaR : S.R := liftResidue (-z)
      have hresLambda : residue v (lambdaR : F) = -z := hresLift (-z)
      have hresNegEq : residue v (negProdR : F) = residue v (lambdaR : F) :=
        hresNegProd.trans hresLambda.symm
      have hnegProdNe : residue v (negProdR : F) ≠ 0 := by
        rw [hresNegProd]
        exact neg_ne_zero.mpr hz0
      have hlambdaNe : residue v (lambdaR : F) ≠ 0 := by
        rw [hresLambda]
        exact neg_ne_zero.mpr hz0
      have hmaskNeg : chiPow D v (negProdR : F) (0 : ℤ) = 1 := by
        simp [chiPow, hnegProdNe]
      have hmaskLambda : chiPow D v (lambdaR : F) (0 : ℤ) = 1 := by
        simp [chiPow, hlambdaNe]
      have hlocalCompare :=
        poissonAux_euler_localFactor_residue_congr R v hv 1 negProdR lambdaR 0 hresNegEq
      have hargPos : -((1 : F) * (negProdR : F) /
          (primeGen R v : F)) = (posProdR : F) / (primeGen R v : F) := by
        dsimp [negProdR]
        ring
      have hargLambda : -((1 : F) * (lambdaR : F) /
          (primeGen R v : F)) = -((lambdaR : F) / (primeGen R v : F)) := by
        ring
      have hψCompare :
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((posProdR : F) / (primeGen R v : F))) =
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((lambdaR : F) / (primeGen R v : F)))) := by
        rw [hmaskNeg, hmaskLambda, one_mul, one_mul] at hlocalCompare
        calc
          _ = A.ψ v (algebraMap F (v.adicCompletion F)
                (-((1 : F) * (negProdR : F) / (primeGen R v : F)))) :=
            congrArg (fun w : F => A.ψ v (algebraMap F (v.adicCompletion F) w))
              hargPos.symm
          _ = A.ψ v (algebraMap F (v.adicCompletion F)
                (-((1 : F) * (lambdaR : F) / (primeGen R v : F)))) := hlocalCompare
          _ = _ := congrArg
            (fun w : F => A.ψ v (algebraMap F (v.adicCompletion F) w)) hargLambda
      have hψevalProd : ψ z =
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((posProdR : F) / (primeGen R v : F))) := by
        simpa [posProdR, liftResidue] using hψeval z (1 : 𝓞 F ⧸ v.asIdeal)
      let c : ℂ := ψ z
      have hψconst :
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-((lambdaR : F) / (primeGen R v : F)))) = c := by
        exact (hψevalProd.trans hψCompare).symm
      let r : ℕ := t - 1 - J
      have hr : 0 < r := by
        dsimp [r]
        omega
      have hJr : J + r + 1 = t := by
        dsimp [r]
        omega
      obtain ⟨_, _, pRr, hpRr, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv r
      obtain ⟨_, _, pRprev, hpRprev, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv (r - 1)
      obtain ⟨_, c1, pR1, hpR1, hpR1gen⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv 1
      have hpPowMul : (primeGen R v : F) ^ r =
          (primeGen R v : F) ^ 1 * (primeGen R v : F) ^ (r - 1) := by
        have hr' : 1 + (r - 1) = r := by omega
        calc
          _ = (primeGen R v : F) ^ (1 + (r - 1)) :=
            congrArg (fun n : ℕ => (primeGen R v : F) ^ n) hr'.symm
          _ = _ := by rw [pow_add]
      have hprev : pRr = pR1 * pRprev := by
        apply Subtype.ext
        calc
          (pRr : F) = (primeGen R v : F) ^ r := hpRr.symm
          _ = (primeGen R v : F) ^ 1 * (primeGen R v : F) ^ (r - 1) := hpPowMul
          _ = (pR1 : F) * (pRprev : F) := by rw [← hpR1, ← hpRprev]
      have hpGen : S.IsGen (primeGen R v : F) v.asIdeal := by
        have h := (bc.gen_spec pi).1
        simpa [pi, primeGen, hv, R.exterior.prime_val] using h
      have hpR1Gen : S.IsGen (pR1 : F) v.asIdeal := by
        rw [← hpR1, pow_one]
        exact hpGen
      have hpiGen : S.IsGen (R.exterior.genR pi : F) v.asIdeal := by
        rw [R.exterior.genR_val pi]
        have h := (bc.gen_spec pi).1
        simpa [pi, R.exterior.prime_val] using h
      have hspan1 : Ideal.span ({pR1} : Set S.R) =
          Ideal.span {R.exterior.genR pi} :=
        poissonAux_euler_span_singleton_eq_of_generators v hv v.asIdeal pR1
          (R.exterior.genR pi) hpR1Gen hpiGen
      have hspanT : Ideal.span ({pRT} : Set S.R) =
          Ideal.span {R.exterior.genR It} := by
        rw [hpTgen]
        exact Ideal.span_singleton_mul_left_unit cT.isUnit
          (R.exterior.genR It)
      let zR : S.R := pRr * lambdaR
      have hzMem : zR ∈ Ideal.span ({pR1} : Set S.R) := by
        apply Ideal.mem_span_singleton.mpr
        refine ⟨pRprev * lambdaR, ?_⟩
        dsimp [zR]
        rw [hprev]
        ring
      let δ : Qt := Ideal.Quotient.mk
        (Ideal.span {R.exterior.genR It}) zR
      have hredδ : rho δ = 0 := by
        change rho (Ideal.Quotient.mk
          (Ideal.span {R.exterior.genR It}) zR) = 0
        rw [hrhoMk]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [← hspan1]
        exact hzMem
      let τ : Qt ≃ Qt := {
        toFun := fun x => x + δ
        invFun := fun x => x - δ
        left_inv := by intro x; simp
        right_inv := by intro x; simp }
      have hredτ (x : Qt) : rho (τ x) = rho x := by
        change rho (x + δ) = rho x
        calc
          rho (x + δ) = rho x + rho δ := rho.map_add x δ
          _ = rho x := by rw [hredδ]; simp
      have hresτ (x : Qt) :
          residue v ((τ x).out : F) = residue v (x.out : F) := by
        calc
          residue v ((τ x).out : F) = resEq (rho (τ x)) :=
            (hresReduce (τ x)).symm
          _ = resEq (rho x) := by rw [hredτ]
          _ = residue v (x.out : F) := hresReduce x
      have hquotτ (x : Qt) :
          Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) (τ x).out =
            Ideal.Quotient.mk (Ideal.span {R.exterior.genR It})
              (x.out + zR) := by
        calc
          _ = τ x := Ideal.Quotient.mk_out (τ x)
          _ = x + δ := rfl
          _ = Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) x.out +
                Ideal.Quotient.mk (Ideal.span {R.exterior.genR It}) zR := by
            rw [Ideal.Quotient.mk_out x]
          _ = _ := by simp [δ]
      have hmemT (x : Qt) :
          (τ x).out - (x.out + zR) ∈ Ideal.span ({pRT} : Set S.R) := by
        have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (τ x).out (x.out + zR)).mp (hquotτ x)
        exact hspanT.symm ▸ hm
      let aLift (x : Qt) : S.R :=
        Classical.choose (Ideal.mem_span_singleton.mp (hmemT x))
      have haLift (x : Qt) :
          (τ x).out - (x.out + zR) = pRT * aLift x :=
        Classical.choose_spec (Ideal.mem_span_singleton.mp (hmemT x))
      have hdelta (x : Qt) :
          ((τ x).out : F) - (x.out : F) =
            (zR : F) + (pRT : F) * (aLift x : F) := by
        have haF := congrArg (fun y : S.R => (y : F)) (haLift x)
        change ((τ x).out : F) - ((x.out : F) + (zR : F)) =
          (pRT : F) * (aLift x : F) at haF
        calc
          ((τ x).out : F) - (x.out : F) =
              (((τ x).out : F) - ((x.out : F) + (zR : F))) + (zR : F) := by ring
          _ = (pRT : F) * (aLift x : F) + (zR : F) := by rw [haF]
          _ = (zR : F) + (pRT : F) * (aLift x : F) := by ring
      have hpne : (primeGen R v : F) ≠ 0 := Units.ne_zero _
      have hratio : (primeGen R v : F) ^ J *
          (primeGen R v : F) ^ r / (primeGen R v : F) ^ t =
            1 / (primeGen R v : F) := by
        calc
          _ = (primeGen R v : F) ^ (J + r) /
                (primeGen R v : F) ^ t := by rw [← pow_add]
          _ = 1 / (primeGen R v : F) := by
            field_simp [hpne]
            rw [← pow_succ, hJr]
      have hscale : (primeGen R v : F) ^ J * (zR : F) /
          (primeGen R v : F) ^ t = (lambdaR : F) /
            (primeGen R v : F) := by
        calc
          _ = ((primeGen R v : F) ^ J * (primeGen R v : F) ^ r /
                (primeGen R v : F) ^ t) * (lambdaR : F) := by
            dsimp [zR]
            rw [← hpRr]
            ring
          _ = (1 / (primeGen R v : F)) * (lambdaR : F) := by rw [hratio]
          _ = _ := by ring
      let arg (x : Qt) : F :=
        -((primeGen R v : F) ^ J * (x.out : F) /
          (primeGen R v : F) ^ t)
      let cArg : F := -((lambdaR : F) / (primeGen R v : F))
      have hargDiff (x : Qt) :
          arg (τ x) - (arg x + cArg) =
            -((primeGen R v : F) ^ J * (aLift x : F)) := by
        have haF := congrArg (fun y : S.R => (y : F)) (haLift x)
        change ((τ x).out : F) - ((x.out : F) + (zR : F)) =
          (pRT : F) * (aLift x : F) at haF
        have hfirst : arg (τ x) - (arg x + cArg) =
            -((primeGen R v : F) ^ J * (zR : F) /
                (primeGen R v : F) ^ t) -
              (primeGen R v : F) ^ J * (aLift x : F) +
                (lambdaR : F) / (primeGen R v : F) := by
          dsimp [arg, cArg]
          calc
            _ = -((primeGen R v : F) ^ J *
                  (((τ x).out : F) - (x.out : F)) /
                  (primeGen R v : F) ^ t) +
                (lambdaR : F) / (primeGen R v : F) := by ring
            _ = _ := by
              rw [hdelta x, ← hpT]
              field_simp [hpne]
              ring
        rw [hfirst, hscale, hpJ]
        ring
      have hphaseTrans (x : Qt) :
          A.ψ v (algebraMap F (v.adicCompletion F) (arg (τ x))) =
            c * A.ψ v (algebraMap F (v.adicCompletion F) (arg x)) := by
        have hval : HeightOneSpectrum.valuation F v
            (arg (τ x) - (arg x + cArg)) ≤ 1 := by
          rw [hargDiff x, hpJ]
          exact (-(pRJ * aLift x)).property v hv
        calc
          _ = A.ψ v (algebraMap F (v.adicCompletion F)
                (arg x + cArg)) :=
            poissonAux_euler_addchar_congr_integral A v (arg (τ x)) (arg x + cArg) hval
          _ = A.ψ v (algebraMap F (v.adicCompletion F) (arg x)) *
                A.ψ v (algebraMap F (v.adicCompletion F) cArg) := by
            rw [← (A.ψ v).map_add_eq_mul]
            simp
          _ = c * A.ψ v (algebraMap F (v.adicCompletion F) (arg x)) := by
            rw [show cArg = -((lambdaR : F) / (primeGen R v : F)) by rfl,
              hψconst]
            ring
      have htrans (x : Qt) : gl (τ x) = c * gl x := by
        have hchi := poissonAux_euler_chiPow_residue_congr D S v
          (x.out : F) ((τ x).out : F) (t : ℤ) (hresτ x).symm
        dsimp [gl]
        rw [hchi, hphaseTrans]
        ring
      have hsumShift : (∑ x : Qt, gl x) = ∑ x : Qt, gl (τ x) := by
        exact Fintype.sum_equiv τ.symm _ _ (by intro x; simp)
      have hsumMul : (∑ x : Qt, gl (τ x)) =
          c * ∑ x : Qt, gl x := by
        calc
          _ = ∑ x : Qt, c * gl x := by
            apply Finset.sum_congr rfl
            intro x hx
            exact htrans x
          _ = _ := by rw [Finset.mul_sum]
      have hsumEq : (∑ x : Qt, gl x) = c * ∑ x : Qt, gl x :=
        hsumShift.trans hsumMul
      have hsumZero : (∑ x : Qt, gl x) = 0 := by
        have hmul : (1 - c) * (∑ x : Qt, gl x) = 0 := by
          calc
            _ = (∑ x : Qt, gl x) - c * ∑ x : Qt, gl x := by ring
            _ = 0 := by rw [← hsumEq]; ring
        have hcnz : 1 - c ≠ 0 := by
          apply sub_ne_zero.mpr
          intro heq
          apply hz
          simpa [c] using heq.symm
        exact (mul_eq_zero.mp hmul).resolve_left hcnz
      rw [hCsumLow]
      rw [if_neg hcut]
      exact hsumZero
  exact h0

end PoissonSupplementary

end ArtinPrimitiveRoots.A2

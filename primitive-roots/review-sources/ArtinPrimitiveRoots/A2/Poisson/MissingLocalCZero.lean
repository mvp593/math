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
theorem poissonLocalCZero : ∀ v (hv : v ∉ S.Sf) (J : ℕ),
  localC R v hv 0 0 J = 1 ∧
  (∀ k : ℕ, 0 < k → localC R v hv 0 k J = if J = 0 then 1 else 0) := by
  intro v hv J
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
  have hcase00 : localC R v hv 0 0 J = 1 := by
    let d0 : Q0 := 0
    let x0 : Q0 := 0
    have hcondD := hcondition d0
    unfold localC
    rw [finsum_eq_sum_of_fintype]
    rw [Finset.sum_eq_single_of_mem d0 (Finset.mem_univ _) (by
      intro d hd hne
      exact False.elim (hne (Subsingleton.elim d d0)))]
    split
    · simp only [if_pos (by norm_num : 0 = 0), one_mul]
      rw [finsum_eq_sum_of_fintype]
      rw [Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _) (by
        intro x hx hne
        exact False.elim (hne (Subsingleton.elim x x0)))]
      simpa using hphase d0 x0
    · rename_i hfalse
      exact False.elim (hfalse hcondD)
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
  refine ⟨hcase00, ?_⟩
  intro k hk
  let Ik := R.exterior.pow pi k
  let Qk := ResidueRing R.exterior Ik
  letI : Fintype Qk := R.exterior.residueFinite Ik
  obtain ⟨_, cK, pRK, hpK, hpKgen⟩ := poissonAux_euler_prime_power_quotient_generator R v hv k
  let gK := R.exterior.genR Ik
  have hspanK : Ideal.span ({pRK} : Set S.R) = Ideal.span {gK} := by
    rw [hpKgen]
    exact Ideal.span_singleton_mul_left_unit cK.isUnit gK
  let d0 : Qk := Ideal.Quotient.mk (Ideal.span {gK}) pRJ
  have hdivMem (d : Qk) :
      (∃ x : S.R, (pRJ : F) - (d.out : F) = (p : F) ^ k * (x : F)) ↔
        (pRJ - d.out) ∈ Ideal.span {gK} := by
    have h := poissonAux_euler_power_divisibility_iff p k pRK hpK (pRJ - d.out)
    rw [hspanK] at h
    exact h
  have hcondition (d : Qk) :
      (∃ x : S.R, (p : F) ^ J - (d.out : F) = (p : F) ^ k * (x : F)) ↔ d = d0 := by
    have hmem : (∃ x : S.R, (p : F) ^ J - (d.out : F) =
        (p : F) ^ k * (x : F)) ↔ (pRJ - d.out) ∈ Ideal.span {gK} := by
      constructor
      · rintro ⟨x, hx⟩
        apply hdivMem d |>.mp
        exact ⟨x, by rw [← hpJ]; exact hx⟩
      · intro hm
        rcases (hdivMem d).mpr hm with ⟨x, hx⟩
        exact ⟨x, by rw [hpJ]; exact hx⟩
    have hquot : (pRJ - d.out) ∈ Ideal.span {gK} ↔ d = d0 := by
      constructor
      · intro hm
        have hmk : Ideal.Quotient.mk (Ideal.span {gK}) pRJ =
            Ideal.Quotient.mk (Ideal.span {gK}) d.out :=
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem pRJ d.out).2 hm
        calc
          d = Ideal.Quotient.mk (Ideal.span {gK}) d.out := (Ideal.Quotient.mk_out d).symm
          _ = Ideal.Quotient.mk (Ideal.span {gK}) pRJ := hmk.symm
          _ = d0 := rfl
      · intro hd
        have hmk : Ideal.Quotient.mk (Ideal.span {gK}) pRJ =
            Ideal.Quotient.mk (Ideal.span {gK}) d.out := by
          calc
            Ideal.Quotient.mk (Ideal.span {gK}) pRJ = d0 := rfl
            _ = d := hd.symm
            _ = Ideal.Quotient.mk (Ideal.span {gK}) d.out := (Ideal.Quotient.mk_out d).symm
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem pRJ d.out).mp hmk
    exact hmem.trans hquot
  have hconditionLocal (d : Qk) :
      (∃ x : S.R, (p : F) ^ J - (p : F) ^ 0 * (d.out : F) =
        (p : F) ^ k * (x : F)) ↔ d = d0 := by
    simpa [pow_zero] using hcondition d
  have hinner (d : Qk) (hd :
      ∃ x : S.R, (p : F) ^ J - (d.out : F) = (p : F) ^ k * (x : F)) :
      ∑ᶠ x : Q0, (if 0 = 0 then 1 else chiPow D v (x.out : F) 0) *
        A.ψ v (algebraMap F (v.adicCompletion F)
          (-(((p : F) ^ J - (p : F) ^ 0 * (d.out : F)) *
            (x.out : F) / (p : F) ^ (k + 0)))) = 1 := by
    obtain ⟨y, hy⟩ := hd
    let x0 : Q0 := 0
    have hphaseK (x : Q0) : A.ψ v (algebraMap F (v.adicCompletion F)
        (-(((p : F) ^ J - (d.out : F)) * (x.out : F) / (p : F) ^ k))) = 1 := by
      let z : S.R := y * x.out
      have hz : -(((p : F) ^ J - (d.out : F)) * (x.out : F) / (p : F) ^ k) =
          (-(z : S.R) : F) := by
        rw [hy]
        field_simp [pow_ne_zero k (Units.ne_zero p)]
        change -((y : F) * (x.out : F)) = -(z : F)
        simp [z]
      rw [hz]
      exact poissonAux_euler_addchar_one_of_S_R v hv (-z)
    rw [finsum_eq_sum_of_fintype]
    rw [Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _) (by
      intro x hx hne
      exact False.elim (hne (Subsingleton.elim x x0)))]
    have hphaseK0 : A.ψ v (algebraMap F (v.adicCompletion F)
        (-(((p : F) ^ J - (p : F) ^ 0 * (d.out : F)) *
          (x0.out : F) / (p : F) ^ (k + 0)))) = 1 := by
      simpa [pow_zero, Nat.add_zero] using hphaseK x0
    simp only [if_pos (by norm_num : 0 = 0), one_mul]
    rw [hphaseK0]
    simp
  have hcond0 : ∃ x : S.R, (p : F) ^ J - (d0.out : F) =
      (p : F) ^ k * (x : F) := (hcondition d0).2 rfl
  have hcond0Local : ∃ x : S.R, (p : F) ^ J - (p : F) ^ 0 * (d0.out : F) =
      (p : F) ^ k * (x : F) := (hconditionLocal d0).2 rfl
  have hchar : chiPow D v (d0.out : F) k = if J = 0 then 1 else 0 := by
    obtain ⟨y, hy⟩ := hcond0
    have hvalDiff : HeightOneSpectrum.valuation F v
        ((p : F) ^ J - (d0.out : F)) < 1 := by
      have hvalY : HeightOneSpectrum.valuation F v (y : F) ≤ 1 := y.property v hv
      have hmul : HeightOneSpectrum.valuation F v ((p : F) ^ k * (y : F)) < 1 := by
        rw [(v.valuation F).map_mul]
        by_cases hy0 : HeightOneSpectrum.valuation F v (y : F) = 0
        · rw [hy0, mul_zero]
          exact zero_lt_one
        · have hypos : 0 < HeightOneSpectrum.valuation F v (y : F) :=
            lt_of_le_of_ne (zero_le) (Ne.symm hy0)
          calc
            _ < 1 * HeightOneSpectrum.valuation F v (y : F) :=
              mul_lt_mul_of_pos_right (hvalPowLt k hk) hypos
            _ ≤ 1 := by simpa using hvalY
      calc
        HeightOneSpectrum.valuation F v ((p : F) ^ J - (d0.out : F)) =
            HeightOneSpectrum.valuation F v ((p : F) ^ k * (y : F)) := by rw [hy]
        _ < 1 := hmul
    have hresEq := SB.residue_congr v ((p : F) ^ J) (d0.out : F)
      (hvalPowLe J) (d0.out.property v hv) hvalDiff
    by_cases hJ : J = 0
    · subst J
      have hresD : residue v (d0.out : F) = 1 := by
        simpa [hresOne] using hresEq.symm
      have hresD' : residue v (d0.out : F) = residue v (1 : F) := by
        calc
          residue v (d0.out : F) = 1 := hresD
          _ = residue v (1 : F) := hresOne.symm
      have hχD : chi D v (d0.out : F) = 1 := by
        calc
          chi D v (d0.out : F) = chi D v (1 : F) :=
            SB.chi_congr v (d0.out : F) 1 hresD'
          _ = 1 := hchiOne
      have hresDne : residue v (d0.out : F) ≠ 0 := by
        rw [hresD]
        exact one_ne_zero
      have hmask : chiPow D v (d0.out : F) (k : ℤ) = 1 := by
        rw [SB.chiPow_nonzero v (d0.out : F) (k : ℤ) hresDne, hχD]
        simp
      simpa using hmask
    · have hresD : residue v (d0.out : F) = 0 := by
        calc
          residue v (d0.out : F) = residue v ((p : F) ^ J) := hresEq.symm
          _ = 0 := hresPowZero J (Nat.pos_of_ne_zero hJ)
      rw [if_neg hJ]
      exact SB.chiPow_zero v (d0.out : F) (k : ℤ) hresD
  unfold localC
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_eq_single_of_mem d0 (Finset.mem_univ _) (by
    intro d hd hne
    have hnot : ¬ (∃ x : S.R,
        (primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d.out : F) =
          (primeGen R v : F) ^ k * (x : F)) := by
      intro h
      have hsimp : ∃ x : S.R, (p : F) ^ J - (d.out : F) =
          (p : F) ^ k * (x : F) := by simpa [p, pow_zero] using h
      exact hne ((hcondition d).mp hsimp)
    simp only [if_neg hnot])]
  split
  · have hinnerEq : ∑ᶠ x : Q0,
        A.ψ v (algebraMap F (v.adicCompletion F)
            (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d0.out : F)) *
              (x.out : F) / (primeGen R v : F) ^ (k + 0)))) = 1 := by
      simpa [p, pow_zero, Nat.add_zero] using hinner d0 hcond0
    have hchar' : chiPow D v (d0.out : F) k = if J = 0 then 1 else 0 := by
      simpa [p] using hchar
    have hcond0' : ∃ x : S.R, (primeGen R v : F) ^ J -
        (primeGen R v : F) ^ 0 * (d0.out : F) =
          (primeGen R v : F) ^ k * (x : F) := by
      simpa [p] using hcond0Local
    have hmask := hchar'
    simp only [if_neg (Nat.ne_of_gt hk), if_true, one_mul]
    have hinnerEq' :
        (∑ᶠ x : ResidueRing R.exterior (R.exterior.pow (R.exterior.prime v hv) 0),
          A.ψ v (algebraMap F (v.adicCompletion F)
            (-(((primeGen R v : F) ^ J - (primeGen R v : F) ^ 0 * (d0.out : F)) *
              (x.out : F) / (primeGen R v : F) ^ (k + 0))))) = 1 := by
      simpa [Q0, I0, pi] using hinnerEq
    rw [hinnerEq']
    simpa using hmask
  · rename_i hfalse
    have hcond0' : ∃ x : S.R, (primeGen R v : F) ^ J -
        (primeGen R v : F) ^ 0 * (d0.out : F) =
          (primeGen R v : F) ^ k * (x : F) := by simpa [p] using hcond0Local
    exact False.elim (hfalse hcond0')

end PoissonSupplementary

end ArtinPrimitiveRoots.A2

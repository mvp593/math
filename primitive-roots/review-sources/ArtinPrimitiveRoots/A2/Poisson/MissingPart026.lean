import ArtinPrimitiveRoots.A2.Reflection.MissingPrimeNorm
import ArtinPrimitiveRoots.A2.Poisson.MissingPart011
import ArtinPrimitiveRoots.A2.Poisson.MissingPart025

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
/-- po:euler-local-factorization, 05:444-550. Cross-prime exponents cancel modulo six. -/
theorem cross_prime_exponent_cancel (e e' l l' : ℕ) :
    6 ∣ 2 * (e + 3 * l) * (e' + 3 * l') + 4 * e * e' := by
  refine ⟨e * e' + e * l' + l * e' + 3 * l * l', ?_⟩
  ring

/-- po:euler-local-factorization, 05:444–550. Product convergence uses HasProd, never finprod. -/
/- The local gamma estimate is the triangle bound after the normalized Gauss-sum definition. -/
theorem poissonAux_euler_gamma_prime_norm_le (v : FinPlace F) (hv : v ∉ S.Sf) :
    ‖gamma D S A 2 v.asIdeal (primeGen R v : F)‖ ≤ qI v.asIdeal ^ (1 / 2 : ℝ) := by
  classical
  let I := R.exterior.prime v hv
  let a : Fˣ := primeGen R v
  have hgen : S.IsGen (a : F) I.1 := by
    have h := (bc.gen_spec I).1
    simpa [a, I, primeGen, hv, R.exterior.prime_val] using h
  have hIne : I.1 ≠ ⊥ := by
    simpa only [Ideal.zero_eq_bot] using I.2.1
  have hqNat : 0 < Ideal.absNorm I.1 :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr hIne⟩
  let Q := 𝓞 F ⧸ I.1
  letI : Finite Q := (Ideal.absNorm_ne_zero_iff I.1).mp hqNat.ne'
  letI : Fintype Q := Fintype.ofFinite _
  have hcard : Fintype.card Q = Ideal.absNorm I.1 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let g : Q → ℂ := fun x =>
    chiIdealPow D I.1 (algebraMap (𝓞 F) F x.out) 2 *
      S.e A (S.diag (algebraMap (𝓞 F) F x.out / (a : F)))
  have hg (x : Q) : ‖g x‖ ≤ 1 := by
    dsimp [g]
    have hχ := poissonAux_po_chiIdealPow_norm_le_one D I.1
      (algebraMap (𝓞 F) F x.out) 2
    let xR : S.R := ⟨algebraMap (𝓞 F) F x.out, fun w hw => w.valuation_le_one x.out⟩
    have he := poissonAux_po_e_residue_norm_one I a hgen xR R
    have he' : ‖S.e A (S.diag (algebraMap (𝓞 F) F x.out / (a : F)))‖ = 1 := by
      simpa [xR] using he
    calc
      _ ≤ ‖chiIdealPow D I.1 (algebraMap (𝓞 F) F x.out) 2‖ *
          ‖S.e A (S.diag (algebraMap (𝓞 F) F x.out / (a : F)))‖ := norm_mul_le _ _
      _ ≤ 1 := by rw [he']; simpa using hχ
  have hsum : ‖∑ᶠ x : Q, g x‖ ≤ qI I.1 := by
    calc
      _ = ‖∑ x : Q, g x‖ := by rw [finsum_eq_sum_of_fintype]
      _ ≤ ∑ x : Q, ‖g x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Q, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg x
      _ = (Fintype.card Q : ℝ) := by simp
      _ = qI I.1 := by rw [hcard]; simp [qI]
  have hqpos : 0 < qI I.1 := by
    dsimp [qI]
    exact_mod_cast hqNat
  have hqReal : 0 < (Ideal.absNorm I.1 : ℝ) := by exact_mod_cast hqNat
  have hscale : 0 ≤ (Ideal.absNorm I.1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum' : ‖∑ᶠ x : Q, g x‖ ≤ (Ideal.absNorm I.1 : ℝ) := by
    simpa [qI] using hsum
  have hnormGamma' : ‖gamma D S A 2 I.1 (a : F)‖ ≤
      (Ideal.absNorm I.1 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [gamma, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale]
    calc
      (Ideal.absNorm I.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖∑ᶠ x : 𝓞 F ⧸ I.1,
            chiIdealPow D I.1 (algebraMap (𝓞 F) F x.out) 2 *
              S.e A (S.diag (algebraMap (𝓞 F) F x.out / (a : F)))‖ ≤
        (Ideal.absNorm I.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Ideal.absNorm I.1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum' (Real.rpow_nonneg hqReal.le _)
      _ = (Ideal.absNorm I.1 : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          _ = (Ideal.absNorm I.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Ideal.absNorm I.1 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Ideal.absNorm I.1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) :=
            (Real.rpow_add hqReal _ _).symm
          _ = _ := by congr 1 <;> ring
  have hnormGamma : ‖gamma D S A 2 I.1 (a : F)‖ ≤ qI I.1 ^ (1 / 2 : ℝ) := by
    simpa [qI] using hnormGamma'
  simpa [I, a, primeGen, hv, R.exterior.prime_val] using hnormGamma

theorem poissonAux_euler_hecke_prime_norm_le
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) :
    ‖ϑ.primeValue v‖ ≤ 1 := by
  classical
  unfold HeckeChar.primeValue
  split_ifs with h
  · have hunit := ReflectionSetup.vartheta_unitary R0
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) )
    exact le_of_eq (by simpa [HeckeChar.loc] using hunit)
  · simp

theorem poissonAux_euler_chi_zpow_norm_le_one (v : FinPlace F) (x : F) (n : ℤ) :
    ‖chi D v x ^ n‖ ≤ 1 := by
  by_cases hx : residue v x = 0
  · cases n with
    | ofNat k => by_cases hk : k = 0 <;> simp [chi, hx, hk]
    | negSucc k => simp [chi, hx]
  · simpa [norm_zpow, poissonAux_po_chi_norm_one D v x hx]

theorem poissonAux_euler_localC_norm_le (v : FinPlace F) (hv : v ∉ S.Sf)
    (t k J : ℕ) :
    ‖localC R v hv t k J‖ ≤ qI v.asIdeal ^ ((t + k : ℕ) : ℝ) := by
  have hq : 1 < qI v.asIdeal := qI_prime_gt_one v
  by_cases ht : t = 0
  · subst t
    by_cases hk : k = 0
    · subst k
      rw [(po_C_local_values R v hv J).1]
      simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hC := (po_C_local_values R v hv J).2.1 k hkpos
      rw [hC]
      by_cases hJ : J = 0
      · have hpow : (1 : ℝ) ≤ qI v.asIdeal ^ k :=
          one_le_pow₀ hq.le
        simpa [hJ, Real.rpow_natCast] using hpow
      · have hnonneg : 0 ≤ qI v.asIdeal ^ k :=
          pow_nonneg (by positivity) k
        simpa [hJ, Real.rpow_natCast] using hnonneg
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    have hCT := (po_C_local_values R v hv J).2.2 t htpos
    by_cases hk0 : k = 0
    · subst k
      simpa [Real.rpow_natCast] using hCT.2.2.2.1
    · by_cases hk1 : k = 1
      · subst k
        have hexp : (t : ℝ) + 1 / 2 ≤ ((t + 1 : ℕ) : ℝ) := by
          have htCast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by norm_cast
          rw [htCast]
          linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le hq.le hexp
        exact (hCT.2.2.2.2).trans (by simpa [Real.rpow_natCast] using hpow)
      · have hkge : 2 ≤ k := by omega
        rw [hCT.2.2.1 k hkge]
        simp only [norm_zero]
        exact Real.rpow_nonneg (by positivity) _

theorem poissonAux_euler_localEulerTerm_norm_le (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ξ w z : ℂ) (hreg : initialRegion ξ w z)
    (i : Fin 2 × ℕ × ℕ × ℕ) :
    ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
      qI v.asIdeal ^ (-((i.2.1 + i.2.2.1 + i.2.2.2 : ℕ) : ℝ)) := by
  classical
  let e : ℕ := i.1.1
  let l : ℕ := i.2.1
  let k : ℕ := i.2.2.1
  let m : ℕ := i.2.2.2
  let j : ℕ := frequencyValuation η U u v
  let t : ℕ := e + 3 * l
  let E : ℂ := -(e : ℂ) * (1 / 2 + ξ) - (l : ℂ) * (1 + 3 * ξ) -
    (k : ℂ) * w - 6 * (m : ℂ) * z
  change ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e *
      ϑ.primeValue v ^ (e + 3 * l) *
      chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
        ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ)) *
      localC R v hv (e + 3 * l) k (j + 6 * m) *
      (qI v.asIdeal : ℂ) ^ E‖ ≤
    qI v.asIdeal ^ (-((l + k + m : ℕ) : ℝ))
  rcases hreg with ⟨hξ, hw, hz⟩
  have hq : 1 < qI v.asIdeal := qI_prime_gt_one v
  have hqpos : 0 < qI v.asIdeal := lt_trans zero_lt_one hq
  have helt : e < 2 := by dsimp [e]; exact i.1.2
  have hgamma :
      ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e‖ ≤
        qI v.asIdeal ^ ((e : ℝ) / 2) := by
    have hecases : e = 0 ∨ e = 1 := by omega
    rcases hecases with he0 | he1
    · simp [he0]
    · simpa [he1] using poissonAux_euler_gamma_prime_norm_le R v hv
  have htheta : ‖ϑ.primeValue v ^ (e + 3 * l)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (poissonAux_euler_hecke_prime_norm_le R v)
  have hchi := poissonAux_euler_chi_zpow_norm_le_one (D := D) v
    ((U.repr u : F) / (primeGen R v : F) ^ j)
    ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))
  have hC := poissonAux_euler_localC_norm_le R v hv (e + 3 * l) k (j + 6 * m)
  have hpow : ‖(qI v.asIdeal : ℂ) ^ E‖ = qI v.asIdeal ^ E.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hqpos E
  have hEre : E.re =
      -(e : ℝ) * (1 / 2 + ξ.re) - (l : ℝ) * (1 + 3 * ξ.re) -
        (k : ℝ) * w.re - 6 * (m : ℝ) * z.re := by
    simp [E, Complex.mul_re] <;> ring
  have htotal :
      (e : ℝ) / 2 + ((e + 3 * l + k : ℕ) : ℝ) + E.re =
        (e : ℝ) * (1 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
          (k : ℝ) * (1 - w.re) - 6 * (m : ℝ) * z.re := by
    rw [hEre]
    push_cast
    ring
  have hsumCast : ((l + k + m : ℕ) : ℝ) = (l : ℝ) + (k : ℝ) + (m : ℝ) := by
    norm_cast
  have hePart : (e : ℝ) * (1 - ξ.re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) (by linarith)
  have hlPart : (l : ℝ) * (2 - 3 * ξ.re) ≤ -(l : ℝ) := by
    have hc : 2 - 3 * ξ.re ≤ -1 := by linarith
    simpa using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg l)
  have hkPart : (k : ℝ) * (1 - w.re) ≤ -(k : ℝ) := by
    have hc : 1 - w.re ≤ -1 := by linarith
    simpa using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)
  have hmPart : -6 * (m : ℝ) * z.re ≤ -(m : ℝ) := by
    have hc : -6 * z.re ≤ -1 := by linarith
    calc
      -6 * (m : ℝ) * z.re = (m : ℝ) * (-6 * z.re) := by ring
      _ ≤ (m : ℝ) * (-1) := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)
      _ = -(m : ℝ) := by ring
  have htotalLe :
      (e : ℝ) * (1 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
          (k : ℝ) * (1 - w.re) - 6 * (m : ℝ) * z.re ≤
        -((l + k + m : ℕ) : ℝ) := by
    rw [hsumCast]
    linarith
  calc
    _ = ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e‖ *
        ‖ϑ.primeValue v ^ (e + 3 * l)‖ *
        ‖chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
          ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))‖ *
        ‖localC R v hv (e + 3 * l) k (j + 6 * m)‖ *
        ‖(qI v.asIdeal : ℂ) ^ E‖ := by simp only [norm_mul]
    _ ≤ qI v.asIdeal ^ ((e : ℝ) / 2) * 1 * 1 *
        qI v.asIdeal ^ ((e + 3 * l + k : ℕ) : ℝ) *
        qI v.asIdeal ^ E.re := by
      rw [hpow]
      gcongr
    _ = qI v.asIdeal ^
        ((e : ℝ) / 2 + ((e + 3 * l + k : ℕ) : ℝ) + E.re) := by
      simp only [mul_one]
      rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    _ = qI v.asIdeal ^
        ((e : ℝ) * (1 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
          (k : ℝ) * (1 - w.re) - 6 * (m : ℝ) * z.re) := by rw [htotal]
    _ ≤ qI v.asIdeal ^ (-((l + k + m : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq.le htotalLe


end PoissonSupplementary

end ArtinPrimitiveRoots.A2

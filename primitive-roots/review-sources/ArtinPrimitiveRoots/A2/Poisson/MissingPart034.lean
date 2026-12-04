import ArtinPrimitiveRoots.A2.Poisson.MissingPart033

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
theorem poissonAux_po_H_absolute_gamma_norm_one
    (v : FinPlace F) (hv : v ∉ S.Sf) (e : ℤ) (he : e % 6 ≠ 0) :
    ‖gamma D S A e v.asIdeal (primeGen R v : F)‖ = 1 := by
  have hq : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hT := (po_C_local_T_values R v hv e (1 : S.R)).2.1 he
  rw [poissonAux_euler_gamma_localT R v hv e, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  rw [hT, ← Real.rpow_add hq]
  norm_num

theorem poissonAux_po_H_absolute_region_margins (p : Triple)
    (hp : eulerNeighborhood p) :
    2 / 3 < (p 0).re ∧ 0 < (p 1).re ∧ 0 < (p 2).re ∧
    1 / 4000 < (p 0).re + (p 1).re - 1 ∧
    1 + 1 / 4000 < (p 0).re + 6 * (p 2).re ∧
    1 + 1 / 4000 < (p 0).re + (p 1).re ∧
    1 + 1 / 4000 < (p 1).re + 6 * (p 2).re ∧
    1 + 1 / 4000 < 6 * (p 0).re + 6 * (p 2).re - 4 ∧
    1 + 1 / 4000 < (p 0).re + (p 1).re + 6 * (p 2).re - 1 := by
  rcases hp with ⟨hξ, hw, hz⟩ | ⟨hξ, hw, hz⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hξ, hw, hz]

theorem poissonAux_po_H_absolute_positive_term_norm_le
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf) (ξ w z : ℂ)
    (i : Fin 2 × ℕ × ℕ × ℕ)
    (ht : 0 < i.1.1 + 3 * i.2.1) (hk : i.2.2.1 ≤ 1) :
    ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
      qI v.asIdeal ^
        ((i.1.1 : ℝ) * (1 / 2 - ξ.re) +
          (i.2.1 : ℝ) * (2 - 3 * ξ.re) +
          (i.2.2.1 : ℝ) * (1 / 2 - w.re) -
          6 * (i.2.2.2 : ℝ) * z.re) := by
  let e : ℕ := i.1.1
  let l : ℕ := i.2.1
  let k : ℕ := i.2.2.1
  let m : ℕ := i.2.2.2
  let j : ℕ := frequencyValuation η U u v
  let E : ℂ := -(e : ℂ) * (1 / 2 + ξ) - (l : ℂ) * (1 + 3 * ξ) -
    (k : ℂ) * w - 6 * (m : ℂ) * z
  have hqpos : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hgamma : ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e‖ = 1 := by
    rw [norm_pow, poissonAux_po_H_absolute_gamma_norm_one R v hv 2 (by norm_num), one_pow]
  have htheta : ‖ϑ.primeValue v ^ (e + 3 * l)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (poissonAux_euler_hecke_prime_norm_le R v)
  have hchi := poissonAux_euler_chi_zpow_norm_le_one (D := D) v
    ((U.repr u : F) / (primeGen R v : F) ^ j)
    ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))
  have hCT := (po_C_local_values R v hv (j + 6 * m)).2.2 (e + 3 * l) ht
  have hC : ‖localC R v hv (e + 3 * l) k (j + 6 * m)‖ ≤
      qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2) := by
    by_cases hk0 : k = 0
    · simpa [hk0, Real.rpow_natCast] using hCT.2.2.2.1
    · have hk1 : k = 1 := by change i.2.2.1 = 1; omega
      simpa [hk1] using hCT.2.2.2.2
  have hpow : ‖(qI v.asIdeal : ℂ) ^ E‖ = qI v.asIdeal ^ E.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hqpos E
  have hEre : E.re =
      -(e : ℝ) * (1 / 2 + ξ.re) - (l : ℝ) * (1 + 3 * ξ.re) -
        (k : ℝ) * w.re - 6 * (m : ℝ) * z.re := by
    simp [E, Complex.mul_re] <;> ring
  have htotal : ((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 + E.re =
      (e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
        (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re := by
    rw [hEre]
    push_cast
    ring
  change ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e *
      ϑ.primeValue v ^ (e + 3 * l) *
      chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
        ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ)) *
      localC R v hv (e + 3 * l) k (j + 6 * m) *
      (qI v.asIdeal : ℂ) ^ E‖ ≤
    qI v.asIdeal ^ ((e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
      (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re)
  calc
    _ = 1 * ‖ϑ.primeValue v ^ (e + 3 * l)‖ *
        ‖chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
          ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))‖ *
        ‖localC R v hv (e + 3 * l) k (j + 6 * m)‖ *
        qI v.asIdeal ^ E.re := by rw [norm_mul, norm_mul, norm_mul, norm_mul, hgamma, hpow]
    _ ≤ 1 * 1 * 1 *
        qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2) *
        qI v.asIdeal ^ E.re := by gcongr
    _ = qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 + E.re) := by
      simp only [one_mul]
      rw [← Real.rpow_add hqpos]
    _ = _ := by rw [htotal]

theorem poissonAux_po_H_absolute_local_summable
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ξ w z : ℂ) (hξ : 2 / 3 < ξ.re) (hw : 0 < w.re) (hz : 0 < z.re) :
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖localEulerTerm R η U u v hv ξ w z i‖) := by
  let q : ℝ := qI v.asIdeal
  have hq : 1 < q := qI_prime_gt_one v
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hgeom (a : ℝ) (ha : a < 0) :
      Summable (fun n : ℕ => q ^ ((n : ℝ) * a)) := by
    have h := summable_geometric_of_lt_one (Real.rpow_nonneg hqpos.le a)
      (Real.rpow_lt_one_of_one_lt_of_neg hq ha)
    apply h.congr
    intro n
    calc
      (q ^ a) ^ n = q ^ (a * (n : ℝ)) :=
        (Real.rpow_mul_natCast hqpos.le a n).symm
      _ = _ := by congr 1; ring
  let gL : ℕ → ℝ := fun l => q ^ ((l : ℝ) * (2 - 3 * ξ.re))
  let gK : ℕ → ℝ := fun k => q ^ ((k : ℝ) * (-w.re))
  let gM : ℕ → ℝ := fun m => q ^ ((m : ℝ) * (-6 * z.re))
  have hL : Summable gL := hgeom _ (by linarith)
  have hK : Summable gK := hgeom _ (by linarith)
  have hM : Summable gM := hgeom _ (by linarith)
  have hLn (l : ℕ) : 0 ≤ gL l := Real.rpow_nonneg hqpos.le _
  have hKn (k : ℕ) : 0 ≤ gK k := Real.rpow_nonneg hqpos.le _
  have hMn (m : ℕ) : 0 ≤ gM m := Real.rpow_nonneg hqpos.le _
  have hKM : Summable (fun km : ℕ × ℕ => gK km.1 * gM km.2) :=
    hK.mul_of_nonneg hM hKn hMn
  have hLKM : Summable (fun lkm : ℕ × ℕ × ℕ =>
      gL lkm.1 * (gK lkm.2.1 * gM lkm.2.2)) :=
    hL.mul_of_nonneg hKM hLn (fun km => mul_nonneg (hKn km.1) (hMn km.2))
  have hfin : Summable (fun _ : Fin 2 => q ^ (1 / 2 : ℝ)) := Summable.of_finite
  have hmajor : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      q ^ (1 / 2 : ℝ) * (gL i.2.1 * (gK i.2.2.1 * gM i.2.2.2))) :=
    hfin.mul_of_nonneg hLKM (fun _ => Real.rpow_nonneg hqpos.le _)
      (fun lkm => mul_nonneg (hLn lkm.1)
        (mul_nonneg (hKn lkm.2.1) (hMn lkm.2.2)))
  have hterm (i : Fin 2 × ℕ × ℕ × ℕ) :
      ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
        q ^ (1 / 2 + (i.2.1 : ℝ) * (2 - 3 * ξ.re) -
          (i.2.2.1 : ℝ) * w.re - 6 * (i.2.2.2 : ℝ) * z.re) := by
    let e : ℕ := i.1.1
    let l : ℕ := i.2.1
    let k : ℕ := i.2.2.1
    let m : ℕ := i.2.2.2
    let j : ℕ := frequencyValuation η U u v
    change ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
      q ^ (1 / 2 + (l : ℝ) * (2 - 3 * ξ.re) - (k : ℝ) * w.re -
        6 * (m : ℝ) * z.re)
    by_cases ht : e + 3 * l = 0
    · have he : e = 0 := by omega
      have hl : l = 0 := by omega
      have hC : ‖localC R v hv 0 k (j + 6 * m)‖ ≤ 1 := by
        by_cases hk : k = 0
        · simp [hk, (po_C_local_values R v hv (j + 6 * m)).1]
        · rw [(po_C_local_values R v hv (j + 6 * m)).2.1 k
            (Nat.pos_of_ne_zero hk)]
          split_ifs <;> simp
      have hchi := poissonAux_euler_chi_zpow_norm_le_one (D := D) v
        ((U.repr u : F) / (primeGen R v : F) ^ j) (k : ℤ)
      let E : ℂ := -(k : ℂ) * w - 6 * (m : ℂ) * z
      have hpow : ‖(q : ℂ) ^ E‖ = q ^ E.re :=
        Complex.norm_cpow_eq_rpow_re_of_pos hqpos E
      have hEre : E.re = -(k : ℝ) * w.re - 6 * (m : ℝ) * z.re := by
        simp [E, Complex.mul_re] <;> ring
      have hn :
          ‖chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^ (k : ℤ) *
            localC R v hv 0 k (j + 6 * m) * (q : ℂ) ^ E‖ ≤ q ^ E.re := by
        rw [norm_mul, norm_mul, hpow]
        calc
          _ ≤ 1 * 1 * q ^ E.re := by gcongr
          _ = _ := by ring
      rw [hEre] at hn
      have he' : i.1.1 = 0 := he
      have hl' : i.2.1 = 0 := hl
      have hn' : ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
          q ^ (-(k : ℝ) * w.re - 6 * (m : ℝ) * z.re) := by
        simpa [localEulerTerm, he', hl', q, j, k, m, E] using hn
      refine hn'.trans (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
      rw [hl]
      simp
    · have htpos : 0 < e + 3 * l := Nat.pos_of_ne_zero ht
      by_cases hk : k ≤ 1
      · have hs := poissonAux_po_H_absolute_positive_term_norm_le R η U u v hv ξ w z i htpos hk
        have hepart : (e : ℝ) * (1 / 2 - ξ.re) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) (by linarith)
        have hkcast : (k : ℝ) ≤ 1 := by exact_mod_cast hk
        have hexp : (e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
            (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re ≤
            1 / 2 + (l : ℝ) * (2 - 3 * ξ.re) - (k : ℝ) * w.re -
              6 * (m : ℝ) * z.re := by
          nlinarith only [hepart, hkcast]
        exact hs.trans (Real.rpow_le_rpow_of_exponent_le hq.le hexp)
      · have hkge : 2 ≤ k := by omega
        have hCzero := ((po_C_local_values R v hv (j + 6 * m)).2.2
          (e + 3 * l) htpos).2.2.1 k hkge
        have hzero : localEulerTerm R η U u v hv ξ w z i = 0 := by
          simp [localEulerTerm, hCzero, e, l, k, m, j]
        rw [hzero, norm_zero]
        exact Real.rpow_nonneg hqpos.le _
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ hmajor
  intro i
  refine (hterm i).trans_eq ?_
  dsimp [gL, gK, gM]
  rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
  congr 1
  ring


end PoissonSupplementary

end ArtinPrimitiveRoots.A2

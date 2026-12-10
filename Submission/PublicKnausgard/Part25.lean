/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part24
import Lean
section Src_Distinct67_WPB_MertensArith

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.MD

open LowBand.MertensAux (PU KM mertens_prime_aux mem_PU)

def theta (z : ℝ) : ℝ := ∑ q ∈ PU z, Real.log q / q

theorem logdiv_nonneg (q : ℕ) : 0 ≤ Real.log q / (q : ℝ) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · simp [h]
  · have : (1:ℝ) ≤ q := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg this) (by linarith)

theorem logdiv_le_one (q : ℕ) : Real.log q / (q : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with h | h
  · simp [h]
  · have hq : (0:ℝ) < q := by exact_mod_cast h
    rw [div_le_one hq]
    linarith [Real.log_le_sub_one_of_pos hq]

theorem theta_nonneg (z : ℝ) : 0 ≤ theta z := Finset.sum_nonneg fun q _ => logdiv_nonneg q

theorem theta_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * theta (T ^ c)) atTop (nhds c) := by
  have hlog : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hlog.const_mul KM)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have h := mertens_prime_aux (Real.one_le_rpow hT.le hc)
  rw [Real.log_rpow (by linarith) c] at h
  have e : (Real.log T)⁻¹ * theta (T ^ c) - c = (Real.log T)⁻¹ * (theta (T ^ c) - c * Real.log T) := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (inv_pos.mpr hL), mul_comm KM]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr hL).le

theorem un_le_iff {T : ℝ} (hT : 1 < T) {q : ℕ} (hq : q.Prime) (c : ℝ) :
    un T q ≤ c ↔ (q : ℝ) ≤ T ^ c := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [un, div_le_iff₀ hL, Real.le_rpow_iff_log_le hq0 (by linarith)]

theorem un_pos {T : ℝ} (hT : 1 < T) {q : ℕ} (hq : q.Prime) : 0 < un T q := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  exact div_pos (Real.log_pos h1) hL

theorem sum_le_eq {T : ℝ} (hT : 1 < T) {B c : ℝ} (hcB : c ≤ B) :
    ∑ q ∈ PU (T ^ B), Real.log q / q * (if un T q ≤ c then 1 else 0) = theta (T ^ c) := by
  have hT0 : 0 ≤ T := by linarith
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, theta]
  congr 1
  ext q
  rw [Finset.mem_filter, mem_PU (Real.rpow_nonneg hT0 _), mem_PU (Real.rpow_nonneg hT0 _)]
  constructor
  · rintro ⟨⟨hq, -⟩, hu⟩
    exact ⟨hq, (un_le_iff hT hq c).mp hu⟩
  · rintro ⟨hq, hle⟩
    exact ⟨⟨hq, hle.trans (Real.rpow_le_rpow_of_exponent_le hT.le hcB)⟩, (un_le_iff hT hq c).mpr hle⟩

theorem sum_Ioc_eq {T : ℝ} (hT : 1 < T) {a b B : ℝ} (hab : a ≤ b) (hbB : b ≤ B) :
    ∑ q ∈ PU (T ^ B), Real.log q / q * (Set.Ioc a b).indicator 1 (un T q)
      = theta (T ^ b) - theta (T ^ a) := by
  have hind : ∀ x : ℝ, (Set.Ioc a b).indicator (1 : ℝ → ℝ) x
      = (if x ≤ b then 1 else 0) - (if x ≤ a then 1 else 0) := by
    intro x
    simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
    by_cases h1 : x ≤ a
    · have h2 : x ≤ b := h1.trans hab
      simp [h1, h2, not_lt.mpr h1]
    · by_cases h2 : x ≤ b
      · simp [h1, h2, lt_of_not_ge h1]
      · simp [h1, h2]
  simp_rw [hind, mul_sub]
  rw [Finset.sum_sub_distrib, sum_le_eq hT hbB, sum_le_eq hT (hab.trans hbB)]

def boxInd {d : ℕ} (a b : Fin d → ℝ) : (Fin d → ℝ) → ℝ :=
  (Set.univ.pi fun i => Set.Ioc (a i) (b i)).indicator 1

theorem boxInd_apply {d : ℕ} (a b x : Fin d → ℝ) :
    boxInd a b x = ∏ i, (Set.Ioc (a i) (b i)).indicator 1 (x i) := by
  rw [boxInd, ← Finset.coe_univ, Set.indicator_pi_one_apply]

def SF (d : ℕ) (B : ℝ) (F : (Fin d → ℝ) → ℝ) (T : ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ d * ∑ p ∈ Fintype.piFinset (fun _ : Fin d => PU (T ^ B)),
    (∏ i, Real.log (p i) / p i) * F (fun i => un T (p i))

theorem SF_sum {d : ℕ} {B : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → (Fin d → ℝ) → ℝ) (T : ℝ) :
    SF d B (fun x => ∑ k ∈ s, c k * F k x) T = ∑ k ∈ s, c k * SF d B (F k) T := by
  simp only [SF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem SF_neg {d : ℕ} {B : ℝ} (F : (Fin d → ℝ) → ℝ) (T : ℝ) :
    SF d B (fun x => -1 * F x) T = -SF d B F T := by
  simp only [SF, neg_one_mul, mul_neg, Finset.sum_neg_distrib]

theorem SF_mono {d : ℕ} {B T : ℝ} (hT : 1 < T) {F₁ F₂ : (Fin d → ℝ) → ℝ}
    (h : ∀ x : Fin d → ℝ, (∀ i, 0 < x i ∧ x i ≤ B) → F₁ x ≤ F₂ x) : SF d B F₁ T ≤ SF d B F₂ T := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 ≤ T := by linarith
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (pow_nonneg (inv_pos.mpr hL).le _)
  refine mul_le_mul_of_nonneg_left (h _ fun i => ?_) (Finset.prod_nonneg fun i _ => logdiv_nonneg _)
  have hpi := (mem_PU (Real.rpow_nonneg hT0 _)).mp (Fintype.mem_piFinset.mp hp i)
  exact ⟨un_pos hT hpi.1, (un_le_iff hT hpi.1 B).mpr hpi.2⟩

theorem SF_box_tendsto {d : ℕ} {B : ℝ} {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hbB : ∀ i, b i ≤ B) :
    Tendsto (SF d B (boxInd a b)) atTop (nhds (∏ i, (b i - a i))) := by
  have key : ∀ T : ℝ, 1 < T → SF d B (boxInd a b) T
      = ∏ i, ((Real.log T)⁻¹ * theta (T ^ b i) - (Real.log T)⁻¹ * theta (T ^ a i)) := by
    intro T hT
    simp only [SF, boxInd_apply, ← Finset.prod_mul_distrib]
    rw [Finset.sum_prod_piFinset (PU (T ^ B))
      (fun i q => Real.log q / q * (Set.Ioc (a i) (b i)).indicator 1 (un T q))]
    simp_rw [← mul_sub]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.prod_congr rfl fun i _ => sum_Ioc_eq hT (hab i) (hbB i)
  refine Tendsto.congr' ?_ (tendsto_finsetProd _ fun i _ =>
    (theta_tendsto ((ha i).trans (hab i))).sub (theta_tendsto (ha i)))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (key T hT).symm

theorem diag_sum {d : ℕ} (P : Finset ℕ) (f : ℕ → ℝ) (i j : Fin d) (hij : i ≠ j) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin d => P), (if p i = p j then ∏ k, f (p k) else 0)
      = (∑ q ∈ P, f q ^ 2) * (∑ x ∈ P, f x) ^ (d - 2) := by
  classical
  let h : ℕ → Fin d → ℕ → ℝ := fun q k x => if (k = i ∨ k = j) ∧ x ≠ q then 0 else f x
  have h2 : ∀ (p : Fin d → ℕ) (q : ℕ),
      ∏ k, h q k (p k) = if p i = q ∧ p j = q then ∏ k, f (p k) else 0 := by
    intro p q
    split_ifs with hq
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp only [h]
      rw [if_neg]
      rintro ⟨hk | hk, hne⟩ <;> subst hk
      · exact hne hq.1
      · exact hne hq.2
    · by_cases hi : p i = q
      · have hj : p j ≠ q := fun hj => hq ⟨hi, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_pos ⟨Or.inr rfl, hj⟩)
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos ⟨Or.inl rfl, hi⟩)
  have h1 : ∀ p ∈ Fintype.piFinset (fun _ : Fin d => P),
      (if p i = p j then ∏ k, f (p k) else 0) = ∑ q ∈ P, ∏ k, h q k (p k) := by
    intro p hp
    have hpi : p i ∈ P := Fintype.mem_piFinset.mp hp i
    simp_rw [h2]
    by_cases he : p i = p j
    · rw [if_pos he]
      have : ∀ q, (p i = q ∧ p j = q) ↔ p i = q := fun q => ⟨fun h => h.1, fun h => ⟨h, he ▸ h⟩⟩
      simp_rw [this]
      rw [Finset.sum_ite_eq, if_pos hpi]
    · rw [if_neg he]
      exact (Finset.sum_eq_zero fun q _ => if_neg fun hq => he (hq.1.trans hq.2.symm)).symm
  have h3 : ∀ q ∈ P, ∀ k, ∑ x ∈ P, h q k x = if k = i ∨ k = j then f q else ∑ x ∈ P, f x := by
    intro q hq k
    by_cases hk : k = i ∨ k = j
    · simp only [h, hk, true_and, if_true, ite_not]
      rw [Finset.sum_ite_eq', if_pos hq]
    · simp only [h, hk, false_and, if_false]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_prod_piFinset]
  simp_rw [h3 q hq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc : (Finset.univ.filter fun k : Fin d => k = i ∨ k = j) = {i, j} := by
    ext k; simp
  have hc2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun k : Fin d => k = i ∨ k = j)
  rw [hc, Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hc2
  rw [hc, Finset.card_pair hij, show (Finset.univ.filter fun k : Fin d => ¬(k = i ∨ k = j)).card = d - 2 by
    omega]

open Classical in

def nonInjSet (d : ℕ) (B T : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => PU (T ^ B))).filter (fun p => ¬ Function.Injective p)

open Classical in

theorem nonInj_tendsto (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ d * ∑ p ∈ nonInjSet d B T, ∏ i, Real.log (p i) / p i)
      atTop (nhds 0) := by
  unfold nonInjSet
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hsub : Subsingleton (Fin d) := by
      rw [Fin.subsingleton_iff_le_one]; omega
    have : ∀ T : ℝ, (Fintype.piFinset (fun _ : Fin d => PU (T ^ B))).filter
        (fun p => ¬ Function.Injective p) = ∅ := fun T =>
      Finset.filter_false_of_mem fun p _ hp => hp (Function.injective_of_subsingleton p)
    simp only [this, Finset.sum_empty, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  set f : ℕ → ℝ := fun q => Real.log q / q
  set D : Finset (Fin (e + 2) × Fin (e + 2)) := Finset.univ.offDiag

  have hlog : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hth := theta_tendsto hB
  have hlim : Tendsto (fun T : ℝ => (D.card : ℝ) * ((Real.log T)⁻¹ * (((Real.log T)⁻¹ * theta (T ^ B)) *
      ((Real.log T)⁻¹ * theta (T ^ B)) ^ e))) atTop (nhds 0) := by
    simpa using (hlog.mul (hth.mul (hth.pow e))).const_mul (D.card : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    exact mul_nonneg (pow_nonneg (inv_pos.mpr (Real.log_pos hT)).le _)
      (Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun i _ => logdiv_nonneg _)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  set P := PU (T ^ B)
  have hpt : ∀ p ∈ (Fintype.piFinset (fun _ : Fin (e + 2) => P)).filter (fun p => ¬ Function.Injective p),
      ∏ k, f (p k) ≤ ∑ ij ∈ D, (if p ij.1 = p ij.2 then ∏ k, f (p k) else 0) := by
    intro p hp
    have hni := (Finset.mem_filter.mp hp).2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hpij, hij⟩ := hni
    have hmem : (i, j) ∈ D := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    have := Finset.single_le_sum (f := fun ij : Fin (e + 2) × Fin (e + 2) =>
      if p ij.1 = p ij.2 then ∏ k, f (p k) else 0)
      (fun ij _ => by
        split_ifs
        · exact Finset.prod_nonneg fun k _ => logdiv_nonneg _
        · exact le_rfl) hmem
    simpa [hpij] using this
  have hA : ∑ q ∈ P, f q ^ 2 ≤ theta (T ^ B) := by
    refine Finset.sum_le_sum fun q _ => ?_
    have h0 := logdiv_nonneg q
    have h1 := logdiv_le_one q
    show f q ^ 2 ≤ f q
    nlinarith
  have hsum : ∑ p ∈ (Fintype.piFinset (fun _ : Fin (e + 2) => P)).filter (fun p => ¬ Function.Injective p),
      ∏ k, f (p k) ≤ D.card * (theta (T ^ B) * theta (T ^ B) ^ e) := by
    calc _ ≤ ∑ p ∈ (Fintype.piFinset (fun _ : Fin (e + 2) => P)).filter (fun p => ¬ Function.Injective p),
          ∑ ij ∈ D, (if p ij.1 = p ij.2 then ∏ k, f (p k) else 0) := Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin (e + 2) => P),
          ∑ ij ∈ D, (if p ij.1 = p ij.2 then ∏ k, f (p k) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_
        refine Finset.sum_nonneg fun ij _ => ?_
        split_ifs
        · exact Finset.prod_nonneg fun k _ => logdiv_nonneg _
        · exact le_rfl
      _ = ∑ ij ∈ D, (∑ q ∈ P, f q ^ 2) * (∑ x ∈ P, f x) ^ e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [diag_sum P f ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2]
        rfl
      _ ≤ ∑ ij ∈ D, theta (T ^ B) * theta (T ^ B) ^ e := by
        refine Finset.sum_le_sum fun ij _ => ?_
        exact mul_le_mul_of_nonneg_right hA (pow_nonneg (theta_nonneg _) _)
      _ = D.card * (theta (T ^ B) * theta (T ^ B) ^ e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hLi : 0 ≤ (Real.log T)⁻¹ := (inv_pos.mpr hL).le
  calc (Real.log T)⁻¹ ^ (e + 2) * ∑ p ∈ (Fintype.piFinset (fun _ : Fin (e + 2) => P)).filter
        (fun p => ¬ Function.Injective p), ∏ i, Real.log (p i) / p i
      ≤ (Real.log T)⁻¹ ^ (e + 2) * (D.card * (theta (T ^ B) * theta (T ^ B) ^ e)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hLi _)
    _ = (D.card : ℝ) * ((Real.log T)⁻¹ * (((Real.log T)⁻¹ * theta (T ^ B)) *
        ((Real.log T)⁻¹ * theta (T ^ B)) ^ e)) := by
      rw [mul_pow]; ring

end Distinct67.WPB.MD
end
end Src_Distinct67_WPB_MertensArith

section Src_Distinct67_WPB_MertensGrid

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.MD

variable {d : ℕ}

def lo (N : ℕ) (k : Fin d → ℕ) : Fin d → ℝ := fun i => (k i : ℝ) / N

def hi (N : ℕ) (k : Fin d → ℕ) : Fin d → ℝ := fun i => ((k i : ℝ) + 1) / N

def idx (N : ℕ) (x : Fin d → ℝ) : Fin d → ℕ := fun i => ⌈(N : ℝ) * x i⌉₊ - 1

def cells (d B N : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (B * N)

def cU (G : (Fin d → ℝ) → ℝ) (N : ℕ) (k : Fin d → ℕ) : ℝ := sSup (G '' Set.Icc (lo N k) (hi N k))

def UN (G : (Fin d → ℝ) → ℝ) (B N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ cells d B N, cU G N k * boxInd (lo N k) (hi N k) x

theorem lo_nonneg (N : ℕ) (k : Fin d → ℕ) (i : Fin d) : 0 ≤ lo N k i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem lo_le_hi (N : ℕ) (k : Fin d → ℕ) (i : Fin d) : lo N k i ≤ hi N k i :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

theorem hi_le {B N : ℕ} (hN : 0 < N) {k : Fin d → ℕ} (hk : k ∈ cells d B N) (i : Fin d) :
    hi N k i ≤ B := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hki : k i + 1 ≤ B * N := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)
  have : ((k i : ℝ) + 1) ≤ B * N := by exact_mod_cast hki
  simp only [hi]
  rw [div_le_iff₀ hN']
  linarith

theorem mem_box_iff {N : ℕ} (hN : 0 < N) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    x ∈ Set.univ.pi (fun i => Set.Ioc (lo N k i) (hi N k i)) ↔ (∀ i, 0 < x i) ∧ idx N x = k := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  simp only [Set.mem_univ_pi, Set.mem_Ioc, lo, hi]
  constructor
  · intro h
    have hpos : ∀ i, 0 < x i := fun i =>
      lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hN'.le) (h i).1
    refine ⟨hpos, funext fun i => ?_⟩
    have h1 : (k i : ℝ) < N * x i := by
      have := (h i).1
      rw [div_lt_iff₀ hN'] at this
      linarith
    have h2 : (N : ℝ) * x i ≤ k i + 1 := by
      have := (h i).2
      rw [le_div_iff₀ hN'] at this
      linarith
    have hc : ⌈(N:ℝ) * x i⌉₊ = k i + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      exact ⟨h1, h2⟩
    simp only [idx, hc, Nat.add_sub_cancel]
  · rintro ⟨hpos, rfl⟩ i
    have hx : 0 < (N:ℝ) * x i := mul_pos hN' (hpos i)
    have h1 : 1 ≤ ⌈(N:ℝ) * x i⌉₊ := Nat.one_le_ceil_iff.mpr hx
    have hcast : ((⌈(N:ℝ) * x i⌉₊ - 1 : ℕ) : ℝ) = (⌈(N:ℝ) * x i⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    simp only [idx, hcast]
    constructor
    · rw [div_lt_iff₀ hN']
      have := Nat.ceil_lt_add_one hx.le
      linarith
    · rw [le_div_iff₀ hN']
      have := Nat.le_ceil ((N:ℝ) * x i)
      linarith

theorem UN_apply (G : (Fin d → ℝ) → ℝ) (B : ℕ) {N : ℕ} (hN : 0 < N) (x : Fin d → ℝ) :
    UN G B N x = if (∀ i, 0 < x i) ∧ idx N x ∈ cells d B N then cU G N (idx N x) else 0 := by
  classical
  simp only [UN, boxInd, Set.indicator_apply, mem_box_iff hN, Pi.one_apply, mul_ite, mul_one, mul_zero]
  by_cases hpos : ∀ i, 0 < x i
  · simp only [hpos, implies_true, true_and]
    rw [Finset.sum_ite_eq]
  · simp [hpos]

theorem idx_mem_cells {B N : ℕ} (hN : 0 < N) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i ∧ x i ≤ B) :
    idx N x ∈ cells d B N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  simp only [cells, Fintype.mem_piFinset, Finset.mem_range, idx]
  intro i
  have h1 : 1 ≤ ⌈(N:ℝ) * x i⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos hN' (hx i).1)
  have h2 : ⌈(N:ℝ) * x i⌉₊ ≤ B * N := by
    rw [Nat.ceil_le]
    push_cast
    nlinarith [(hx i).2]
  omega

theorem mem_cell_idx {N : ℕ} (hN : 0 < N) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    x ∈ Set.Icc (lo N (idx N x)) (hi N (idx N x)) := by
  have := (mem_box_iff hN (idx N x) x).mpr ⟨hx, rfl⟩
  rw [Set.mem_univ_pi] at this
  exact ⟨fun i => (this i).1.le, fun i => (this i).2⟩

theorem bdd_image {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : ∀ u, |G u| ≤ C) (S : Set (Fin d → ℝ)) :
    BddAbove (G '' S) :=
  ⟨C, by rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (hC y)).2⟩

theorem le_cU {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : ∀ u, |G u| ≤ C) (N : ℕ) (k : Fin d → ℕ) {y : Fin d → ℝ}
    (hy : y ∈ Set.Icc (lo N k) (hi N k)) : G y ≤ cU G N k :=
  le_csSup (bdd_image hC _) (Set.mem_image_of_mem G hy)

theorem cU_le {G : (Fin d → ℝ) → ℝ} (N : ℕ) (k : Fin d → ℕ) {c : ℝ}
    (h : ∀ y ∈ Set.Icc (lo N k) (hi N k), G y ≤ c) : cU G N k ≤ c :=
  csSup_le ((Set.nonempty_Icc.mpr (lo_le_hi N k)).image G) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem abs_cU_le {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : ∀ u, |G u| ≤ C) (N : ℕ) (k : Fin d → ℕ) :
    |cU G N k| ≤ C := by
  rw [abs_le]
  constructor
  · have := le_cU hC N k (Set.left_mem_Icc.mpr (lo_le_hi N k))
    linarith [(abs_le.mp (hC (lo N k))).1]
  · exact cU_le N k fun y _ => (abs_le.mp (hC y)).2

theorem le_UN {G : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : ∀ u, |G u| ≤ C) {B N : ℕ} (hN : 0 < N)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i ∧ x i ≤ B) : G x ≤ UN G B N x := by
  rw [UN_apply G B hN, if_pos ⟨fun i => (hx i).1, idx_mem_cells hN hx⟩]
  exact le_cU hC _ _ (mem_cell_idx hN fun i => (hx i).1)

theorem UN_supp {G : (Fin d → ℝ) → ℝ} {B N : ℕ} (hN : 0 < N) {x : Fin d → ℝ} (h : UN G B N x ≠ 0) :
    ∀ i, 0 < x i ∧ x i ≤ B := by
  rw [UN_apply G B hN] at h
  split_ifs at h with hc
  · intro i
    exact ⟨hc.1 i, ((mem_cell_idx hN hc.1).2 i).trans (hi_le hN hc.2 i)⟩
  · exact absurd rfl h

theorem UN_measurable (G : (Fin d → ℝ) → ℝ) (B N : ℕ) : Measurable (UN G B N) := by
  unfold UN
  refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
  exact measurable_one.indicator (MeasurableSet.univ_pi fun i => measurableSet_Ioc)

theorem integrableOn_boxInd {a b : Fin d → ℝ} {B : ℝ} (ha : ∀ i, 0 ≤ a i) (hbB : ∀ i, b i ≤ B) :
    IntegrableOn (boxInd a b) (Set.Ici 0) := by
  classical
  have hs : MeasurableSet (Set.univ.pi fun i => Set.Ioc (a i) (b i)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioc
  refine integrableOn_Ici_of_bdd (C := 1) (R := B) (measurable_one.indicator hs).aestronglyMeasurable
    (fun x _ => ?_) (fun x hx => ?_)
  · simp only [boxInd, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> simp
  · have hm := Set.mem_of_indicator_ne_zero hx
    rw [Set.mem_univ_pi] at hm
    exact fun i => ⟨(ha i).trans (hm i).1.le, (hm i).2.trans (hbB i)⟩

theorem integral_boxInd {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ∫ x in Set.Ici (0 : Fin d → ℝ), boxInd a b x = ∏ i, (b i - a i) := by
  have hs : MeasurableSet (Set.univ.pi fun i => Set.Ioc (a i) (b i)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioc
  have hsub : (Set.univ.pi fun i => Set.Ioc (a i) (b i)) ∩ Set.Ici 0
      = Set.univ.pi fun i => Set.Ioc (a i) (b i) := by
    refine Set.inter_eq_left.mpr fun x hx => ?_
    rw [Set.mem_univ_pi] at hx
    exact fun i => (ha i).trans (hx i).1.le
  rw [boxInd, integral_indicator_one hs, measureReal_restrict_apply hs, hsub, measureReal_def,
    Real.volume_pi_Ioc_toReal hab]

theorem SF_UN_tendsto (G : (Fin d → ℝ) → ℝ) (B : ℕ) {N : ℕ} (hN : 0 < N) :
    Tendsto (SF d B (UN G B N)) atTop (nhds (∫ x in Set.Ici (0 : Fin d → ℝ), UN G B N x)) := by
  have hint : ∀ k ∈ cells d B N, IntegrableOn (boxInd (lo N k) (hi N k)) (Set.Ici 0) :=
    fun k hk => integrableOn_boxInd (lo_nonneg N k) (hi_le hN hk)
  have e1 : ∫ x in Set.Ici (0 : Fin d → ℝ), UN G B N x
      = ∑ k ∈ cells d B N, cU G N k * ∏ i, (hi N k i - lo N k i) := by
    simp only [UN]
    rw [integral_finsetSum _ fun k hk => (hint k hk).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_boxInd (lo_nonneg N k) (lo_le_hi N k)]
  have e2 : SF d B (UN G B N)
      = fun T => ∑ k ∈ cells d B N, cU G N k * SF d B (boxInd (lo N k) (hi N k)) T := by
    funext T
    exact SF_sum _ _ _ T
  rw [e1, e2]
  exact tendsto_finsetSum _ fun k hk =>
    (SF_box_tendsto (lo_nonneg N k) (lo_le_hi N k) (hi_le hN hk)).const_mul _

theorem UN_tendsto_pt {G : (Fin d → ℝ) → ℝ} (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) {B : ℕ} (hRB : R ≤ B) {C : ℝ} (hC : ∀ u, |G u| ≤ C)
    {x : Fin d → ℝ} (hxc : ContinuousAt G x) (hx0 : ∀ i, x i ≠ 0) :
    Tendsto (fun n : ℕ => UN G B (n + 1) x) atTop (nhds (G x)) := by
  by_cases hin : ∀ i, 0 < x i ∧ x i ≤ B
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp hxc (ε / 2) (half_pos hε)
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hδ
    refine ⟨n0, fun n hn => ?_⟩
    have hN : 0 < n + 1 := Nat.succ_pos n
    rw [UN_apply G B hN, if_pos ⟨fun i => (hin i).1, idx_mem_cells hN hin⟩]
    set k := idx (n + 1) x
    have hxk : x ∈ Set.Icc (lo (n + 1) k) (hi (n + 1) k) := mem_cell_idx hN fun i => (hin i).1
    have h1 : G x ≤ cU G (n + 1) k := le_cU hC _ _ hxk
    have h2 : cU G (n + 1) k ≤ G x + ε / 2 := by
      refine cU_le _ _ fun y hy => ?_
      have hdist : dist y x < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        rw [Real.dist_eq, abs_lt]
        have hw : hi (n + 1) k i - lo (n + 1) k i = 1 / ((n:ℝ) + 1) := by
          simp only [hi, lo]
          push_cast
          ring
        have hmono : 1 / ((n:ℝ) + 1) ≤ 1 / ((n0:ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have := hy.1 i
        have := hy.2 i
        have := hxk.1 i
        have := hxk.2 i
        constructor <;> linarith
      have := hδG hdist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hG0 : G x = 0 := by
      by_contra hne
      apply hin
      obtain ⟨R', hR'⟩ := hG.supp
      intro i
      exact ⟨lt_of_le_of_ne (hR' x hne i).1 (hx0 i).symm, (hR x hne i).trans hRB⟩
    have hU0 : ∀ n : ℕ, UN G B (n + 1) x = 0 := fun n => by
      by_contra hne
      exact hin (UN_supp (Nat.succ_pos n) hne)
    simp only [hU0, hG0]
    exact tendsto_const_nhds

theorem integral_UN_tendsto {G : (Fin d → ℝ) → ℝ} (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) {B : ℕ} (hRB : R ≤ B) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ici (0 : Fin d → ℝ), UN G B (n + 1) x) atTop
      (nhds (∫ x in Set.Ici (0 : Fin d → ℝ), G x)) := by
  classical
  obtain ⟨C, hC⟩ := hG.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hIcc : ∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => (B:ℝ)) ↔ ∀ i, 0 ≤ x i ∧ x i ≤ B :=
    fun x => ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (0 : Fin d → ℝ) (fun _ => (B:ℝ))).indicator fun _ => C)
    (fun n => (UN_measurable G B (n + 1)).aestronglyMeasurable) ?_ ?_ ?_
  · refine integrableOn_Ici_of_bdd (C := C) (R := B)
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (fun x _ => ?_) (fun x hx => ?_)
    · simp only [Set.indicator_apply]
      split_ifs <;> simp [abs_of_nonneg hC0, hC0]
    · exact (hIcc x).mp (Set.mem_of_indicator_ne_zero hx)
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    by_cases h : UN G B (n + 1) x = 0
    · rw [h, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0) x
    · have hx := UN_supp (Nat.succ_pos n) h
      rw [Set.indicator_of_mem ((hIcc x).mpr fun i => ⟨(hx i).1.le, (hx i).2⟩),
        UN_apply G B (Nat.succ_pos n)]
      split_ifs
      · exact abs_cU_le hC _ _
      · simp [hC0]
  · have hae : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ContinuousAt G x ∧ ∀ i, x i ≠ 0 := by
      refine hG.ae_cont.and ?_
      rw [ae_all_iff]
      intro i
      rw [volume_pi]
      exact Measure.ae_eval_ne _ i 0
    exact ae_restrict_of_ae (hae.mono fun x hx => UN_tendsto_pt hG hR hRB hC hx.1 hx.2)

theorem eventually_SF_lt {G : (Fin d → ℝ) → ℝ} (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) {B : ℕ} (hRB : R ≤ B) {b : ℝ}
    (hb : ∫ x in Set.Ici (0 : Fin d → ℝ), G x < b) : ∀ᶠ T in atTop, SF d B G T < b := by
  obtain ⟨C, hC⟩ := hG.bdd
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (integral_UN_tendsto hG hR hRB)).2 b hb).exists
  have h1 := (tendsto_order.1 (SF_UN_tendsto G B (Nat.succ_pos n))).2 b hn
  filter_upwards [h1, eventually_gt_atTop (1:ℝ)] with T hT1 hT
  exact lt_of_le_of_lt (SF_mono hT fun x hx => le_UN hC (Nat.succ_pos n) hx) hT1

theorem SF_tendsto {G : (Fin d → ℝ) → ℝ} (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) {B : ℕ} (hRB : R ≤ B) :
    Tendsto (SF d B G) atTop (nhds (∫ x in Set.Ici (0 : Fin d → ℝ), G x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => eventually_SF_lt hG hR hRB hb⟩
  have hR' : ∀ u, (fun u => -1 * G u) u ≠ 0 → ∀ i, u i ≤ R := fun u hu =>
    hR u fun h0 => hu (by simp [h0])
  have hint : ∫ x in Set.Ici (0 : Fin d → ℝ), -1 * G x < -a := by
    rw [integral_const_mul]
    linarith
  filter_upwards [eventually_SF_lt (hG.const_mul (-1)) hR' hRB hint] with T hT
  rw [SF_neg] at hT
  linarith

end Distinct67.WPB.MD
end
end Src_Distinct67_WPB_MertensGrid

section Src_Distinct67_Mertens

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

open Classical in

def distinctPrimeTuples (d : ℕ) (X : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter Function.Injective

theorem WPB.MD.sum_distinct_eq (d : ℕ) (B T : ℝ) (f : (Fin d → ℕ) → ℝ) :
    ∑ p ∈ distinctPrimeTuples d (T ^ B), f p
      = ∑ p ∈ Fintype.piFinset (fun _ : Fin d => LowBand.MertensAux.PU (T ^ B)), f p
        - ∑ p ∈ WPB.MD.nonInjSet d B T, f p := by
  classical
  rw [eq_sub_iff_add_eq, distinctPrimeTuples, WPB.MD.nonInjSet]
  convert Finset.sum_filter_add_sum_filter_not
    (Fintype.piFinset fun _ : Fin d => LowBand.MertensAux.PU (T ^ B)) Function.Injective f
  rfl

theorem mertens_dim (d : ℕ) (hd : 1 ≤ d) (G : (Fin d → ℝ) → ℝ) (hG : FnRegular G) (R : ℝ)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ d *
        ∑ p ∈ distinctPrimeTuples d (T ^ R), (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i)))
      atTop (nhds (∫ u in Set.Ici (0 : Fin d → ℝ), G u)) := by
  set B : ℕ := ⌈R⌉₊
  have hRB : R ≤ (B : ℝ) := Nat.le_ceil R
  obtain ⟨C, hC⟩ := hG.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set E : ℝ → ℝ := fun T => (Real.log T)⁻¹ ^ d * ∑ p ∈ WPB.MD.nonInjSet d B T,
    (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i)) with hEdef
  have hE : Tendsto E atTop (nhds 0) := by
    have hb := (WPB.MD.nonInj_tendsto d (Nat.cast_nonneg B)).const_mul C
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hL : 0 ≤ (Real.log T)⁻¹ ^ d := pow_nonneg (inv_pos.mpr (Real.log_pos hT)).le _
    rw [Real.norm_eq_abs, hEdef, abs_mul, abs_of_nonneg hL, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ => ?_)) hL
    have hw : 0 ≤ ∏ i, Real.log (p i) / (p i : ℝ) :=
      Finset.prod_nonneg fun i _ => WPB.MD.logdiv_nonneg _
    rw [abs_mul, abs_of_nonneg hw, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) hw
  have key : ∀ T : ℝ, 1 < T → (Real.log T)⁻¹ ^ d * ∑ p ∈ distinctPrimeTuples d (T ^ R),
      (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i)) = WPB.MD.SF d B G T - E T := by
    intro T hT
    have hT0 : 0 ≤ T := by linarith
    have hsub : distinctPrimeTuples d (T ^ R) ⊆ distinctPrimeTuples d (T ^ (B:ℝ)) := by
      intro p hp
      simp only [distinctPrimeTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp ⊢
      have hfl : ⌊T ^ R⌋₊ ≤ ⌊T ^ (B:ℝ)⌋₊ :=
        Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hT.le hRB)
      exact ⟨fun i => ⟨⟨(hp.1 i).1.1, (hp.1 i).1.2.trans hfl⟩, (hp.1 i).2⟩, hp.2⟩
    have hvan : ∀ p ∈ distinctPrimeTuples d (T ^ (B:ℝ)), p ∉ distinctPrimeTuples d (T ^ R) →
        (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i)) = 0 := by
      intro p hp hpn
      simp only [distinctPrimeTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp hpn
      have : ∃ i, ⌊T ^ R⌋₊ < p i := by
        by_contra hcon
        simp only [not_exists, not_lt] at hcon
        exact hpn ⟨fun i => ⟨⟨(hp.1 i).1.1, hcon i⟩, (hp.1 i).2⟩, hp.2⟩
      obtain ⟨i, hi⟩ := this
      have hlt : T ^ R < p i := (Nat.floor_lt (Real.rpow_nonneg hT0 R)).mp hi
      have hG0 : G (fun i => un T (p i)) = 0 := by
        by_contra hne
        have := (WPB.MD.un_le_iff hT (hp.1 i).2 R).mp (hR _ hne i)
        linarith
      rw [hG0, mul_zero]
    rw [Finset.sum_subset hsub hvan, WPB.MD.sum_distinct_eq, mul_sub]
    rfl
  have hlim := (WPB.MD.SF_tendsto hG hR hRB).sub hE
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (key T hT).symm

end Distinct67
end
end Src_Distinct67_Mertens

section Src_Distinct67_WPB_MeanB

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.MB

open Distinct67

theorem mem_dpt {d : ℕ} {Y : ℝ} {p : Fin d → ℕ} :
    p ∈ distinctPrimeTuples d Y ↔ (∀ i, (1 ≤ p i ∧ p i ≤ ⌊Y⌋₊) ∧ (p i).Prime) ∧ Function.Injective p := by
  simp only [distinctPrimeTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

theorem prod_eq_prod_image {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) :
    ∏ i, p i = ∏ q ∈ Finset.univ.image p, q := by
  classical
  rw [Finset.prod_image (fun i _ j _ h => hp h)]

theorem primeFactors_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    (∏ i, p i).primeFactors = Finset.univ.image p := by
  classical
  rw [prod_eq_prod_image hp, Nat.primeFactors_prod]
  intro q hq
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
  exact hpr i

theorem card_primeFactors_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) : (∏ i, p i).primeFactors.card = d := by
  classical
  rw [primeFactors_prod_tuple hp hpr, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]

theorem squarefree_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    Squarefree (∏ i, p i) := by
  classical
  rw [prod_eq_prod_image hp]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun q => q) (fun a ha b hb hab => ?_) (fun q hq => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    show IsRelPrime (p i) (p j)
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hpr i) (hpr j)).mpr hab
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact (hpr i).prime.squarefree

theorem prod_tuple_pos {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => (hpr i).pos

theorem dpt_comp_perm {d : ℕ} {Y : ℝ} {p : Fin d → ℕ} (hp : p ∈ distinctPrimeTuples d Y) (σ : Equiv.Perm (Fin d)) :
    p ∘ σ ∈ distinctPrimeTuples d Y := by
  rw [mem_dpt] at hp ⊢
  exact ⟨fun i => hp.1 (σ i), hp.2.comp σ.injective⟩

theorem card_fiber_dpt {r X : ℕ} {Y : ℝ} (hXY : X ≤ ⌊Y⌋₊) {n : ℕ} (hnX : n ≤ X) (hsq : Squarefree n)
    (hcard : n.primeFactors.card = r) :
    ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n)).card = r.factorial := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have key : ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n)).card =
      (Finset.univ : Finset (Fin r ↪ n.primeFactors)).card := by
    refine Finset.card_bij' (fun p hp => ⟨fun k => ⟨p k, ?_⟩, ?_⟩) (fun e _ => fun k => (e k : ℕ))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      rw [mem_dpt] at hp1
      rw [Nat.mem_primeFactors]
      exact ⟨(hp1.1 k).2, hp2 ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ k), hn0⟩
    · intro a b h
      exact (mem_dpt.mp (Finset.mem_filter.mp hp).1).2 (congrArg Subtype.val h)
    · intro e _
      have hmem : ∀ k, (e k : ℕ) ∈ n.primeFactors := fun k => (e k).2
      have hinj : Function.Injective (fun k => (e k : ℕ)) := Subtype.val_injective.comp e.injective
      have himg : Finset.univ.image (fun k => (e k : ℕ)) = n.primeFactors := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hmem k
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
      rw [Finset.mem_filter, mem_dpt]
      refine ⟨⟨fun k => ⟨⟨(Nat.prime_of_mem_primeFactors (hmem k)).one_lt.le, ?_⟩,
        Nat.prime_of_mem_primeFactors (hmem k)⟩, hinj⟩, ?_⟩
      · exact (Nat.le_of_mem_primeFactors (hmem k)).trans (hnX.trans hXY)
      · rw [prod_eq_prod_image hinj, himg, Nat.prod_primeFactors_of_squarefree hsq]
    · intro p _
      rfl
    · intro e _
      rfl
  rw [key, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hcard,
    Nat.descFactorial_self]

theorem sum_dpt_prod (r X : ℕ) (Y : ℝ) (hXY : X ≤ ⌊Y⌋₊) (F : ℕ → ℝ)
    (hF : ∀ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) ≠ 0 → ∏ i, p i ≤ X) :
    ∑ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) =
      (r.factorial : ℝ) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r), F n := by
  classical
  set t := (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r) with ht
  have h1 : ∑ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) =
      ∑ p ∈ (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t), F (∏ i, p i) := by
    rw [Finset.sum_filter_of_ne]
    intro p hp hne
    have hmem := mem_dpt.mp hp
    have hpr : ∀ i, (p i).Prime := fun i => (hmem.1 i).2
    rw [ht, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨prod_tuple_pos hpr, hF p hp hne⟩, squarefree_prod_tuple hmem.2 hpr,
      card_primeFactors_prod_tuple hmem.2 hpr⟩
  have h2 := Finset.sum_fiberwise_of_maps_to (s := (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t))
    (t := t) (g := fun p => ∏ i, p i) (fun p hp => (Finset.mem_filter.mp hp).2) (fun p => F (∏ i, p i))
  rw [h1, ← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := hn
  rw [ht, Finset.mem_filter, Finset.mem_Icc] at hn'
  have hfil : ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t)).filter (fun p => ∏ i, p i = n) =
      (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨h ▸ hn, h⟩⟩
  rw [hfil, Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    card_fiber_dpt hXY hn'.1.2 hn'.2.1 hn'.2.2, nsmul_eq_mul]

theorem sum_split_card (S : Finset ℕ) (F : ℕ → ℝ) (M : ℕ)
    (h : ∀ n ∈ S, F n ≠ 0 → n.primeFactors.card < M) :
    ∑ n ∈ S, F n = ∑ r ∈ Finset.range M, ∑ n ∈ S.filter (fun n => n.primeFactors.card = r), F n := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with hc
  · rfl
  · by_contra hne
    exact hc (Finset.mem_range.mpr (h n hn hne))

theorem sum_dpt_swap (r : ℕ) (Y : ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ w ∈ distinctPrimeTuples (r + 1) Y, ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) =
      ((r : ℝ) + 1) * ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
  classical
  have h1 : ∀ w ∈ distinctPrimeTuples (r + 1) Y,
      ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) = ∑ j, f (w j) (∏ i, w i) := by
    intro w hw
    have hmem := mem_dpt.mp hw
    rw [primeFactors_prod_tuple hmem.2 (fun i => (hmem.1 i).2), Finset.sum_image (fun i _ j _ h => hmem.2 h)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j : Fin (r + 1), ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w j) (∏ i, w i) =
      ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
    intro j
    refine Finset.sum_nbij' (fun w => w ∘ Equiv.swap j (Fin.last r)) (fun w => w ∘ Equiv.swap j (Fin.last r))
      (fun w hw => dpt_comp_perm hw _) (fun w hw => dpt_comp_perm hw _) ?_ ?_ ?_
    · intro w _
      funext i
      simp
    · intro w _
      funext i
      simp
    · intro w _
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      congr 1
      exact (Equiv.prod_comp (Equiv.swap j (Fin.last r)) (fun i => w i)).symm
  rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def fib (X N : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 2 X ×ˢ Finset.Icc 1 X).filter (fun x => x.1 * x.2 = N)

theorem mem_fib {X N : ℕ} {x : ℕ × ℕ} :
    x ∈ fib X N ↔ ((2 ≤ x.1 ∧ x.1 ≤ X) ∧ (1 ≤ x.2 ∧ x.2 ≤ X)) ∧ x.1 * x.2 = N := by
  simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem sum_regroup (X : ℕ) (φ : ℕ → ℕ → ℝ) (hφ : ∀ l n, φ l n ≠ 0 → 1 ≤ l * n ∧ l * n ≤ X) :
    ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X, φ l n =
      ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N, φ x.1 x.2 := by
  classical
  set S := Finset.Icc 2 X ×ˢ Finset.Icc 1 X with hS
  calc ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X, φ l n = ∑ x ∈ S, φ x.1 x.2 :=
        (Finset.sum_product' _ _ _).symm
    _ = ∑ x ∈ S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X), φ x.1 x.2 := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        exact Finset.mem_Icc.mpr (hφ _ _ hx)
    _ = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ (S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X)).filter
          (fun x => x.1 * x.2 = N), φ x.1 x.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X))
          (t := Finset.Icc 1 X) (g := fun x : ℕ × ℕ => x.1 * x.2) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x => φ x.1 x.2)).symm
    _ = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N, φ x.1 x.2 := by
        refine Finset.sum_congr rfl fun N hN => ?_
        rw [Finset.filter_filter, fib]
        congr 1
        exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ hN, h⟩⟩

theorem fib_sqfree_sum (X N : ℕ) (hN1 : 1 ≤ N) (hNX : N ≤ X) (hsq : Squarefree N) (g : ℕ → ℝ) :
    ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * g x.2 =
      ∑ q ∈ N.primeFactors, Real.log q * g (N / q) := by
  classical
  have h1 : ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * g x.2 =
      ∑ x ∈ (fib X N).filter (fun x => x.1.Prime), ArithmeticFunction.vonMangoldt x.1 * g x.2 := by
    rw [Finset.sum_filter_of_ne]
    intro x hx hne
    have hΛ : ArithmeticFunction.vonMangoldt x.1 ≠ 0 := left_ne_zero_of_mul hne
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    have hx' := (mem_fib.mp hx).2
    have hsq1 : Squarefree x.1 := hsq.squarefree_of_dvd (Dvd.intro _ hx')
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq1, hΛ⟩
  rw [h1]
  refine Finset.sum_nbij' Prod.fst (fun q => (q, N / q)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx1' := mem_fib.mp hx1
    rw [Nat.mem_primeFactors]
    exact ⟨hx2, Dvd.intro _ hx1'.2, by omega⟩
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqN := Nat.le_of_dvd hN1 hqd
    rw [Finset.mem_filter, mem_fib]
    exact ⟨⟨⟨⟨hqp.two_le, hqN.trans hNX⟩, Nat.div_pos hqN hqp.pos, (Nat.div_le_self N q).trans hNX⟩,
      Nat.mul_div_cancel' hqd⟩, hqp⟩
  · intro x hx
    have hx1' := mem_fib.mp (Finset.mem_filter.mp hx).1
    refine Prod.ext rfl ?_
    show N / x.1 = x.2
    rw [← hx1'.2]
    exact Nat.mul_div_cancel_left _ (by omega)
  · intro q _
    rfl
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx1' := mem_fib.mp hx1
    have h2 : x.2 = N / x.1 := by
      rw [← hx1'.2]
      exact (Nat.mul_div_cancel_left _ (by omega)).symm
    rw [ArithmeticFunction.vonMangoldt_apply_prime hx2, h2]

theorem fib_vonMangoldt_le (X N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 ≤ Real.log N := by
  classical
  rw [← ArithmeticFunction.vonMangoldt_sum]
  have hinj : ∀ x ∈ fib X N, ∀ y ∈ fib X N, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    have hx' := mem_fib.mp hx
    have hy' := mem_fib.mp hy
    refine Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (show 0 < x.1 by omega) ?_)
    rw [hx'.2, hxy, hy'.2]
  rw [← Finset.sum_image (f := fun l => ArithmeticFunction.vonMangoldt l) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro l hl
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
  rw [Nat.mem_divisors]
  exact ⟨Dvd.intro _ (mem_fib.mp hx).2, by omega⟩

theorem integral_fin_zero (G : (Fin 0 → ℝ) → ℝ) : ∫ u in Set.Ici (0 : Fin 0 → ℝ), G u = G 0 := by
  have h1 : Set.Ici (0 : Fin 0 → ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun x => by rw [Set.mem_Ici]; exact le_of_eq (Subsingleton.elim _ _)
  rw [h1, Measure.restrict_univ, MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

def msum (d : ℕ) (G : (Fin d → ℝ) → ℝ) (Y T : ℝ) : ℝ :=
  ∑ p ∈ distinctPrimeTuples d Y, (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i))

theorem mertens_all (d : ℕ) (G : (Fin d → ℝ) → ℝ) (hG : FnRegular G) (R : ℝ)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ d * msum d G (T ^ R) T) atTop
      (nhds (∫ u in Set.Ici (0 : Fin d → ℝ), G u)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : ∀ T : ℝ, (Real.log T)⁻¹ ^ 0 * msum 0 G (T ^ R) T = G 0 := by
      intro T
      rw [pow_zero, one_mul, msum, Finset.sum_eq_single_of_mem (fun i => i.elim0) ?_ ?_]
      · rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        congr 1
        funext i
        exact i.elim0
      · rw [mem_dpt]
        exact ⟨fun i => i.elim0, fun i => i.elim0⟩
      · intro b _ hb
        exact absurd (Subsingleton.elim b _) hb
    simp only [h, integral_fin_zero]
    exact tendsto_const_nhds
  · exact mertens_dim d hd G hG R hR

theorem fnRegular_mul_of {r : ℕ} {F G : (Fin r → ℝ) → ℝ} (hF : FnRegular F) (hGm : Measurable G)
    (hGb : ∃ C, ∀ u, |G u| ≤ C) (hGc : ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), ContinuousAt G u) :
    FnRegular (fun u => F u * G u) where
  meas := hF.meas.mul hGm
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    obtain ⟨D, hD⟩ := hGb
    exact ⟨C * D, fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC u) (hD u) (abs_nonneg _) ((abs_nonneg _).trans (hC u))⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    exact ⟨R, fun u hu => hR u (left_ne_zero_of_mul hu)⟩
  ae_cont := (hF.ae_cont.and hGc).mono fun _ h => h.1.mul h.2

theorem fnRegular_prod_mul {r : ℕ} {H : (Fin r → ℝ) → ℝ} (hH : FnRegular H) :
    FnRegular (fun u => (∏ i, u i) * H u) where
  meas := (Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul hH.meas
  bdd := by
    obtain ⟨C, hC⟩ := hH.bdd
    obtain ⟨R, hR⟩ := hH.supp
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine ⟨|R| ^ r * C, fun u => ?_⟩
    by_cases h : H u = 0
    · rw [h, mul_zero, abs_zero]
      positivity
    · rw [abs_mul, Finset.abs_prod]
      have h1 : ∏ i, |u i| ≤ |R| ^ r := by
        calc ∏ i, |u i| ≤ ∏ _i : Fin r, |R| :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
                rw [abs_of_nonneg (hR u h i).1]
                exact (hR u h i).2.trans (le_abs_self R)
          _ = |R| ^ r := by simp [Finset.prod_const]
      exact mul_le_mul h1 (hC u) (abs_nonneg _) (by positivity)
  supp := by
    obtain ⟨R, hR⟩ := hH.supp
    exact ⟨R, fun u hu => hR u (right_ne_zero_of_mul hu)⟩
  ae_cont := hH.ae_cont.mono fun _ h =>
    (continuous_finsetProd _ fun i _ => continuous_apply i).continuousAt.mul h

theorem ae_init_of_ae {r : ℕ} {p : (Fin r → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin r → ℝ)), p v) :
    ∀ᵐ w ∂(volume : Measure (Fin (r + 1) → ℝ)), p (Fin.init w) := by
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.funLeft ℝ ℝ Fin.castSucc
  have hsurj : Function.Surjective L :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective r)
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin (r + 1) → ℝ)) (volume : Measure (Fin r → ℝ)) hsurj
  have hq : Measure.QuasiMeasurePreserving L (volume : Measure (Fin (r + 1) → ℝ))
      (volume : Measure (Fin r → ℝ)) :=
    ⟨L.continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp

theorem fnRegular_comp_init {r : ℕ} {F : (Fin r → ℝ) → ℝ} (hF : FnRegular F) :
    Measurable (fun w : Fin (r + 1) → ℝ => F (Fin.init w)) ∧ (∃ C, ∀ w : Fin (r + 1) → ℝ, |F (Fin.init w)| ≤ C) ∧
      ∀ᵐ w ∂(volume : Measure (Fin (r + 1) → ℝ)), ContinuousAt (fun w : Fin (r + 1) → ℝ => F (Fin.init w)) w := by
  refine ⟨hF.meas.comp (measurable_init r), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hF.bdd
    exact ⟨C, fun w => hC _⟩
  · filter_upwards [ae_init_of_ae hF.ae_cont] with w hw
    exact hw.comp (continuous_pi fun i => continuous_apply _).continuousAt

theorem fnRegular_pairT1 {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) (r : ℕ) :
    FnRegular (pairT1 KA KC r) :=
  fnRegular_prod_mul (fnRegular_mul_of (hA.reg r) (hC.reg r).meas (hC.reg r).bdd (hC.reg r).ae_cont)

theorem fnRegular_pairT2 {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) (r : ℕ) :
    FnRegular (pairT2 KA KC r) := by
  obtain ⟨mC, bC, cC⟩ := fnRegular_comp_init (hC.reg r)
  obtain ⟨mA, bA, cA⟩ := fnRegular_comp_init (hA.reg r)
  have h1 := fnRegular_mul_of (hA.reg (r + 1)) mC bC cC
  have h2 := fnRegular_mul_of (hC.reg (r + 1)) mA bA cA
  have h := fnRegular_prod_mul (h1.add h2)
  have he : pairT2 KA KC r = fun w => (∏ i, w i) *
      (KA.f (r + 1) w * KC.f r (Fin.init w) + KC.f (r + 1) w * KA.f r (Fin.init w)) := by
    funext w
    simp only [pairT2]
    ring
  rw [he]
  exact h

theorem le_of_kern_ne_zero {K : Kern} (hK : K.Regular) {s : ℝ} (hl : K.LenLE s) {r : ℕ} {u : Fin r → ℝ}
    (h : K.f r u ≠ 0) (i : Fin r) : u i ≤ s := by
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  exact (Finset.single_le_sum (fun j _ => (hR u h j).1) (Finset.mem_univ i)).trans (hl r u h)

theorem pairT1_supp {KA KC : Kern} (hA : KA.Regular) {s : ℝ} (hlA : KA.LenLE s) (r : ℕ) :
    ∀ u, pairT1 KA KC r u ≠ 0 → ∀ i, u i ≤ s := fun _ hu i =>
  le_of_kern_ne_zero hA hlA (left_ne_zero_of_mul (right_ne_zero_of_mul hu)) i

theorem pairT2_supp {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) {s : ℝ} (hlA : KA.LenLE s)
    (hlC : KC.LenLE s) (r : ℕ) : ∀ w, pairT2 KA KC r w ≠ 0 → ∀ i, w i ≤ s := by
  intro w hw i
  have h := right_ne_zero_of_mul hw
  by_cases hA0 : KA.f (r + 1) w = 0
  · have hC0 : KC.f (r + 1) w ≠ 0 := by
      intro hC0
      apply h
      rw [hA0, hC0]
      ring
    exact le_of_kern_ne_zero hC hlC hC0 i
  · exact le_of_kern_ne_zero hA hlA hA0 i

theorem prod_un_eq (T : ℝ) {d : ℕ} (p : Fin d → ℕ) :
    ∏ i, un T (p i) = (∏ i, Real.log (p i)) * (Real.log T)⁻¹ ^ d := by
  simp only [un, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem term1_eq (T : ℝ) {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (x y : ℝ) :
    (∏ i, un T (p i)) * x * ((∏ i, un T (p i)) * y) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ r * ((∏ i, Real.log (p i) / p i) * ((∏ i, un T (p i)) * (x * y))) := by
  have hP0 : ∏ i, (p i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hp i).ne_zero
  rw [Nat.cast_prod, Finset.prod_div_distrib]
  rw [show (Real.log T)⁻¹ ^ r * ((∏ i, Real.log (p i)) / (∏ i, (p i : ℝ)) * ((∏ i, un T (p i)) * (x * y))) =
      ((∏ i, Real.log (p i)) * (Real.log T)⁻¹ ^ r) / (∏ i, (p i : ℝ)) * ((∏ i, un T (p i)) * (x * y)) by ring,
    ← prod_un_eq]
  ring

theorem term2_eq (T : ℝ) (hT : 1 < T) {r : ℕ} (w : Fin (r + 1) → ℕ) (hw : ∀ i, (w i).Prime) (x y x' y' : ℝ) :
    Real.log (w (Fin.last r)) *
      (((∏ i, un T (w i)) * x * ((∏ i : Fin r, un T (w (Fin.castSucc i))) * y) +
        (∏ i : Fin r, un T (w (Fin.castSucc i))) * x' * ((∏ i, un T (w i)) * y')) / ((∏ i, w i : ℕ) : ℝ)) =
      Real.log T * ((Real.log T)⁻¹ ^ (r + 1) *
        ((∏ i, Real.log (w i) / w i) * ((∏ i, un T (w i)) * (x * y + x' * y')))) := by
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hP0 : ∏ i, (w i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hw i).ne_zero
  have h0 : ∏ i : Fin r, un T (w (Fin.castSucc i)) =
      (∏ i : Fin r, Real.log (w (Fin.castSucc i))) * (Real.log T)⁻¹ ^ r :=
    prod_un_eq T (fun i : Fin r => w (Fin.castSucc i))
  have h1 : ∏ i, Real.log (w i) = (∏ i : Fin r, Real.log (w (Fin.castSucc i))) * Real.log (w (Fin.last r)) :=
    Fin.prod_univ_castSucc (fun i => Real.log (w i))
  rw [Nat.cast_prod, Finset.prod_div_distrib, h0, h1, pow_succ]
  field_simp

structure CoefHyp (K : Kern) (s : ℝ) (M : ℕ) (C T : ℝ) (a : ℕ → ℝ) : Prop where
  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ ⌊T ^ s⌋₊
  k1 : ∀ n, a n ≠ 0 → n.primeFactors.card < M
  k2 : ∀ n, |a n| ≤ C * ∏ p ∈ n.primeFactors, un T p
  k3 : ∀ (r : ℕ) (p : Fin r → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    a (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))

theorem prod_un_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ ∏ p ∈ n.primeFactors, un T p :=
  Finset.prod_nonneg fun p hp => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (Real.log_pos hT).le

theorem prod_un_le_one {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : (n : ℝ) ≤ T) : ∏ p ∈ n.primeFactors, un T p ≤ 1 := by
  refine Finset.prod_le_one (fun p hp => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (Real.log_pos hT).le)
    (fun p hp => ?_)
  rw [un, div_le_one (Real.log_pos hT)]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primeFactors hp
  exact Real.log_le_log (by linarith) (hpn.trans hn)

theorem floor_rpow_le {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 1) : (⌊T ^ s⌋₊ : ℝ) ≤ T :=
  (Nat.floor_le (Real.rpow_nonneg (by linarith) s)).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hs).trans_eq (Real.rpow_one T))

namespace CoefHyp

variable {K : Kern} {s : ℝ} {M : ℕ} {C T : ℝ} {a : ℕ → ℝ}

theorem C_nonneg (h : CoefHyp K s M C T a) : 0 ≤ C := by
  have h1 := h.k2 1
  rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
  exact (abs_nonneg _).trans h1

theorem abs_le (h : CoefHyp K s M C T a) (hT : 1 < T) (hs : s ≤ 1) (n : ℕ) : |a n| ≤ C := by
  by_cases hn : a n = 0
  · rw [hn, abs_zero]
    exact h.C_nonneg
  · have hsupp := h.supp n hn
    have hnT : (n : ℝ) ≤ T := (Nat.cast_le.mpr hsupp.2).trans (floor_rpow_le hT.le hs)
    calc |a n| ≤ C * ∏ p ∈ n.primeFactors, un T p := h.k2 n
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (prod_un_le_one hT hnT) h.C_nonneg
      _ = C := mul_one C

theorem supp_real (h : CoefHyp K s M C T a) (hT : 1 ≤ T) :
    ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s := fun n hn =>
  ⟨(h.supp n hn).1, (Nat.cast_le.mpr (h.supp n hn).2).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) s))⟩

theorem sq_sum_le (h : CoefHyp K s M C T a) (hT : 1 < T) (hs : s ≤ 1) {B : ℝ}
    (hB : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (∏ p ∈ n.primeFactors, un T p) / n ≤ B) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a n ^ 2 / n ≤ C * (C * B) := by
  calc ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a n ^ 2 / n ≤
        ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, C * (C * ((∏ p ∈ n.primeFactors, un T p) / n)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← mul_div_assoc, ← mul_div_assoc, sq, ← abs_mul_abs_self]
        exact div_le_div_of_nonneg_right (mul_le_mul (h.abs_le hT hs n) (h.k2 n) (abs_nonneg _) h.C_nonneg)
          (Nat.cast_nonneg n)
    _ = C * (C * ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (∏ p ∈ n.primeFactors, un T p) / n) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * (C * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB h.C_nonneg) h.C_nonneg

theorem nonsq_le (h : CoefHyp K s M C T a) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n ≤ C * (B / Real.log T) := by
  calc ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n ≤
        ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
          C * ((∏ p ∈ n.primeFactors, un T p) / n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.k2 n) (Nat.cast_nonneg n)
    _ = C * ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
          (∏ p ∈ n.primeFactors, un T p) / n := by rw [Finset.mul_sum]
    _ ≤ C * (B / Real.log T) := mul_le_mul_of_nonneg_left hB h.C_nonneg

end CoefHyp

theorem sigma1_sqfree {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) :
    ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter Squarefree, a n * c n / n =
      ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ((Real.log T)⁻¹ ^ r * msum r (pairT1 KA KC r) (T ^ s) T) := by
  rw [sum_split_card _ _ M (fun n _ h => hA.k1 n (left_ne_zero_of_mul (div_ne_zero_iff.mp h).1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter]
  have h := sum_dpt_prod r ⌊T ^ s⌋₊ (T ^ s) le_rfl (fun n => a n * c n / n) (fun p _ hp =>
    (hA.supp _ (left_ne_zero_of_mul (div_ne_zero_iff.mp hp).1)).2)
  beta_reduce at h
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hr, ← h, msum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem := mem_dpt.mp hp
  have hpr : ∀ i, (p i).Prime := fun i => (hmem.1 i).2
  rw [hA.k3 r p hmem.2 hpr, hC.k3 r p hmem.2 hpr]
  exact term1_eq T p hpr _ _

theorem sum_sqfree_marked (r X : ℕ) (Y : ℝ) (hXY : X ≤ ⌊Y⌋₊) (f : ℕ → ℕ → ℝ)
    (hf : ∀ w ∈ distinctPrimeTuples (r + 1) Y,
      ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) ≠ 0 → ∏ i, w i ≤ X) :
    ∑ N ∈ (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r + 1),
        ∑ q ∈ N.primeFactors, f q N =
      (r.factorial : ℝ)⁻¹ * ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
  have h := sum_dpt_prod (r + 1) X Y hXY (fun N => ∑ q ∈ N.primeFactors, f q N) hf
  beta_reduce at h
  rw [sum_dpt_swap, Nat.factorial_succ] at h
  push_cast at h
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ hr]
  apply mul_left_cancel₀ hr1
  rw [h]
  ring

theorem sigma2_sqfree {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) :
    ∑ N ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter Squarefree, ∑ x ∈ fib ⌊T ^ s⌋₊ N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) =
      Real.log T * ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (r + 1) * msum (r + 1) (pairT2 KA KC r) (T ^ s) T) := by
  set X := ⌊T ^ s⌋₊ with hX
  set f : ℕ → ℕ → ℝ := fun q N => Real.log q * ((a N * c (N / q) + a (N / q) * c N) / N) with hf
  have hne : ∀ N, ∑ q ∈ N.primeFactors, f q N ≠ 0 → a N ≠ 0 ∨ c N ≠ 0 := by
    intro N hN
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    have h1 := (div_ne_zero_iff.mp (right_ne_zero_of_mul hq)).1
    by_contra h
    simp only [not_or, not_not] at h
    apply h1
    rw [h.1, h.2]
    ring
  have h1 : ∑ N ∈ (Finset.Icc 1 X).filter Squarefree, ∑ x ∈ fib X N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) =
      ∑ N ∈ (Finset.Icc 1 X).filter Squarefree, ∑ q ∈ N.primeFactors, f q N := by
    refine Finset.sum_congr rfl fun N hN => ?_
    obtain ⟨hN1, hN2⟩ := Finset.mem_filter.mp hN
    rw [Finset.mem_Icc] at hN1
    exact fib_sqfree_sum X N hN1.1 hN1.2 hN2 (fun m => (a N * c m + a m * c N) / N)
  rw [h1, sum_split_card _ (fun N => ∑ q ∈ N.primeFactors, f q N) (M + 1) (fun N _ hN => (hne N hN).elim
    (fun h => Nat.lt_succ_of_lt (hA.k1 N h)) (fun h => Nat.lt_succ_of_lt (hC.k1 N h))),
    Finset.sum_range_succ', Finset.mul_sum]
  have h0 : ∑ N ∈ ((Finset.Icc 1 X).filter Squarefree).filter (fun n => n.primeFactors.card = 0),
      ∑ q ∈ N.primeFactors, f q N = 0 := by
    refine Finset.sum_eq_zero fun N hN => ?_
    have h2 := (Finset.mem_filter.mp hN).2
    rw [Finset.card_eq_zero] at h2
    rw [h2, Finset.sum_empty]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter, sum_sqfree_marked r X (T ^ s) le_rfl f (fun w _ hw => (hne _ hw).elim
    (fun h => (hA.supp _ h).2) (fun h => (hC.supp _ h).2)), msum]
  have key : ∑ w ∈ distinctPrimeTuples (r + 1) (T ^ s), f (w (Fin.last r)) (∏ i, w i) =
      Real.log T * ((Real.log T)⁻¹ ^ (r + 1) * ∑ w ∈ distinctPrimeTuples (r + 1) (T ^ s),
        (∏ i, Real.log (w i) / w i) * pairT2 KA KC r (fun i => un T (w i))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hmem := mem_dpt.mp hw
    have hpr : ∀ i, (w i).Prime := fun i => (hmem.1 i).2
    have hinj0 : Function.Injective (fun i : Fin r => w (Fin.castSucc i)) :=
      hmem.2.comp (Fin.castSucc_injective r)
    have hpr0 : ∀ i : Fin r, (w (Fin.castSucc i)).Prime := fun i => hpr _
    have hdiv : (∏ i, w i) / w (Fin.last r) = ∏ i : Fin r, w (Fin.castSucc i) := by
      rw [Fin.prod_univ_castSucc]
      exact Nat.mul_div_cancel _ (hpr _).pos
    have eA1 := hA.k3 (r + 1) w hmem.2 hpr
    have eC1 := hC.k3 (r + 1) w hmem.2 hpr
    have eA0 : a (∏ i : Fin r, w (Fin.castSucc i)) = (∏ i : Fin r, un T (w (Fin.castSucc i))) *
        KA.f r (fun i => un T (w (Fin.castSucc i))) := hA.k3 r _ hinj0 hpr0
    have eC0 : c (∏ i : Fin r, w (Fin.castSucc i)) = (∏ i : Fin r, un T (w (Fin.castSucc i))) *
        KC.f r (fun i => un T (w (Fin.castSucc i))) := hC.k3 r _ hinj0 hpr0
    simp only [hf]
    rw [hdiv, eA1, eC1, eA0, eC0, term2_eq T hT w hpr]
    rfl
  rw [key]
  ring

theorem sigma1_nonsq {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) (hs : s ≤ 1) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    |∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), a n * c n / n| ≤
      CC * (CA * (B / Real.log T)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n * c n / n| ≤
        ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), CC * (|a n| / n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_div, abs_mul, Nat.abs_cast]
        calc |a n| * |c n| / n ≤ |a n| * CC / n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC.abs_le hT hs n) (abs_nonneg _))
                (Nat.cast_nonneg n)
          _ = CC * (|a n| / n) := by ring
    _ = CC * ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n := by
        rw [Finset.mul_sum]
    _ ≤ CC * (CA * (B / Real.log T)) := mul_le_mul_of_nonneg_left (hA.nonsq_le hB) hC.C_nonneg

theorem sigma2_nonsq {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) (hs : s ≤ 1) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    |∑ N ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), ∑ x ∈ fib ⌊T ^ s⌋₊ N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| ≤
      Real.log T * (CC * (CA * (B / Real.log T)) + CA * (CC * (B / Real.log T))) := by
  set X := ⌊T ^ s⌋₊ with hX
  have hL : 0 ≤ Real.log T := (Real.log_pos hT).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hN : ∀ N ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
      |∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| ≤
        Real.log T * (CC * (|a N| / N) + CA * (|c N| / N)) := by
    intro N hN
    have hN1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1
    have hNT : (N : ℝ) ≤ T := (Nat.cast_le.mpr hN1.2).trans (floor_rpow_le hT.le hs)
    have hG0 : 0 ≤ CC * (|a N| / N) + CA * (|c N| / N) := by
      have := hA.C_nonneg
      have := hC.C_nonneg
      positivity
    calc |∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)|
        ≤ ∑ x ∈ fib X N, |ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_div, Nat.abs_cast]
          have h1 : |a N * c x.2 + a x.2 * c N| ≤ CC * |a N| + CA * |c N| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have := hC.abs_le hT hs x.2
            have := hA.abs_le hT hs x.2
            nlinarith [abs_nonneg (a N), abs_nonneg (c N), abs_nonneg (c x.2), abs_nonneg (a x.2)]
          calc |a N * c x.2 + a x.2 * c N| / N ≤ (CC * |a N| + CA * |c N|) / N :=
                div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)
            _ = CC * (|a N| / N) + CA * (|c N| / N) := by ring
      _ = (∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1) * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          rw [Finset.sum_mul]
      _ ≤ Real.log N * (CC * (|a N| / N) + CA * (|c N| / N)) :=
          mul_le_mul_of_nonneg_right (fib_vonMangoldt_le X N hN1.1) hG0
      _ ≤ Real.log T * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          refine mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hN1.1) hNT) hG0
  refine (Finset.sum_le_sum hN).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
  · exact mul_le_mul_of_nonneg_left (hA.nonsq_le hB) hC.C_nonneg
  · exact mul_le_mul_of_nonneg_left (hC.nonsq_le hB) hA.C_nonneg

def S1 (a c : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, a n * c n / n

def S2 (a c : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt l / (l * n) * (a (l * n) * c n + a n * c (l * n))

theorem S2_regroup {X : ℕ} {a c : ℕ → ℝ} (ha : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X)
    (hc : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    S2 a c X = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N,
      ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) := by
  rw [S2, sum_regroup]
  · refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun x hx => ?_
    have hx' := (mem_fib.mp hx).2
    rw [← hx']
    push_cast
    ring
  · intro l n h
    have h1 := right_ne_zero_of_mul h
    by_cases hal : a (l * n) = 0
    · have hcl : c (l * n) ≠ 0 := by
        intro hcl
        apply h1
        rw [hal, hcl]
        ring
      exact hc _ hcl
    · exact ha _ hal

theorem tendsto_B_div_log (B : ℝ) : Tendsto (fun T => B / Real.log T) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

theorem sigma_limits {KA KC : Kern} (hKA : KA.Regular) (hKC : KC.Regular) {s : ℝ} (hs1 : s ≤ 1)
    (hlA : KA.LenLE s) (hlC : KC.LenLE s) (M : ℕ) (a c : ℝ → ℕ → ℝ) (CA CC : ℝ)
    (hA : ∀ᶠ T in atTop, CoefHyp KA s M CA T (a T)) (hC : ∀ᶠ T in atTop, CoefHyp KC s M CC T (c T)) :
    Tendsto (fun T => S1 (a T) (c T) ⌊T ^ s⌋₊) atTop
        (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u)) ∧
      Tendsto (fun T => S2 (a T) (c T) ⌊T ^ s⌋₊ / Real.log T) atTop
        (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
          ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w)) := by
  obtain ⟨B, hB⟩ := flat_sum_nonsq
  have hBT : ∀ᶠ T : ℝ in atTop, ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact hB T hT _ (floor_rpow_le (by linarith) hs1)
  have hK := tendsto_B_div_log B
  constructor
  · set main : ℝ → ℝ := fun T => ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
      ((Real.log T)⁻¹ ^ r * msum r (pairT1 KA KC r) (T ^ s) T) with hmain
    have h1 : Tendsto main atTop (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u)) :=
      tendsto_finsetSum _ fun r _ => (mertens_all r _ (fnRegular_pairT1 hKA hKC r) s
        (pairT1_supp hKA hlA r)).const_mul _
    have h2 : Tendsto (fun T => S1 (a T) (c T) ⌊T ^ s⌋₊ - main T) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (hK.const_mul CA).const_mul CC)
      filter_upwards [hA, hC, hBT, eventually_gt_atTop 1] with T hAT hCT hBT hT
      rw [Real.norm_eq_abs, S1, ← Finset.sum_filter_add_sum_filter_not _ Squarefree, sigma1_sqfree hAT hCT,
        add_sub_cancel_left]
      exact sigma1_nonsq hT hs1 hAT hCT hBT
    simpa using h1.add h2
  · set main : ℝ → ℝ := fun T => ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
      ((Real.log T)⁻¹ ^ (r + 1) * msum (r + 1) (pairT2 KA KC r) (T ^ s) T) with hmain
    have h1 : Tendsto main atTop (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w)) :=
      tendsto_finsetSum _ fun r _ => (mertens_all (r + 1) _ (fnRegular_pairT2 hKA hKC r) s
        (pairT2_supp hKA hKC hlA hlC r)).const_mul _
    have h2 : Tendsto (fun T => S2 (a T) (c T) ⌊T ^ s⌋₊ / Real.log T - main T) atTop (nhds 0) := by
      have hbd : Tendsto (fun T => CC * (CA * (B / Real.log T)) + CA * (CC * (B / Real.log T))) atTop
          (nhds 0) := by
        simpa using ((hK.const_mul CA).const_mul CC).add ((hK.const_mul CC).const_mul CA)
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [hA, hC, hBT, eventually_gt_atTop 1] with T hAT hCT hBT hT
      have hL : 0 < Real.log T := Real.log_pos hT
      rw [S2_regroup hAT.supp hCT.supp, ← Finset.sum_filter_add_sum_filter_not _ Squarefree,
        sigma2_sqfree hT hAT hCT, add_div, mul_div_cancel_left₀ _ hL.ne', add_sub_cancel_left, Real.norm_eq_abs,
        abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm _ (Real.log T)]
      exact sigma2_nonsq hT hs1 hAT hCT hBT
    simpa using h1.add h2

theorem pairing_eq_sum {KA : Kern} (KC : Kern) {R M : ℕ} (hRM : R < M) (hdeg : ∀ r, R < r → ∀ u, KA.f r u = 0) :
    pairing KA KC =
      (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u) -
        ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w := by
  rw [pairing, tsum_eq_sum (s := Finset.range M) (fun r hr => pairTerm_eq_zero_of_deg KC hdeg
    (by rw [Finset.mem_range] at hr; omega)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pairTerm, mul_sub]

open scoped Real in
theorem assemble (kap P1 P2 K : ℝ) (S1' S2' : ℝ → ℝ) (h1 : Tendsto S1' atTop (nhds P1))
    (h2 : Tendsto (fun T => S2' T / Real.log T) atTop (nhds P2)) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ v : ℝ,
      |v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)| ≤ K * T →
      |v - kap * (P1 - P2) * TMA.Dsc T| ≤ ε * TMA.Dsc T := by
  intro ε hε
  have hq : Tendsto (fun T => Real.log (T / (2 * π)) / Real.log T) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_B_div_log (Real.log (2 * π)))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with T hT
    rw [Real.log_div (by linarith) (by positivity), sub_div, div_self (Real.log_pos hT).ne']
  have he : Tendsto (fun T => Real.log (T / (2 * π)) / Real.log T * S1' T - S2' T / Real.log T) atTop
      (nhds (P1 - P2)) := by
    simpa using (hq.mul h1).sub h2
  have hε1 : 0 < ε / (2 * (|kap| + 1)) := by positivity
  have hε2 : 0 < ε / (4 * π) := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp he) _ hε1, (Metric.tendsto_nhds.mp (tendsto_B_div_log K)) _ hε2,
    eventually_gt_atTop 1] with T hT1 hT2 hT v hv
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hDsc : TMA.Dsc T = T * Real.log T / (2 * π) := rfl
  have hDpos : 0 < TMA.Dsc T := by rw [hDsc]; positivity
  set e := Real.log (T / (2 * π)) / Real.log T * S1' T - S2' T / Real.log T with he_def
  have hsplit : v - kap * (P1 - P2) * TMA.Dsc T =
      (v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)) +
        kap * TMA.Dsc T * (e - (P1 - P2)) := by
    rw [hDsc, he_def]
    field_simp
    ring
  rw [Real.dist_eq] at hT1 hT2
  rw [sub_zero] at hT2
  have hb1 : K * T ≤ ε / 2 * TMA.Dsc T := by
    have h3 : K / Real.log T < ε / (4 * π) := (abs_lt.mp hT2).2
    rw [div_lt_iff₀ hL] at h3
    calc K * T ≤ ε / (4 * π) * Real.log T * T := mul_le_mul_of_nonneg_right h3.le hT0.le
      _ = ε / 2 * TMA.Dsc T := by rw [hDsc]; field_simp; ring
  have hb2 : |kap * TMA.Dsc T * (e - (P1 - P2))| ≤ ε / 2 * TMA.Dsc T := by
    rw [abs_mul, abs_mul, abs_of_pos hDpos]
    calc |kap| * TMA.Dsc T * |e - (P1 - P2)| ≤ |kap| * TMA.Dsc T * (ε / (2 * (|kap| + 1))) :=
          mul_le_mul_of_nonneg_left hT1.le (by positivity)
      _ = (|kap| / (|kap| + 1)) * (ε / 2 * TMA.Dsc T) := by field_simp
      _ ≤ 1 * (ε / 2 * TMA.Dsc T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 2 * TMA.Dsc T := one_mul _
  rw [hsplit]
  calc |(v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)) +
        kap * TMA.Dsc T * (e - (P1 - P2))|
      ≤ |v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)| +
        |kap * TMA.Dsc T * (e - (P1 - P2))| := abs_add_le _ _
    _ ≤ ε / 2 * TMA.Dsc T + ε / 2 * TMA.Dsc T := add_le_add (hv.trans hb1) hb2
    _ = ε * TMA.Dsc T := by ring

theorem momentLimit_congr_ev {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {c : ℝ} (hf : MomentLimit w f c)
    (h : ∀ᶠ T in atTop, ∀ z, f T z = g T z) : MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε, h] with T ⟨v, hv, hb⟩ hT
  exact ⟨v, by simpa only [hT] using hv, hb⟩

theorem momentLimit_of_coef (w : TMA.HeightWeight) {KA KC : Kern} (hKA : KA.Regular) (hKC : KC.Regular)
    {s : ℝ} (hs1 : s ≤ 1) (hlA : KA.LenLE s) (hlC : KC.LenLE s) {R M : ℕ} (hRM : R < M)
    (hdeg : ∀ r, R < r → ∀ u, KA.f r u = 0) (a c : ℝ → ℕ → ℝ) (CA CC : ℝ)
    (hA : ∀ᶠ T in atTop, CoefHyp KA s M CA T (a T)) (hC : ∀ᶠ T in atTop, CoefHyp KC s M CC T (c T))
    (hMV : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ a c : ℕ → ℝ,
      (∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) → (∀ n, c n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) →
      ∃ v : ℝ,
        HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
            star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) v ∧
        |v - w.kap1 * (T / (2 * Real.pi)) *
            (Real.log (T / (2 * Real.pi)) * S1 a c ⌊T ^ s⌋₊ - S2 a c ⌊T ^ s⌋₊)| ≤
          D * T * (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n ^ 2 + c n ^ 2) / n)) :
    MomentLimit w (fun T z => ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n : ℂ) * (n : ℂ) ^ (-z)) *
      star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c T n : ℂ) * (n : ℂ) ^ (-z))).re) (pairing KA KC) := by
  obtain ⟨D, hD0, hD⟩ := hMV
  obtain ⟨h1, h2⟩ := sigma_limits hKA hKC hs1 hlA hlC M a c CA CC hA hC
  obtain ⟨B, hB⟩ := flat_sum
  rw [pairing_eq_sum KC hRM hdeg]
  intro ε hε
  filter_upwards [hD, assemble w.kap1 _ _ (D * (CA * (CA * B) + CC * (CC * B))) _ _ h1 h2 ε hε, hA, hC,
    eventually_ge_atTop 2] with T hDT hasT hAT hCT hT
  have hT1 : (1 : ℝ) < T := by linarith
  obtain ⟨v, hv, hvb⟩ := hDT (a T) (c T) (hAT.supp_real hT1.le) (hCT.supp_real hT1.le)
  refine ⟨v, hv, hasT v (hvb.trans ?_)⟩
  have hBT := hB T hT _ (floor_rpow_le hT1.le hs1)
  have hE : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n ^ 2 + c T n ^ 2) / n ≤ CA * (CA * B) + CC * (CC * B) := by
    simp only [add_div, Finset.sum_add_distrib]
    exact add_le_add (hAT.sq_sum_le hT1 hs1 hBT) (hCT.sq_sum_le hT1 hs1 hBT)
  calc D * T * ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n ^ 2 + c T n ^ 2) / n ≤
      D * T * (CA * (CA * B) + CC * (CC * B)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hD0 (by linarith))
    _ = D * (CA * (CA * B) + CC * (CC * B)) * T := by ring

def cut (coef : ℕ → ℝ) (T h : ℝ) (n : ℕ) : ℝ := if n ∈ Finset.Icc 1 ⌊T ^ h⌋₊ then coef n else 0

theorem eval_cut (coef : ℕ → ℝ) {T h s : ℝ} (hT : 1 ≤ T) (hhs : h ≤ s) (z : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (cut coef T h n : ℂ) * (n : ℂ) ^ (-z) =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ h⌋₊, (coef n : ℂ) * (n : ℂ) ^ (-z) := by
  have hsub : Finset.Icc 1 ⌊T ^ h⌋₊ ⊆ Finset.Icc 1 ⌊T ^ s⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hT hhs))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [cut, if_pos hn]
  · intro n _ hn
    rw [cut, if_neg hn]
    simp

theorem lenLE_mono {K : Kern} {h s : ℝ} (hl : K.LenLE h) (hhs : h ≤ s) : K.LenLE s :=
  fun r u hu => (hl r u hu).trans hhs

theorem k3_injective {K : Kern} (hK : K.Regular) {T : ℝ} (coef : ℕ → ℝ)
    (k3 : ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i)))
    (r : ℕ) (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i)) := by
  set σ := Tuple.sort p
  have hmono : StrictMono (p ∘ σ) := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  have h := k3 r (p ∘ σ) hmono (fun i => hpr _)
  simp only [Function.comp_apply] at h
  rw [Equiv.prod_comp σ (fun i => p i), Equiv.prod_comp σ (fun i => un T (p i))] at h
  rw [h]
  congr 1
  exact hK.symm r σ (fun i => un T (p i))

theorem coefHyp_of {K : Kern} (hK : K.Regular) {h s : ℝ} (hhs : h ≤ s) (hl : K.LenLE h) {M R : ℕ}
    (hRM : R < M) {C T : ℝ} (hT : 1 < T) (coef : ℕ → ℝ)
    (k1 : ∀ n, coef n ≠ 0 → n.primeFactors.card ≤ R)
    (k2 : ∀ n, |coef n| ≤ C * ∏ p ∈ n.primeFactors, un T p)
    (k3 : ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))) :
    CoefHyp K s M C T (cut coef T h) := by
  have hC0 : 0 ≤ C := by
    have h1 := k2 1
    rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
    exact (abs_nonneg _).trans h1
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_, fun r p hp hpr => ?_⟩
  · unfold cut at hn
    split_ifs at hn with h1
    · rw [Finset.mem_Icc] at h1
      exact ⟨h1.1, h1.2.trans (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hT.le hhs))⟩
    · exact absurd rfl hn
  · unfold cut at hn
    split_ifs at hn
    · exact lt_of_le_of_lt (k1 n hn) hRM
    · exact absurd rfl hn
  · unfold cut
    split_ifs
    · exact k2 n
    · rw [abs_zero]
      exact mul_nonneg hC0 (prod_un_nonneg hT n)
  · have e := k3_injective hK coef k3 r p hp hpr
    unfold cut
    split_ifs with h1
    · exact e
    ·
      have hL : 0 < Real.log T := Real.log_pos hT
      have hpos := prod_tuple_pos hpr
      have hgt : T ^ h < ((∏ i, p i : ℕ) : ℝ) := by
        rw [Finset.mem_Icc, not_and_or] at h1
        rcases h1 with h1 | h1
        · omega
        · exact Nat.lt_of_floor_lt (not_le.mp h1)
      have hK0 : K.f r (fun i => un T (p i)) = 0 := by
        by_contra hne
        have hsum := hl r _ hne
        have hlog : ∑ i, un T (p i) = Real.log ((∏ i, p i : ℕ) : ℝ) / Real.log T := by
          rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero), Finset.sum_div]
          rfl
        rw [hlog, div_le_iff₀ hL] at hsum
        have h2 : Real.log (T ^ h) < Real.log ((∏ i, p i : ℕ) : ℝ) :=
          Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) h) hgt
        rw [Real.log_rpow (by linarith)] at h2
        linarith
      rw [hK0, mul_zero]

end Distinct67.WPB.MB
end
end Src_Distinct67_WPB_MeanB

section Src_Distinct67_WPB_WordKernel

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPB

theorem regular_dilate {K : Kern} (hK : K.Regular) {ψ : ℝ} (hψ : 0 < ψ) : (K.dilate ψ).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    exact ⟨R, fun r hr u => by simp [Kern.dilate, hR r hr]⟩
  reg r := by
    have hreg := hK.reg r
    have hdiv : (fun u : Fin r → ℝ => fun i => u i / ψ) = fun u => ψ⁻¹ • u := by
      funext u i; simp [div_eq_inv_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact measurable_const.mul (hreg.meas.comp (Measurable.of_eval fun i => by fun_prop))
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨|ψ⁻¹ ^ r| * C, fun u => by
        simp only [Kern.dilate, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)⟩
    · obtain ⟨R, hR⟩ := hreg.supp
      refine ⟨ψ * R, fun u hu i => ?_⟩
      have h1 : K.f r (fun i => u i / ψ) ≠ 0 := fun h => hu (by simp [Kern.dilate, h])
      obtain ⟨h2, h3⟩ := hR _ h1 i
      have e : u i = ψ * (u i / ψ) := by field_simp
      rw [e]
      exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩
    · have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin r → ℝ))
        (inv_ne_zero hψ.ne')).ae hreg.ae_cont
      filter_upwards [hq] with u hu
      have hc : ContinuousAt (fun u : Fin r → ℝ => ψ⁻¹ • u) u := (continuous_const_smul _).continuousAt
      have : (fun u : Fin r → ℝ => (K.dilate ψ).f r u) = fun u => ψ⁻¹ ^ r * K.f r (ψ⁻¹ • u) := by
        funext u
        have e := congrFun hdiv u
        simp only [Kern.dilate]
        rw [e]
      show ContinuousAt (fun u => (K.dilate ψ).f r u) u
      rw [this]
      exact continuousAt_const.mul (hu.comp hc)
  symm r σ u := by
    simp only [Kern.dilate]
    congr 1
    exact hK.symm r σ (fun i => u i / ψ)

end Distinct67.WPB

namespace Distinct67.WPB.WK

theorem primeFactors_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    (∏ i, p i).primeFactors = Finset.univ.image p := by
  classical
  have e : ∏ i, p i = ∏ x ∈ Finset.univ.image p, x := by
    rw [Finset.prod_image (fun a _ b _ h => hp h)]
  rw [e]
  exact Nat.primeFactors_prod fun q hq => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact hpr i

theorem prod_tuple_ne_zero {r : ℕ} (p : Fin r → ℕ) (hpr : ∀ i, (p i).Prime) : ∏ i, p i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (hpr i).ne_zero

theorem card_eq_of_prod_eq {r d : ℕ} (p : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime)
    (q : Fin d → ℕ) (hq : StrictMono q) (hqr : ∀ i, (q i).Prime) (h : ∏ i, q i = ∏ i, p i) : d = r := by
  classical
  have h1 := congrArg Finset.card (primeFactors_tuple q hq.injective hqr)
  have h2 := congrArg Finset.card (primeFactors_tuple p hp.injective hpr)
  rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin] at h2
  rw [← h1, ← h2, h]

theorem eq_of_prod_eq {r : ℕ} (p q : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime)
    (hq : StrictMono q) (hqr : ∀ i, (q i).Prime) (h : ∏ i, q i = ∏ i, p i) : q = p := by
  classical
  set s := (∏ i, p i).primeFactors
  have hs : s = Finset.univ.image p := primeFactors_tuple p hp.injective hpr
  have hs' : s = Finset.univ.image q := by
    simp only [s]; rw [← h]; exact primeFactors_tuple q hq.injective hqr
  have hc : s.card = r := by
    rw [hs, Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  rw [Finset.orderEmbOfFin_unique hc (f := p)
      (fun x => by rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) hp,
    Finset.orderEmbOfFin_unique hc (f := q)
      (fun x => by rw [hs']; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) hq]

theorem prod_orderEmb {M : Type*} [CommMonoid M] {r : ℕ} (S : Finset (Fin r)) (g : Fin r → M) :
    ∏ j : Fin S.card, g (S.orderEmbOfFin rfl j) = ∏ i ∈ S, g i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.prod_map]
  rfl

theorem sum_orderEmb {M : Type*} [AddCommMonoid M] {r : ℕ} (S : Finset (Fin r)) (g : Fin r → M) :
    ∑ j : Fin S.card, g (S.orderEmbOfFin rfl j) = ∑ i ∈ S, g i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl

theorem dvd_prod_iff {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (S : Finset (Fin r)) (i : Fin r) : p i ∣ ∏ j ∈ S, p j ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hdvd⟩ := ((Nat.prime_iff.mp (hpr i)).dvd_finsetProd_iff p).mp h
    have := (Nat.prime_dvd_prime_iff_eq (hpr i) (hpr j)).mp hdvd
    rwa [hp this]
  · intro h
    exact Finset.dvd_prod_of_mem p h

theorem sum_divisorsAntidiagonal_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) (F : ℕ → ℕ → ℝ) :
    ∑ x ∈ (∏ i, p i).divisorsAntidiagonal, F x.1 x.2 =
      ∑ S : Finset (Fin r), F (∏ i ∈ S, p i) (∏ i ∈ Sᶜ, p i) := by
  classical
  have hn := prod_tuple_ne_zero p hpr
  symm
  refine Finset.sum_nbij' (fun S => (∏ i ∈ S, p i, ∏ i ∈ Sᶜ, p i))
    (fun x => Finset.univ.filter (fun i => p i ∣ x.1)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Finset.prod_mul_prod_compl S p, hn⟩
  · intro _ _; exact Finset.mem_univ _
  · intro S _
    ext i
    simp [dvd_prod_iff p hp hpr]
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hxy, -⟩ := hx
    set S := Finset.univ.filter (fun i => p i ∣ x.1)
    have h1 : ∏ i ∈ S, p i ∣ x.1 := by
      rw [show ∏ i ∈ S, p i = ∏ a ∈ S.image p, a from
        (Finset.prod_image (f := fun a : ℕ => a) (fun a _ b _ h => hp h)).symm]
      refine Finset.prod_primes_dvd _ (fun a ha => ?_) (fun a ha => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact Nat.prime_iff.mp (hpr i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hi).2
    have h2 : ∏ i ∈ Sᶜ, p i ∣ x.2 := by
      rw [show ∏ i ∈ Sᶜ, p i = ∏ a ∈ Sᶜ.image p, a from
        (Finset.prod_image (f := fun a : ℕ => a) (fun a _ b _ h => hp h)).symm]
      refine Finset.prod_primes_dvd _ (fun a ha => ?_) (fun a ha => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact Nat.prime_iff.mp (hpr i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        have hi' : ¬ p i ∣ x.1 := by simpa [S] using hi
        have hdvd : p i ∣ x.1 * x.2 := by
          rw [hxy]; exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        exact ((Nat.Prime.dvd_mul (hpr i)).mp hdvd).resolve_left hi'
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    have hprod : (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) ≠ 0 := by
      rw [Finset.prod_mul_prod_compl]; exact hn
    have hcd : c * d = 1 := by
      have : (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * (c * d) = (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * 1 := by
        calc (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * (c * d)
              = ((∏ i ∈ S, p i) * c) * ((∏ i ∈ Sᶜ, p i) * d) := by ring
          _ = x.1 * x.2 := by rw [← hc, ← hd]
          _ = (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * 1 := by rw [hxy, mul_one, Finset.prod_mul_prod_compl]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hprod) this
    have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_right hcd
    have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left hcd
    ext
    · simp [hc, hc1]
    · simp [hd, hd1]
  · intro S _; rfl

theorem word_kern_cons (L : Letter) (W : Word) : Word.kern (L ::ₘ W) = L.kern * W.kern := by
  simp [Word.kern]

theorem word_kern_zero : Word.kern 0 = 1 := by simp [Word.kern]

theorem word_len_cons (L : Letter) (W : Word) : Word.len (L ::ₘ W) = L.len + W.len := by
  simp [Word.len]

theorem word_len_zero : Word.len 0 = 0 := by simp [Word.len]

theorem single_f_ne {d r : ℕ} (F : (Fin d → ℝ) → ℝ) (h : r ≠ d) (u : Fin r → ℝ) :
    (Kern.single d F).f r u = 0 := by
  simp [Kern.single, h]

theorem single_f_self {d : ℕ} (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : (Kern.single d F).f d u = F u := by
  simp [Kern.single]

theorem letter_kern_deg (L : Letter) : ∀ r, letterDeg L < r → ∀ u, L.kern.f r u = 0 := by
  intro r hr u
  cases L with
  | J σ h =>
    simp only [letterDeg] at hr
    simp only [Letter.kern]
    exact single_f_ne _ (by omega) u
  | A d K h =>
    simp only [letterDeg] at hr
    simp only [Letter.kern]
    exact single_f_ne _ (by omega) u

theorem kern_deg (W : Word) : ∀ r, wordDeg W < r → ∀ u, W.kern.f r u = 0 := by
  induction W using Multiset.induction_on with
  | empty =>
    intro r hr u
    rw [word_kern_zero, Kern.one_f, if_neg (by simp at hr; omega)]
  | cons L W ih =>
    intro r hr u
    rw [wordDeg_cons] at hr
    rw [word_kern_cons, Kern.mul_f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h
    by_cases hS : letterDeg L < S.card
    · rw [letter_kern_deg L _ hS, zero_mul]
    · rw [ih _ (by omega), mul_zero]

theorem restrict_sum {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    ∑ j, Kern.restrict u S j = ∑ i ∈ S, u i :=
  sum_orderEmb S u

theorem lenLE_mul {K L : Kern} {a b : ℝ} (hK : K.LenLE a) (hL : L.LenLE b) : (K * L).LenLE (a + b) := by
  intro r u hu
  rw [Kern.mul_f] at hu
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 := hK _ _ (left_ne_zero_of_mul hS)
  have h2 := hL _ _ (right_ne_zero_of_mul hS)
  rw [restrict_sum] at h1 h2
  rw [← Finset.sum_add_sum_compl S u]
  linarith

theorem lenLE_one : (1 : Kern).LenLE 0 := by
  intro r u hu
  rw [Kern.one_f] at hu
  split_ifs at hu with h
  · subst h; rw [Finset.univ_eq_empty, Finset.sum_empty]
  · exact absurd rfl hu

theorem lenLE_dilate {K : Kern} {h ψ : ℝ} (hK : K.LenLE h) (hψ : 0 < ψ) : (K.dilate ψ).LenLE (ψ * h) := by
  intro r u hu
  have h0 : K.f r (fun i => u i / ψ) ≠ 0 := fun h0 => hu (by simp [Kern.dilate, h0])
  have := hK _ _ h0
  rw [← Finset.sum_div, div_le_iff₀ hψ] at this
  linarith

theorem letter_lenLE {L : Letter} (hL : L.Regular) : L.kern.LenLE L.len := by
  intro r u hu
  cases L with
  | J σ h =>
    simp only [Letter.kern] at hu
    obtain ⟨-, -, -, hs⟩ := hL
    by_cases hr : r = 1
    · subst hr
      rw [single_f_self] at hu
      simpa [Letter.len] using (hs _ hu).2
    · exact absurd (single_f_ne _ hr u) hu
  | A d K h =>
    simp only [Letter.kern] at hu
    obtain ⟨-, -, -, -, -, hs⟩ := hL
    by_cases hr : r = d
    · subst hr
      rw [single_f_self] at hu
      simpa [Letter.len] using (hs _ hu).2
    · exact absurd (single_f_ne _ hr u) hu

theorem word_lenLE (W : Word) (hW : W.Regular) : W.kern.LenLE W.len := by
  induction W using Multiset.induction_on with
  | empty => rw [word_kern_zero, word_len_zero]; exact lenLE_one
  | cons L W ih =>
    rw [word_kern_cons, word_len_cons]
    exact lenLE_mul (letter_lenLE (hW L (Multiset.mem_cons_self L W)))
      (ih fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL'))

theorem mem_primeTuples {d : ℕ} {X : ℝ} {q : Fin d → ℕ} :
    q ∈ primeTuples d X ↔ (∀ i, (q i).Prime) ∧ StrictMono q ∧ ((∏ i, q i : ℕ) : ℝ) ≤ X := by
  unfold primeTuples
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => (Finset.mem_filter.mp (h1 i)).2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(h1 i).one_lt.le, ?_⟩, h1 i⟩, h2, h3⟩
    have hle : q i ≤ ∏ j, q j :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_tuple_ne_zero q h1)) (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    exact Nat.le_floor ((Nat.cast_le.mpr hle).trans h3)

theorem vonMangoldt_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (hr : r ≠ 1) : ArithmeticFunction.vonMangoldt (∏ i, p i) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one,
    primeFactors_tuple p hp hpr, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  exact hr

theorem sum_un {r : ℕ} (T : ℝ) (p : Fin r → ℕ) (hpr : ∀ i, (p i).Prime) :
    ∑ i, un T (p i) = Real.log ((∏ i, p i : ℕ) : ℝ) / Real.log T := by
  simp only [un]
  rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero)]

theorem lt_un {T ψ h : ℝ} (hT : 1 < T) {n : ℕ} (hn : T ^ (ψ * h) < (n : ℝ)) : ψ * h < un T n := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hX : 0 < T ^ (ψ * h) := Real.rpow_pos_of_pos hT0 _
  have h1 := Real.log_lt_log hX hn
  rw [Real.log_rpow hT0] at h1
  unfold un
  rw [lt_div_iff₀ hlogT]
  exact h1

theorem letter_k3 (ψ : ℝ) (hψ : 0 < ψ) (L : Letter) (hL : L.Regular) (T : ℝ) (hT : 1 < T) (r : ℕ)
    (p : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) :
    letterAF ψ T L (∏ i, p i) = (∏ i, un T (p i)) * (L.kern.dilate ψ).f r (fun i => un T (p i)) := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  cases L with
  | J σ h =>
    obtain ⟨-, -, -, hs⟩ := hL
    simp only [letterAF_apply, letterCoef, Letter.kern, Kern.dilate]
    by_cases hr : r = 1
    · subst hr
      rw [single_f_self]
      simp only [Fin.prod_univ_one]
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hpr 0)]
      have hX : 0 ≤ T ^ (ψ * h) := (Real.rpow_pos_of_pos hT0 _).le
      split_ifs with hmem
      · simp only [un]
        ring
      · have hlt : T ^ (ψ * h) < (p 0 : ℝ) := by
          rw [Finset.mem_Icc, not_and_or] at hmem
          rcases hmem with h1 | h1
          · exact absurd (hpr 0).one_lt.le h1
          · exact (Nat.floor_lt hX).mp (not_le.mp h1)
        have h2 := lt_un hT hlt
        have h3 : σ (un T (p 0) / ψ) = 0 := by
          by_contra hne
          have := (hs _ hne).2
          rw [div_le_iff₀ hψ] at this
          linarith
        simp [h3]
    · rw [single_f_ne _ hr, vonMangoldt_tuple p hp.injective hpr hr]
      simp
  | A d K h =>
    obtain ⟨-, -, -, -, -, hs⟩ := hL
    simp only [letterAF_apply, letterCoef, Letter.kern, Kern.dilate]
    by_cases hrd : r = d
    · subst hrd
      rw [single_f_self]
      by_cases hX : ((∏ i, p i : ℕ) : ℝ) ≤ T ^ (ψ * h)
      · have hmem : p ∈ (primeTuples r (T ^ (ψ * h))).filter (fun q => ∏ i, q i = ∏ i, p i) :=
          Finset.mem_filter.mpr ⟨mem_primeTuples.mpr ⟨hpr, hp, hX⟩, rfl⟩
        rw [Finset.sum_eq_single_of_mem p hmem]
        intro q hq hqp
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqr, hqm, -⟩ := mem_primeTuples.mp hq1
        exact absurd (eq_of_prod_eq p q hp hpr hqm hqr hq2) hqp
      · have h0 : K (fun i => un T (p i) / ψ) = 0 := by
          by_contra hne
          have h1 := (hs _ hne).2
          rw [← Finset.sum_div, div_le_iff₀ hψ, sum_un T p hpr] at h1
          have h2 := lt_un (n := ∏ i, p i) hT (not_le.mp hX)
          unfold un at h2
          linarith
        rw [h0, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqr, hqm, hq3⟩ := mem_primeTuples.mp hq1
        have := eq_of_prod_eq p q hp hpr hqm hqr hq2
        subst this
        exact absurd hq3 hX
    · rw [single_f_ne _ hrd, mul_zero, mul_zero]
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqr, hqm, -⟩ := mem_primeTuples.mp hq1
      exact absurd (card_eq_of_prod_eq p hp hpr q hqm hqr hq2).symm hrd

theorem word_k3 (ψ : ℝ) (hψ : 0 < ψ) (T : ℝ) (hT : 1 < T) (W : Word) (hW : W.Regular) :
    ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      wordAF ψ T W (∏ i, p i) = (∏ i, un T (p i)) * (W.kern.dilate ψ).f r (fun i => un T (p i)) := by
  induction W using Multiset.induction_on with
  | empty =>
    intro r p hp hpr
    rw [wordAF_zero, ArithmeticFunction.one_apply, word_kern_zero]
    simp only [Kern.dilate, Kern.one_f]
    by_cases hr : r = 0
    · subst hr
      simp
    · have hne : ∏ i, p i ≠ 1 := by
        intro h1
        have hd : p ⟨0, Nat.pos_of_ne_zero hr⟩ ∣ ∏ i, p i := Finset.dvd_prod_of_mem p (Finset.mem_univ _)
        rw [h1, Nat.dvd_one] at hd
        exact (hpr _).ne_one hd
      rw [if_neg hne, if_neg hr, mul_zero, mul_zero]
  | cons L W ih =>
    intro r p hp hpr
    have hL : L.Regular := hW L (Multiset.mem_cons_self L W)
    have hW' : Word.Regular W := fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL')
    rw [wordAF_cons, ArithmeticFunction.mul_apply,
      sum_divisorsAntidiagonal_tuple p hp.injective hpr (fun x y => letterAF ψ T L x * wordAF ψ T W y),
      word_kern_cons, Kern.dilate_mul, Kern.mul_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← prod_orderEmb S p, ← prod_orderEmb Sᶜ p,
      letter_k3 ψ hψ L hL T hT S.card (fun j => p (S.orderEmbOfFin rfl j))
        (hp.comp (S.orderEmbOfFin rfl).strictMono) (fun j => hpr _),
      ih hW' Sᶜ.card (fun j => p (Sᶜ.orderEmbOfFin rfl j))
        (hp.comp (Sᶜ.orderEmbOfFin rfl).strictMono) (fun j => hpr _),
      prod_orderEmb S (fun i => un T (p i)), prod_orderEmb Sᶜ (fun i => un T (p i)),
      ← Finset.prod_mul_prod_compl S (fun i => un T (p i))]
    unfold Kern.restrict
    ring

end Distinct67.WPB.WK

namespace Distinct67.WPB

open WK

theorem word_kern_dilate_regular (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) : (W.kern.dilate ψ).Regular :=
  regular_dilate (Word.kern_regular hW) hψ

theorem word_kern_deg (ψ : ℝ) (W : Word) : ∀ r, wordDeg W < r → ∀ u, (W.kern.dilate ψ).f r u = 0 := by
  intro r hr u
  simp only [Kern.dilate]
  rw [kern_deg W r hr, mul_zero]

theorem word_kern_lenLE (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) : (W.kern.dilate ψ).LenLE (ψ * W.len) :=
  lenLE_dilate (word_lenLE W hW) hψ

theorem wordAF_k3 (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) (T : ℝ) (hT : 1 < T) (r : ℕ) (p : Fin r → ℕ)
    (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) :
    wordAF ψ T W (∏ i, p i) = (∏ i, un T (p i)) * (W.kern.dilate ψ).f r (fun i => un T (p i)) :=
  word_k3 ψ hψ T hT W hW r p hp hpr

end Distinct67.WPB
end
end Src_Distinct67_WPB_WordKernel

section Src_Distinct67_MeanValue

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

structure DPoly where
  coef : ℝ → ℕ → ℝ
  len : ℝ

def DPoly.eval (A : DPoly) (T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ A.len⌋₊, (A.coef T n : ℂ) * (n : ℂ) ^ (-s)

structure DPoly.HasKernel (A : DPoly) (K : Kern) (R : ℕ) : Prop where
  deg : ∀ r, R < r → ∀ u, K.f r u = 0
  klen : K.LenLE A.len
  k1 : ∀ T n, A.coef T n ≠ 0 → n.primeFactors.card ≤ R
  k2 : ∃ C : ℝ, ∀ T, 1 < T → ∀ n, |A.coef T n| ≤ C * ∏ p ∈ n.primeFactors, un T p
  k3 : ∀ T, 1 < T → ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
    A.coef T (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))

def sigma1 (a c : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, a n * c n / n

def sigma2 (a c : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt l / (l * n) * (a (l * n) * c n + a n * c (l * n))

namespace WPB

theorem cpow_neg_eq_conj_phase (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n)
    (z : Zeta23.zetaZeroConfig.carrier) :
    (n : ℂ) ^ (-(z : ℂ)) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (TMA.phase T 1 (z : ℂ) (TMA.lamOf T 1 n)) := by
  rw [BHB.Red.natCast_cpow_neg_zero hRH hn z]
  congr 1
  unfold TMA.phase TMA.lamOf
  rw [← Complex.exp_conj]
  congr 1
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have h : (1 * Real.log T * (z : ℂ).im * (Real.log n / (1 * Real.log T)) : ℝ) =
      (z : ℂ).im * Real.log n := by
    field_simp
  rw [h, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem dirichlet_eq_conj_polynomial (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℝ) (z : Zeta23.zetaZeroConfig.carrier) :
    ∑ n ∈ S, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ)) =
      starRingEnd ℂ (FejerPrimeMoments.polynomial S (fun n => a n / Real.sqrt n) T 1 z) := by
  unfold FejerPrimeMoments.polynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cpow_neg_eq_conj_phase hRH hT (hS n hn) z, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem re_conj_mul_star_conj (x y : ℂ) :
    (starRingEnd ℂ x * star (starRingEnd ℂ y)).re = (x * starRingEnd ℂ y).re := by
  simp [Complex.mul_re]

theorem sqrt_coeff_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (A B L : ℝ) :
    A / Real.sqrt ((m * k : ℕ) : ℝ) * (B / Real.sqrt m) * (L / Real.sqrt k) = L / (k * m) * (A * B) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.mul_self_sqrt hm'.le
  have h2 := Real.mul_self_sqrt hk'.le
  rw [Nat.cast_mul, Real.sqrt_mul hm'.le, div_mul_div_comm, div_mul_div_comm]
  have h3 : Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k = m * k := by
    calc Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k
        = (Real.sqrt m * Real.sqrt m) * (Real.sqrt k * Real.sqrt k) := by ring
      _ = m * k := by rw [h1, h2]
  rw [h3]
  ring

theorem divisorMass_sum (a c : ℕ → ℝ) {X K : ℕ} (hXK : X ≤ K)
    (ha : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X) (hc : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m = sigma2 a c X := by
  have ha0 : ∀ n, X < n → a n = 0 := fun n hn => by
    by_contra h; have := (ha n h).2; omega
  have hc0 : ∀ n, X < n → c n = 0 := fun n hn => by
    by_contra h; have := (hc n h).2; omega
  set S := Finset.Icc 1 X
  have hsub : Finset.Icc 2 X ⊆ Finset.Icc 2 K := Finset.Icc_subset_Icc le_rfl hXK

  have hsplit : ∀ n m, a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m =
      (∑ k ∈ Finset.Icc 2 K, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) +
      ∑ k ∈ Finset.Icc 2 K, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0 := by
    intro n m
    unfold FejerPrimeMoments.divisorMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  unfold sigma2
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  ·
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm]
    have hin : ∀ m ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ n ∈ S, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        a (m * k) / Real.sqrt ((m * k : ℕ) : ℝ) * (c m / Real.sqrt m) * TMA.lamCoeff k := by
      intro m _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · have : X < m * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [ha0 _ this]; ring
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => hin m hm k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hm1 hk1, mul_comm m k]
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [ha0 (m * k) (by nlinarith)]; ring
  ·
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm]
    have hin : ∀ n ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ m ∈ S, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        c (n * k) / Real.sqrt ((n * k : ℕ) : ℝ) * (a n / Real.sqrt n) * TMA.lamCoeff k := by
      intro n _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · ring
      · have : X < n * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [hc0 _ this]; ring
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => hin n hn k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hn1 hk1, mul_comm n k]
      ring
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hc0 (n * k) (by nlinarith)]; ring

end WPB

theorem mean_value_a (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ a c : ℕ → ℝ,
      (∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) → (∀ n, c n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) →
      ∃ v : ℝ,
        HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
            star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) v ∧
        |v - w.kap1 * (T / (2 * π)) *
            (Real.log (T / (2 * π)) * sigma1 a c ⌊T ^ s⌋₊ - sigma2 a c ⌊T ^ s⌋₊)| ≤
          D * T * (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n ^ 2 + c n ^ 2) / n) := by
  obtain ⟨D, hD, h⟩ := PairMoments.hermitian_two hRH w hs hs'
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hT hT1 a c ha hc
  set X := ⌊T ^ s⌋₊ with hXdef
  have hS : BHB.Krange s T = Finset.Icc 1 X := rfl
  have hS1 : ∀ n ∈ Finset.Icc 1 X, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  have ha' : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(ha n hn).1, Nat.le_floor (ha n hn).2⟩
  have hc' : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(hc n hn).1, Nat.le_floor (hc n hn).2⟩
  have hXK : X ≤ TMA.Nmax T 1 := by
    unfold TMA.Nmax
    apply Nat.floor_le_floor
    rw [Real.rpow_one]
    have : T ^ s ≤ T := by
      calc T ^ s ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hs'.le
        _ = T := Real.rpow_one T
    linarith
  obtain ⟨v, hv, hb⟩ := hT (Finset.Icc 1 X) (Finset.Icc 1 X) hS.le hS.le
    (fun n => a n / Real.sqrt n) (fun n => c n / Real.sqrt n)
  refine ⟨v, ?_, ?_⟩
  · have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
        ((∑ n ∈ Finset.Icc 1 X, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
          star (∑ n ∈ Finset.Icc 1 X, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) =
        fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          (FejerPrimeMoments.polynomial (Finset.Icc 1 X) (fun n => a n / Real.sqrt n) T 1 (z : ℂ) *
            (starRingEnd ℂ) (FejerPrimeMoments.polynomial (Finset.Icc 1 X)
              (fun n => c n / Real.sqrt n) T 1 (z : ℂ))).re := by
      funext z
      rw [WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 a z,
        WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 c z, WPB.re_conj_mul_star_conj]
    rw [hfun]
    exact hv
  · have hmain : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * PairMoments.kzero w T n m =
        w.kap1 * (T / (2 * π)) * (Real.log (T / (2 * π)) * sigma1 a c X - sigma2 a c X) := by
      rw [← WPB.divisorMass_sum a c hXK ha' hc']
      unfold PairMoments.kzero sigma1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [Finset.sum_congr rfl fun n hn => Finset.sum_ite_eq (Finset.Icc 1 X) n _]
      simp only [Finset.mem_Icc]
      rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Icc.mp hn)]
      have hsq : ∀ n ∈ Finset.Icc 1 X, a n / Real.sqrt n * (c n / Real.sqrt n) = a n * c n / n := by
        intro n _
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [← hsq n hn]
        ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    have henergy : ∑ n ∈ Finset.Icc 1 X, (a n / Real.sqrt n) ^ 2 +
        ∑ m ∈ Finset.Icc 1 X, (c m / Real.sqrt m) ^ 2 =
        ∑ n ∈ Finset.Icc 1 X, (a n ^ 2 + c n ^ 2) / n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), add_div]
    rw [← hmain, ← henergy]
    exact hb

theorem mean_value_b (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (A C : DPoly) (KA KC : Kern) (RA RC : ℕ)
    (hA : A.HasKernel KA RA) (hC : C.HasKernel KC RC) (hKA : KA.Regular) (hKC : KC.Regular)
    (hlA : A.len < 1) (hlC : C.len < 1) :
    MomentLimit w (fun T z => (A.eval T z * star (C.eval T z)).re) (pairing KA KC) := by
  set s : ℝ := max (max A.len C.len) (1 / 2) with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs1 : s < 1 := max_lt (max_lt hlA hlC) (by norm_num)
  have hAs : A.len ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hCs : C.len ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨CA, hCA⟩ := hA.k2
  obtain ⟨CC, hCC⟩ := hC.k2
  have hHA : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KA s (RA + RC + 1) CA T (WPB.MB.cut (A.coef T) T A.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKA hAs hA.klen (by omega) hT (A.coef T) (hA.k1 T) (hCA T hT) (hA.k3 T hT)
  have hHC : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KC s (RA + RC + 1) CC T (WPB.MB.cut (C.coef T) T C.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKC hCs hC.klen (by omega) hT (C.coef T) (hC.k1 T) (hCC T hT) (hC.k3 T hT)
  refine WPB.MB.momentLimit_congr_ev (WPB.MB.momentLimit_of_coef w hKA hKC hs1.le
    (WPB.MB.lenLE_mono hA.klen hAs) (WPB.MB.lenLE_mono hC.klen hCs) (R := RA) (by omega) hA.deg
    (fun T => WPB.MB.cut (A.coef T) T A.len) (fun T => WPB.MB.cut (C.coef T) T C.len) CA CC hHA hHC
    (mean_value_a hRH w hs0 hs1)) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT z
  rw [WPB.MB.eval_cut (A.coef T) hT hAs, WPB.MB.eval_cut (C.coef T) hT hCs]
  rfl

namespace WPB

open scoped Pointwise

theorem setIntegral_Ici_comp_smul {n : ℕ} (g : (Fin n → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ici (0 : Fin n → ℝ), g (c • x) = (c ^ n)⁻¹ * ∫ x in Set.Ici (0 : Fin n → ℝ), g x := by
  have hset : c • Set.Ici (0 : Fin n → ℝ) = Set.Ici 0 := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).mp (h i)
    · intro h i
      exact mul_nonneg (inv_nonneg.mpr hc.le) (h i)
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hc, Module.finrank_fin_fun, smul_eq_mul, hset]

theorem pairT1_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (u : Fin r → ℝ) :
    pairT1 (A.dilate ψ) (C.dilate ψ) r u = ψ⁻¹ ^ r * pairT1 A C r (ψ⁻¹ • u) := by
  have hu : (fun i => u i / ψ) = ψ⁻¹ • u := by funext i; simp [div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • u) i = ψ⁻¹ ^ r * ∏ i, u i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT1, Kern.dilate, hu, hp]
  ring

theorem pairT2_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (w : Fin (r + 1) → ℝ) :
    pairT2 (A.dilate ψ) (C.dilate ψ) r w = ψ⁻¹ ^ r * pairT2 A C r (ψ⁻¹ • w) := by
  have hw : (fun i => w i / ψ) = ψ⁻¹ • w := by funext i; simp [div_eq_inv_mul]
  have hiw : (fun i => Fin.init w i / ψ) = Fin.init (ψ⁻¹ • w) := by
    funext i; simp [Fin.init, div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • w) i = ψ⁻¹ ^ (r + 1) * ∏ i, w i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT2, Kern.dilate, hw, hiw, hp]
  ring

theorem integral_pairT1_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (A.dilate ψ) (C.dilate ψ) r u =
      ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u := by
  simp only [pairT1_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT1 A C r) (inv_pos.mpr hψ), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hψ.ne')), one_mul]

theorem integral_pairT2_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (A.dilate ψ) (C.dilate ψ) r w =
      ψ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w := by
  simp only [pairT2_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT2 A C r) (inv_pos.mpr hψ), ← mul_assoc]
  congr 1
  rw [inv_pow ψ (r + 1), inv_inv, pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hψ.ne', one_pow, one_mul]

end WPB

theorem pairing_dilate_affine (A C : Kern) (hA : A.Regular) (hC : C.Regular) :
    ∃ a b : ℝ, ∀ ψ : ℝ, 0 < ψ → pairing (A.dilate ψ) (C.dilate ψ) = a + b * ψ := by
  obtain ⟨R, hR⟩ := hA.deg
  set x : ℕ → ℝ := fun r => (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u with hxdef
  set y : ℕ → ℝ := fun r =>
    -((r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w) with hydef
  have hx : Summable x := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun u => pairT1 A C r u) = fun _ => 0 := funext fun u => by simp [pairT1, hR r hr' u]
    simp only [hxdef, h0, integral_zero, mul_zero]
  have hy : Summable y := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun w => pairT2 A C r w) = fun _ => 0 := funext fun w => by
      simp [pairT2, hR r hr', hR (r + 1) (by omega) w]
    simp only [hydef, h0, integral_zero, mul_zero, neg_zero]
  refine ⟨∑' r, x r, ∑' r, y r, fun ψ hψ => ?_⟩
  have hterm : ∀ r, pairTerm (A.dilate ψ) (C.dilate ψ) r = x r + y r * ψ := by
    intro r
    simp only [pairTerm, WPB.integral_pairT1_dilate A C hψ, WPB.integral_pairT2_dilate A C hψ, hxdef, hydef]
    ring
  unfold pairing
  rw [tsum_congr hterm, hx.tsum_add (hy.mul_right ψ), tsum_mul_right]

namespace WPB

def wordPoly (ψ : ℝ) (W : Word) : DPoly := ⟨fun T n => wordAF ψ T W n, ψ * W.len⟩

theorem wordPoly_eval (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) : (wordPoly ψ W).eval T s = W.eval ψ T s :=
  (word_eval_eq ψ T hT W s).symm

theorem wordPoly_hasKernel {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    (wordPoly ψ W).HasKernel (W.kern.dilate ψ) (wordDeg W) where
  deg := word_kern_deg ψ W
  klen := word_kern_lenLE ψ hψ W hW
  k1 := fun T n hn => wordAF_primeFactors ψ T W n hn
  k2 := wordAF_bound ψ hψ hψ1 W hW hl
  k3 := fun T hT r p hp hpr => wordAF_k3 ψ hψ W hW T hT r p hp hpr

end WPB

theorem word_mean (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A C : Word) (hA : A.Regular) (hC : C.Regular) (hlA : A.len ≤ 1) (hlC : C.len ≤ 1) :
    MomentLimit w (fun T z => (A.eval ψ T z * star (C.eval ψ T z)).re)
      (pairing (A.kern.dilate ψ) (C.kern.dilate ψ)) := by
  have hlen : ∀ W : Word, W.len ≤ 1 → ψ * W.len < 1 := fun W hW =>
    (mul_le_mul_of_nonneg_left hW hψ.le).trans_lt (by linarith)
  have h := mean_value_b hRH w (WPB.wordPoly ψ A) (WPB.wordPoly ψ C) (A.kern.dilate ψ) (C.kern.dilate ψ)
    (WPB.wordDeg A) (WPB.wordDeg C) (WPB.wordPoly_hasKernel hψ hψ1.le A hA hlA)
    (WPB.wordPoly_hasKernel hψ hψ1.le C hC hlC) (WPB.word_kern_dilate_regular ψ hψ A hA)
    (WPB.word_kern_dilate_regular ψ hψ C hC) (hlen A hlA) (hlen C hlC)
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  refine ⟨v, ?_, hb⟩
  simpa only [WPB.wordPoly_eval ψ T hT] using hv

end Distinct67
end
end Src_Distinct67_MeanValue

section Src_Distinct67_WPC_Transport

open Lean Elab Command Meta Term

namespace Distinct67.WPC.Transport

def pre : Name := `Distinct67.WPC

def tapType : Expr := .const `Distinct67.WPC.Tap []

def bases : List Name :=
  [`BHB.Ppoly, `BHB.MT.dPpoly, `BHB.MT.PPpoly, `BHB.MTP.LR2.SPpoly, `BHB.cM, `BHB.cP, `BHB.c2, `BHB.c1,
   `BHB.MTP.leadPoly, `BHB.MTP.Xi, `BHB.M2.kap, `BHB.MTP.AQ.GA2, `Distinct67.WPCSrc.ddPpoly]

def inBHB (env : Environment) (n : Name) : Bool :=
  !(`Distinct67.WPC).isPrefixOf n &&
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `BHB || (`Distinct67.WPC).isPrefixOf m || m == `Solution.Candidate || (`Submission.PublicKnausgard).isPrefixOf m
  | none => true

def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inBHB env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then

        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}

def subst (env : Environment) (g : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) g) else none
    | _ => none

def gfv : Expr := .fvar ⟨`_distinct67_wpc_tap⟩

def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `g tapType ((subst env gfv e).abstract #[gfv]) .default

def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `g tapType ((subst env gfv e).abstract #[gfv]) .default

structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]

partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>

    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore

elab "#gt_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")

elab "#gt_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 150}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")

def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)

elab "#gt_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"

elab "gt_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)

elab "gt_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))

end Distinct67.WPC.Transport
end Src_Distinct67_WPC_Transport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

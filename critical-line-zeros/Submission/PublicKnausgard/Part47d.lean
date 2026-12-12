/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47c
section Src_Distinct67_MatrixIneq
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
variable {ν : ℕ}
theorem loc_smooth (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (x : ι → Loc nL) (hx : ∀ i, lpLenLE L (x i).p 1)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) :=
  WPA.loc_smooth_aux hRH w W hψ hψ1 L hL ι x hx H hH μ χ hχ hχμ
theorem Jwin_eq_letter (W : Fin ν → Window) (j k : Fin ν) (hreal : ∀ u, (phiW W 1 j k u).im = 0)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Jwin W ψ T j k s = (Letter.J (fun u => if 0 < u then (phiW W 1 j k u).re else 0) 1).eval ψ T s :=
  Jwin_eq_letter_aux W j k hreal hψ hψ1 hT s
theorem witness_expand {n : ℕ} (hn : 1 ≤ n) (W : Fin ν → Window) (j k : Fin ν) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n)
    (hj : (W j).g = stepG ((a : ℝ) / n)) (hk : (W k).g = stepG ((b : ℝ) / n))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s =
      ∑ m ∈ Finset.range n,
          ((max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) : ℝ) : ℂ) * (hatLetter n m).eval ψ T s -
        ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) :=
  witness_expand_aux hn W j k ha ha' hb hb' hj hk hψ hψ1 hT s
theorem half_relation {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    {T : ℝ} (hT : 1 < T) (s : ℂ) :
    letterY.eval ψ T s - 2 * letterX.eval ψ T s =
      ∑ m ∈ Finset.range (n / 2), ((1 - 2 * (m : ℝ) / n : ℝ) : ℂ) * (hatLetter n m).eval ψ T s :=
  half_relation_aux hn heven hψ hψ1 hT s
end Distinct67
end
end Src_Distinct67_MatrixIneq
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

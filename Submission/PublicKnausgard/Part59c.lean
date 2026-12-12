/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59b
section Src_Distinct67_WPF_MomJSInt
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MJ
def evalP (p : List ℤ) (t : ℝ) : ℝ := p.foldr (fun a acc => (a : ℝ) + t * acc) 0
theorem evalP_nil (t : ℝ) : evalP [] t = 0 := rfl
theorem evalP_cons (a : ℤ) (p : List ℤ) (t : ℝ) : evalP (a :: p) t = a + t * evalP p t := rfl
theorem evalP_eq_sum (p : List ℤ) (t : ℝ) :
    evalP p t = ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := by
  induction p with
  | nil => simp [evalP_nil]
  | cons a p ih =>
    rw [evalP_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem evalP_continuous (p : List ℤ) : Continuous (evalP p) := by
  have : evalP p = fun t => ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := funext (evalP_eq_sum p)
  rw [this]
  fun_prop
def pv (f : List (ℕ × List ℤ)) (t : ℝ) : ℝ := (f.map fun x => Set.indicator (Set.Iic (x.1 : ℝ)) (evalP x.2) t).sum
theorem pv_measurable (f : List (ℕ × List ℤ)) : Measurable (pv f) := by
  induction f with
  | nil => exact measurable_const
  | cons x f ih =>
    have e : pv (x :: f) = fun t => Set.indicator (Set.Iic (x.1 : ℝ)) (evalP x.2) t + pv f t := by
      funext t; simp [pv]
    rw [e]
    exact ((evalP_continuous x.2).measurable.indicator measurableSet_Iic).add ih
theorem integral_tpow (c : ℝ) (n : ℕ) : ∫ t in (0 : ℝ)..c, t ^ (n + 1) = c ^ (n + 2) / ((n : ℝ) + 2) := by
  rw [integral_pow]
  rw [zero_pow (by omega), sub_zero]
  push_cast
  ring
theorem integral_piece2 (p q : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
        (p.getD i 0 : ℝ) * q.getD j 0 * (c ^ (i + j + 2) / ((i + j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * (evalP p t * evalP q t) = ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1) := by
    intro t
    rw [evalP_eq_sum, evalP_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]
theorem integral_piece1 (p : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * evalP p t =
      ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * (c ^ (j + 2) / ((j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * evalP p t = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * t ^ (j + 1) := by
    intro t
    rw [evalP_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD j 0 : ℝ) * t ^ (j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]
theorem setIntegral_Ici_indicator_Iic {h : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Set.Ici (0 : ℝ), Set.indicator (Set.Iic c) h t = ∫ t in (0 : ℝ)..c, h t := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hc]
theorem integrableOn_Ici_indicator_Iic {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Ici (0 : ℝ)) := by
  have h1 : IntegrableOn h (Set.Icc 0 c) := hh.integrableOn_Icc
  have h2 : IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Icc 0 c) := by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht.2)]
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ici fun t ht => ?_
  rw [Set.indicator_of_notMem]
  intro htc
  exact ht.2 ⟨ht.1, htc⟩
theorem integrableOn_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) : IntegrableOn (fun t => (l.map fun i => F i t).sum) s := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))
theorem setIntegral_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) :
    ∫ t in s, (l.map fun i => F i t).sum = (l.map fun i => ∫ t in s, F i t).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hl : ∀ j ∈ l, IntegrableOn (F j) s := fun j hj => h j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h i List.mem_cons_self) (integrableOn_list_sum l F s hl), ih hl]
theorem indicator_Iic_mul (a b : ℝ) (P Q : ℝ → ℝ) (t : ℝ) :
    Set.indicator (Set.Iic a) P t * Set.indicator (Set.Iic b) Q t =
      Set.indicator (Set.Iic (min a b)) (fun t => P t * Q t) t := by
  simp only [Set.indicator_apply, Set.mem_Iic, le_min_iff]
  split_ifs <;> simp_all
def pc2 (x y : ℕ × List ℤ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Iic ((min x.1 y.1 : ℕ) : ℝ)) (fun t => t * (evalP x.2 t * evalP y.2 t)) t
def pc1 (x : ℕ × List ℤ) (t : ℝ) : ℝ := Set.indicator (Set.Iic (x.1 : ℝ)) (fun t => t * evalP x.2 t) t
theorem t_pv_pv (f g : List (ℕ × List ℤ)) (t : ℝ) :
    t * (pv f t * pv g t) = (f.map fun x => (g.map fun y => pc2 x y t).sum).sum := by
  unfold pv
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [pc2, Nat.cast_min, ← indicator_Iic_mul]
  simp only [Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring
theorem t_pv (f : List (ℕ × List ℤ)) (t : ℝ) : t * pv f t = (f.map fun x => pc1 x t).sum := by
  unfold pv
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [pc1, Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring
theorem dot_eq (q m : List ℤ) :
    Mom.dot q m = ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD j 0 := by
  induction q generalizing m with
  | nil => rfl
  | cons a q ih =>
    cases m with
    | nil =>
      show (0 : ℤ) = _
      simp
    | cons b m =>
      show a * b + Mom.dot q m = _
      rw [ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
theorem tl_getD (m : List ℤ) (n : ℕ) : (Mom.tl m).getD n 0 = m.getD (n + 1) 0 := by
  cases m <;> rfl
theorem ipq_eq (p q m : List ℤ) :
    Mom.ipq p q m = ∑ i ∈ Finset.range p.length, p.getD i 0 *
      ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD (i + j) 0 := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    show a * Mom.dot q m + Mom.ipq p q (Mom.tl m) = _
    rw [ih, dot_eq, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, tl_getD, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    omega
def mrowGo (c : ℕ) (ws : List ℕ) : ℕ → List ℤ :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun w _ ih pw => Int.ofNat (Nat.mul pw w) :: ih (Nat.mul pw c)) ws
theorem mrow_eq (wts : List ℕ) (c : ℕ) : Mom.mrow wts c = mrowGo c wts (c * c) := rfl
theorem mrowGo_getD (c : ℕ) (ws : List ℕ) (pw n : ℕ) :
    (mrowGo c ws pw).getD n 0 = if n < ws.length then ((pw * c ^ n * ws.getD n 0 : ℕ) : ℤ) else 0 := by
  induction ws generalizing pw n with
  | nil => simp [mrowGo]
  | cons w ws ih =>
    show (Int.ofNat (Nat.mul pw w) :: mrowGo c ws (Nat.mul pw c)).getD n 0 = _
    cases n with
    | zero => simp [Nat.mul_eq]
    | succ n =>
      rw [List.getD_cons_succ, ih, List.length_cons]
      simp only [Nat.mul_eq, Nat.add_lt_add_iff_right, List.getD_cons_succ]
      split_ifs
      · congr 1; ring
      · rfl
theorem mrow_getD (wts : List ℕ) (c n : ℕ) :
    (Mom.mrow wts c).getD n 0 = if n < wts.length then ((c ^ (n + 2) * wts.getD n 0 : ℕ) : ℤ) else 0 := by
  rw [mrow_eq, mrowGo_getD]
  split_ifs
  · congr 2; ring
  · rfl
theorem cond_ble_min (a b : ℕ) : cond (Nat.ble a b) a b = min a b := by
  by_cases hab : a ≤ b
  · have : Nat.ble a b = true := by rw [Nat.ble_eq]; exact hab
    rw [this, cond_true, min_eq_left hab]
  · have : Nat.ble a b = false := by
      cases h : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at h; exact absurd h hab
    rw [this, cond_false, min_eq_right (by omega)]
def onePRow (wts : List ℕ) (x : ℕ × List ℤ) (g : List (ℕ × List ℤ)) : ℤ :=
  List.rec (motive := fun _ => Int) 0
    (fun y _ ih2 => Int.add (Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1))) ih2) g
theorem oneP_eq (wts : List ℕ) (f g : List (ℕ × List ℤ)) :
    Mom.oneP wts f g = (f.map fun x => (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum).sum := by
  have hrow : ∀ x : ℕ × List ℤ, onePRow wts x g =
      (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum := by
    intro x
    induction g with
    | nil => rfl
    | cons y g ih =>
      show Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1)) + onePRow wts x g = _
      rw [ih, cond_ble_min]
      simp
  induction f with
  | nil => rfl
  | cons x f ih =>
    show onePRow wts x g + Mom.oneP wts f g = _
    rw [ih, hrow]
    simp
theorem meanP_eq (wts : List ℕ) (f : List (ℕ × List ℤ)) :
    Mom.meanP wts f = (f.map fun x => Mom.dot x.2 (Mom.mrow wts x.1)).sum := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    show Mom.dot x.2 (Mom.mrow wts x.1) + Mom.meanP wts f = _
    rw [ih]
    simp
section
variable (wts : List ℕ) (LC : ℝ) (hw : ∀ n, n < wts.length → (wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = LC)
include hw
theorem ipq_sound (p q : List ℤ) (c : ℕ) (hl : p.length + q.length ≤ wts.length + 1) :
    LC * ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) = (Mom.ipq p q (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece2, ipq_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hij : i + j < wts.length := by omega
  rw [mrow_getD, if_pos hij]
  push_cast
  have h2 := hw (i + j) hij
  have hpos : ((i + j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  push_cast
  field_simp
theorem dot_sound (p : List ℤ) (c : ℕ) (hl : p.length ≤ wts.length) :
    LC * ∫ t in (0 : ℝ)..c, t * evalP p t = (Mom.dot p (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece1, dot_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : j < wts.length := by omega
  rw [mrow_getD, if_pos hj']
  push_cast
  have h2 := hw j hj'
  have hpos : ((j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  field_simp
theorem oneP_sound (f g : List (ℕ × List ℤ))
    (hl : ∀ x ∈ f, ∀ y ∈ g, x.2.length + y.2.length ≤ wts.length + 1) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * (pv f t * pv g t) = (Mom.oneP wts f g : ℝ) := by
  have hint : ∀ x y : ℕ × List ℤ, IntegrableOn (pc2 x y) (Set.Ici 0) := fun x y =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul ((evalP_continuous _).mul (evalP_continuous _))) _
  simp only [t_pv_pv]
  rw [setIntegral_list_sum f (fun x t => (g.map fun y => pc2 x y t).sum) _
    (fun x _ => integrableOn_list_sum g _ _ (fun y _ => hint x y))]
  rw [oneP_eq, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply]
  rw [setIntegral_list_sum g (fun y t => pc2 x y t) _ (fun y _ => hint x y), Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply, pc2]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact ipq_sound wts LC hw _ _ _ (hl x hx y hy)
theorem meanP_sound (f : List (ℕ × List ℤ)) (hl : ∀ x ∈ f, x.2.length ≤ wts.length) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * pv f t = (Mom.meanP wts f : ℝ) := by
  have hint : ∀ x : ℕ × List ℤ, IntegrableOn (pc1 x) (Set.Ici 0) := fun x =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul (evalP_continuous _)) _
  simp only [t_pv]
  rw [setIntegral_list_sum f (fun x t => pc1 x t) _ (fun x _ => hint x), meanP_eq, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, pc1]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact dot_sound wts LC hw _ _ (hl x hx)
end
end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSInt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

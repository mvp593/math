/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59k
section Src_Distinct67_WPF_MomAS3
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67.WPF.Mom
def tpEval (T : List (ℕ × List ℤ)) (t : ℝ) : ℝ :=
  (T.map fun x => if (x.1 : ℝ) ≤ t then (toPoly x.2).eval (t - x.1) else 0).sum
def rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) : List (ℕ × List ℤ) :=
  T.map fun x => (x.1, pmul x.2 (binpow x.1 (a + 1)))
theorem tpEval_rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    t ^ (a + 1) * tpEval T t = tpEval (rawFactor a T) t := by
  unfold tpEval rawFactor
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  split_ifs
  · rw [toPoly_pmul, toPoly_binpow, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    rw [show (x.1 : ℝ) + (t - x.1) = t by ring]; ring
  · ring
theorem factor_eq (a : ℕ) (T : List (ℕ × List ℤ)) :
    factor a T = (rawFactor a T).map fun y => (y.1, borel y.2) := by
  induction T with
  | nil => rfl
  | cons x T ih => exact congrArg _ ih
theorem lgetT_eq (l : List (List (ℕ × List ℤ))) (k : ℕ) : lgetT l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetK_eq (l : List (List (List ℕ × ℤ))) (k : ℕ) : lgetK l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem factors_eq (tps : List (List (ℕ × List ℤ))) :
    ∀ (as G : List ℕ), as.length = G.length →
      factors tps as G = List.zipWith (fun a g => factor a (tps.getD g [])) as G
  | [], [], _ => rfl
  | a :: as, g :: G, h => by
    show factor a (lgetT tps g) :: factors tps as G = _
    rw [lgetT_eq, factors_eq tps as G (by simpa using h)]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
def maxLen (f : List (ℕ × List ℤ)) : ℕ := (f.map fun x => x.2.length).foldr max 0
def degBound (fs : List (List (ℕ × List ℤ))) : ℕ := (fs.map maxLen).sum
theorem le_maxLen (f : List (ℕ × List ℤ)) (x : ℕ × List ℤ) (hx : x ∈ f) : x.2.length ≤ maxLen f := by
  induction f with
  | nil => simp at hx
  | cons y f ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem secs_degBound (fs : List (List (ℕ × List ℤ))) :
    ∀ s ∈ secs fs, (s.map fun x => x.2.length).sum ≤ degBound fs := by
  induction fs with
  | nil => intro s hs; simp [secs] at hs; simp [hs]
  | cons f fs ih =>
    intro s hs
    simp only [secs, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨x, hx, s', hs', rfl⟩ := hs
    have h1 := ih s' hs'
    have h2 := le_maxLen f x hx
    unfold degBound at h1 ⊢
    simp only [List.map_cons, List.sum_cons]
    omega
theorem shiftOf_map (s : List (ℕ × List ℤ)) :
    shiftOf (s.map fun y => (y.1, borel y.2)) = shiftOf s := by
  unfold shiftOf
  rw [List.map_map]
  rfl
theorem blk_factors {fw : List ℤ} (hfw : FwOK fw) (d : ℕ) (RF : List (List (ℕ × List ℤ)))
    (hdeg : 1 + degBound (RF.map (List.map fun y => (y.1, borel y.2))) + (d + 1) ≤ 33) :
    (blk fw (d + 1) (RF.map (List.map fun y => (y.1, borel y.2))) 0 [1] : ℝ) =
      (Nat.factorial 32 : ℝ) * ((secs RF).map fun s => if shiftOf s < 10 then
        lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [blk_secs _ _ _ 0 (by norm_num), secs_map, List.map_map, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp, shiftOf_map, Nat.zero_add]
  split_ifs with h
  · have hlen : (accQ [1] (s.map fun y => (y.1, borel y.2))).length + (d + 1) ≤ 33 := by
      have h1 := accQ_length [1] (s.map fun y => (y.1, borel y.2))
      have h2 := secs_degBound _ (s.map fun y => (y.1, borel y.2))
        (by rw [secs_map]; exact List.mem_map_of_mem hs)
      simp only [List.length_singleton] at h1
      omega
    rw [leafV, evalQ_lam hfw _ _ _ hlen, toPoly_accQ]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, List.map_map]
    rw [Int.cast_one, map_one, one_mul]
    have hp : (List.map ((fun x => toPoly x.2) ∘ fun y : ℕ × List ℤ => (y.1, borel y.2)) s) =
        List.map (fun x => borelP (toPoly x.2)) s := List.map_congr_left fun x _ => toPoly_borel x.2
    rw [hp]
    congr 2
    push_cast [Nat.cast_sub h.le]
    ring
  · simp
theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (x : α) : (List.ofFn f).getD i x = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
def secTerm {n : ℕ} (s : List (ℕ × List ℤ)) (t : Fin n → ℝ) : ℝ :=
  (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i : Fin n, (if ((s.getD i (0, [])).1 : ℝ) ≤ t i then
    (toPoly (s.getD i (0, [])).2).eval (t i - (s.getD i (0, [])).1) else 0)
theorem secTerm_integrable {n : ℕ} (s : List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ => secTerm s t) (Set.Ici 0) := by
  have hB : ∀ i : Fin n, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 10,
      |(toPoly (s.getD i (0, [])).2).eval x| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 10)).exists_bound_of_continuousOn
      (toPoly (s.getD i (0, [])).2).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hB
  refine integrableOn_Ici_simplex (R := 10) (C := ∏ i, B i) ?_ (fun t ht => ?_) (fun t ht h0 => ?_)
  · refine (measurable_const.ite (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      measurable_const) measurable_const).mul (Finset.measurable_prod _ fun i _ => ?_)
    refine Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) ?_ measurable_const
    exact (toPoly _).continuous.measurable.comp ((measurable_pi_apply i).sub measurable_const)
  · unfold secTerm
    split_ifs with h
    · rw [one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
      split_ifs with hk
      · refine hB i _ ⟨by linarith, ?_⟩
        have : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
        have : (0 : ℝ) ≤ ((s.getD i (0, [])).1 : ℝ) := Nat.cast_nonneg _
        linarith
      · simpa using hB0 i
    · simp only [zero_mul, abs_zero]
      exact Finset.prod_nonneg fun i _ => hB0 i
  · by_contra hc
    exact h0 (by unfold secTerm; rw [if_neg hc, zero_mul])
theorem secTerm_integral (d : ℕ) (s : List (ℕ × List ℤ)) (hs : s.length = d + 1) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ), secTerm s t =
      if shiftOf s < 10 then lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod)
      else 0 := by
  unfold secTerm
  rw [shift_integral (fun i => ((s.getD i (0, [])).1 : ℝ)) (fun i => Nat.cast_nonneg _) 10
    (fun i x => (toPoly (s.getD i (0, [])).2).eval x)]
  have hsum : ∑ i : Fin (d + 1), ((s.getD i (0, [])).1 : ℝ) = (shiftOf s : ℝ) := by
    unfold shiftOf
    rw [list_sum_getD (0, []) Prod.fst s (d + 1) hs]
    push_cast; rfl
  rw [hsum, list_prod_getD (0, []) (fun x => borelP (toPoly x.2)) s (d + 1) hs]
  split_ifs with h
  · exact leaf d _ _ (by
      have : (shiftOf s : ℝ) < 10 := by exact_mod_cast h
      linarith)
  · rcases (not_lt.mp h).eq_or_lt with h10 | h10
    · have h0 : (10 : ℝ) - (shiftOf s : ℝ) = 0 := by rw [← h10]; norm_num
      simp only [h0]
      rw [leaf d _ 0 le_rfl, lam_zero]
    · exact leaf_neg _ _ _ (by
        have : (10 : ℝ) < shiftOf s := by exact_mod_cast h10
        linarith)
theorem mono_pt (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) (t : Fin n → ℝ) :
    (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => secTerm s t).sum := by
  have h1 : ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ∏ i : Fin n, (((List.ofFn fun i => rawFactor (a i) (T i)).getD i []).map fun x =>
        if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0).sum := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [tpEval_rawFactor, getD_ofFn]; rfl
  rw [h1, prod_sum_secs (0, []) _ n (by simp) (fun (i : Fin n) (x : ℕ × List ℤ) =>
    if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0), ← List.sum_map_mul_left]
  rfl
theorem mono_integrable (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ =>
      (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i))) (Set.Ici 0) := by
  have e := funext (mono_pt n a T)
  rw [e]
  exact integrable_list_sum _ _ _ fun s _ => secTerm_integrable s
theorem mono_integral (d : ℕ) (a : Fin (d + 1) → ℕ) (T : Fin (d + 1) → List (ℕ × List ℤ)) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ),
        (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => if shiftOf s < 10 then
        lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (mono_pt (d + 1) a T)),
    integral_list_sum _ _ _ (fun s _ => secTerm_integrable s)]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact secTerm_integral d s (by rw [secs_length _ s hs]; simp)
def kEval (K : List (List ℕ × ℤ)) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (K.map fun m => (m.2 : ℝ) * ∏ i, t i ^ (m.1.getD i 0)).sum
def Bt (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval K t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))
def BFok (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : Prop :=
  ∀ m ∈ K, m.1.length = G.length ∧ 1 + degBound (factors tps m.1 G) + G.length ≤ 33
theorem BF_eq (fw : List ℤ) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) :
    Mom.BF fw tps K G = (K.map fun m => m.2 * blk fw G.length (factors tps m.1 G) 0 [1]).sum := by
  show List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw (len G) (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K = _
  rw [len_eq]
  induction K with
  | nil => rfl
  | cons m K ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; rfl
theorem blk_mono {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (as G : List ℕ) (d : ℕ)
    (hG : G.length = d + 1) (hlen : as.length = G.length) (hdeg : 1 + degBound (factors tps as G) + G.length ≤ 33) :
    (blk fw G.length (factors tps as G) 0 [1] : ℝ) = (Nat.factorial 32 : ℝ) *
      ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (as.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)) := by
  have hf : factors tps as G = (List.ofFn fun i : Fin G.length =>
      rawFactor (as.getD i 0) (tps.getD (G.getD i 0) [])).map (List.map fun y => (y.1, borel y.2)) := by
    rw [factors_eq tps as G hlen]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j < G.length := by rw [List.length_zipWith] at h1; omega
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_ofFn, factor_eq]
    simp only [Fin.val_mk]
    rw [List.getD_eq_getElem as 0 (show j < as.length by omega), List.getD_eq_getElem G 0 hj]
  rw [hf] at hdeg ⊢
  revert hdeg
  generalize hn : G.length = n
  intro hdeg
  rw [hG] at hn
  subst hn
  rw [blk_factors hfw _ _ hdeg, mono_integral]
theorem BF_sound {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ))
    (d : ℕ) (G : List ℕ) (hG : G.length = d + 1) (hok : BFok tps K G) :
    (Mom.BF fw tps K G : ℝ) = (Nat.factorial 32 : ℝ) * Bt tps K G := by
  have hpt : ∀ t : Fin G.length → ℝ, (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval K t *
      ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) =
      (K.map fun m => (m.2 : ℝ) * ((if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)))).sum := by
    intro t
    unfold kEval
    rw [mul_comm _ (List.sum _), mul_assoc, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [show (∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))) =
      (∏ i, t i ^ (m.1.getD i 0)) * ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring]
    ring
  have hint : ∀ m ∈ K, Integrable (fun t : Fin G.length → ℝ => (m.2 : ℝ) *
      ((if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))))
      (volume.restrict (Set.Ici 0)) :=
    fun m _ => (mono_integrable G.length (fun i => m.1.getD i 0) (fun i => tps.getD (G.getD i 0) [])).const_mul _
  rw [BF_eq, Int.cast_list_sum, List.map_map, Bt, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_list_sum _ _ _ hint, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp]
  push_cast
  rw [blk_mono hfw tps m.1 G d hG (hok m hm).1 (hok m hm).2, integral_const_mul]
  ring
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

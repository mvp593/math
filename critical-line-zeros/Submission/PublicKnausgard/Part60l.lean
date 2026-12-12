/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60k
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAASInt
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod)
theorem split0 {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ x in Set.Ici (0 : ℝ), ∫ y in Set.Ici (0 : Fin n → ℝ), F (Fin.cons x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove, Pi.le_def, Fin.forall_fin_succ]
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod, setIntegral_prod (fun z => F (e.symm z)) hint]
  have he : ∀ x y, e.symm (x, y) = Fin.cons x y := fun x y => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  simp only [he]
theorem splitLast {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.snoc y x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he : ∀ x y, e.symm (x, y) = Fin.snoc y x := fun x y => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h
      refine ⟨by simpa using h (Fin.last n), fun i => by simpa using h (Fin.castSucc i)⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h1
      · simpa using h2 j
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]
theorem splitAt {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ x in Set.Ici (0 : ℝ), ∫ y in Set.Ici (0 : Fin n → ℝ), F (Fin.insertNth i x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : ∀ x y, e.symm (x, y) = Fin.insertNth i x y := fun x y => rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    rw [Fin.forall_iff_succAbove i]
    simp
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod, setIntegral_prod (fun z => F (e.symm z)) hint]
  simp only [he]
theorem splitAt' {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.insertNth i x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : ∀ x y, e.symm (x, y) = Fin.insertNth i x y := fun x y => rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    rw [Fin.forall_iff_succAbove i]
    simp
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]
theorem integrableOn_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hbd : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ R) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, x i ≤ R) : IntegrableOn G (Set.Ici 0) := by
  have h := integrableOn_Ici_of_bdd (G := (Set.Ici (0 : Fin n → ℝ)).indicator G) (C := C) (R := R)
    ((hG.indicator measurableSet_Ici).aestronglyMeasurable)
    (fun x hx => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := fun i => (hx i).1
      rw [Set.indicator_of_mem hx0]
      exact hbd x hx)
    (fun x hx i => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := by
        by_contra h
        exact hx (Set.indicator_of_notMem h G)
      rw [Set.indicator_of_mem hx0] at hx
      exact ⟨hx0 i, hsupp x hx0 hx i⟩)
  exact h.congr_fun (fun x hx => Set.indicator_of_mem hx G) measurableSet_Ici
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem abs_ind_le (p : Prop) [Decidable p] : |ind p| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg p)]; exact ind_le_one p
theorem measurable_ind_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x ≤ g x) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const
theorem measurable_ind_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x < g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const
theorem int_ind_le (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t ≤ L) = (Set.Iic L).indicator f t := fun t => by
    unfold ind; by_cases ht : t ≤ L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hL]
theorem int_ind_lt (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t < L) = (Set.Iio L).indicator f t := fun t => by
    unfold ind; by_cases ht : t < L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ici_inter_Iio, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hL]
theorem int_ind_neg (f : ℝ → ℝ) {L : ℝ} (hL : L < 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t ≤ L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]
theorem int_ind_nonpos (f : ℝ → ℝ) {L : ℝ} (hL : L ≤ 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t < L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]
theorem beta_int (b : ℕ) : ∀ (a : ℕ) {θ : ℝ}, 0 ≤ θ →
    ∫ x in (0 : ℝ)..θ, x ^ a * (θ - x) ^ b =
      (a.factorial : ℝ) * b.factorial * θ ^ (a + b + 1) / (a + b + 1).factorial := by
  induction b with
  | zero =>
    intro a θ _
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    intro a θ hθ
    have h1 : ∀ x : ℝ, x ^ a * (θ - x) ^ (b + 1) = θ * (x ^ a * (θ - x) ^ b) - x ^ (a + 1) * (θ - x) ^ b :=
      fun x => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih a hθ, ih (a + 1) hθ]
    · rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, show a + b + 1 = a + (b + 1) by ring]
      rw [Nat.factorial_succ (a + (b + 1)), Nat.factorial_succ a, Nat.factorial_succ b]
      have e1 : a + (b + 1) = (a + b) + 1 := by ring
      rw [e1, Nat.factorial_succ (a + b)]
      push_cast
      have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (b.factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((a + b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul θ
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
def nw : ℕ → ℝ → ℝ
  | 0, t => ind (t ≤ 1)
  | e + 1, t => t ^ e / (e.factorial : ℝ)
def sv (E : ℕ) (t : ℝ) : ℝ := if E = 0 then 0 else t
theorem sv_nonneg (E : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sv E t := by unfold sv; split_ifs <;> linarith
theorem measurable_nw (E : ℕ) : Measurable (nw E) := by
  cases E with
  | zero => exact measurable_ind_le measurable_id measurable_const
  | succ e =>
    show Measurable fun t : ℝ => t ^ e / (e.factorial : ℝ)
    exact Continuous.measurable (by fun_prop)
theorem measurable_sv (E : ℕ) : Measurable (sv E) := by
  unfold sv
  split_ifs
  · exact measurable_const
  · exact measurable_id
theorem abs_nw_le (E : ℕ) {t B : ℝ} (hB : 1 ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ B) : |nw E t| ≤ B ^ E := by
  cases E with
  | zero => simpa [nw] using abs_ind_le (t ≤ 1)
  | succ e =>
    simp only [nw]
    rw [abs_div, abs_of_nonneg (pow_nonneg ht0 e), Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ e.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero e)
    calc t ^ e / (e.factorial : ℝ) ≤ t ^ e := div_le_self (pow_nonneg ht0 e) h1
      _ ≤ B ^ e := pow_le_pow_left₀ ht0 ht e
      _ ≤ B ^ (e + 1) := pow_le_pow_right₀ hB (Nat.le_succ e)
theorem nw_zero_supp {t : ℝ} (h : nw 0 t ≠ 0) : t ≤ 1 := by
  by_contra h'
  exact h (by simp [nw, ind, h'])
theorem integrableOn_nw {n : ℕ} (E : Fin n → ℕ) {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C B : ℝ} (hB : 1 ≤ B)
    (hC : ∀ x, (∀ i, 0 ≤ x i) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, E i ≠ 0 → x i ≤ B) :
    IntegrableOn (fun x => (∏ i, nw (E i) (x i)) * G x) (Set.Ici 0) := by
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ =>
    (measurable_nw (E i)).comp (measurable_pi_apply i)).mul hG) (C := (∏ i, B ^ (E i)) * C) (R := B)
    (fun x hx => ?_) (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _)
      fun i _ => abs_nw_le (E i) hB (hx i).1 (hx i).2) (hC x fun i => (hx i).1) (abs_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (by linarith) _)
  · have hG0 : G x ≠ 0 := right_ne_zero_of_mul hne
    have hP : (∏ i, nw (E i) (x i)) ≠ 0 := left_ne_zero_of_mul hne
    by_cases hE : E i = 0
    · have h1 : nw (E i) (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ _)
      rw [hE] at h1
      exact (nw_zero_supp h1).trans hB
    · exact hsupp x hx hG0 i hE
theorem int_nw_le (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t ≤ L) = if 0 ≤ L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 ≤ L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 ≤ L
    · rw [if_pos hL, int_ind_le _ hL, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_neg _ (lt_of_not_ge hL)]
theorem int_nw_lt (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t < L) = if 0 < L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 < L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 < L
    · rw [if_pos hL, int_ind_lt _ hL.le, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_nonpos _ (le_of_not_gt hL)]
def rel (st : Bool) (a b : ℝ) : ℝ := if st then ind (a < b) else ind (a ≤ b)
theorem measurable_rel (st : Bool) {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => rel st (f x) (g x) := by
  cases st
  · exact measurable_ind_le hf hg
  · exact measurable_ind_lt hf hg
theorem abs_rel_le (st : Bool) (a b : ℝ) : |rel st a b| ≤ 1 := by
  cases st
  · exact abs_ind_le _
  · exact abs_ind_le _
def rgI (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) (t : Fin 4 → ℝ) : ℝ :=
  (∏ k, nw (E k) (t k)) * (rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))
def RG (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : ℝ := ∫ t in Set.Ici (0 : Fin 4 → ℝ), rgI θ st E t
theorem sv_le_self (E : ℕ) {t : ℝ} (ht : 0 ≤ t) : sv E t ≤ t := by unfold sv; split_ifs <;> linarith
theorem sv_of_ne {E : ℕ} (h : E ≠ 0) (t : ℝ) : sv E t = t := by simp [sv, h]
theorem rgI_integrable (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : IntegrableOn (rgI θ st E) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))
    (((measurable_rel st (hm 1) (hm 0)).mul (measurable_ind_le (hm 2) (measurable_const.sub (hm 0)))).mul
      (measurable_ind_le (hm 3) (measurable_const.sub (hm 0)))) (C := 1) (B := max 1 θ) (le_max_left _ _)
    (fun x _ => ?_) (fun x hx hne i hi => ?_)
  · rw [abs_mul, abs_mul]
    have ha := abs_rel_le st (sv (E 1) (x 1)) (sv (E 0) (x 0))
    have hb := abs_ind_le (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0))
    have hc := abs_ind_le (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0))
    have := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one) hc (abs_nonneg _) (by norm_num)
    simpa using this
  · have h1 : rel st (sv (E 1) (x 1)) (sv (E 0) (x 0)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : ind (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h3 : ind (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul hne
    have g1 : sv (E 1) (x 1) ≤ sv (E 0) (x 0) := by
      cases st
      · by_contra h; exact h1 (by simp [rel, ind, h])
      · by_contra h
        have h' : ¬ sv (E 1) (x 1) < sv (E 0) (x 0) := fun h' => h h'.le
        exact h1 (by simp [rel, ind, h'])
    have g2 : sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h2 (by simp [ind, h])
    have g3 : sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h3 (by simp [ind, h])
    have p0 := sv_nonneg (E 0) (hx 0)
    have p1 := sv_nonneg (E 1) (hx 1)
    have p2 := sv_nonneg (E 2) (hx 2)
    have p3 := sv_nonneg (E 3) (hx 3)
    rw [← sv_of_ne hi (x i)]
    refine le_trans ?_ (le_max_right 1 θ)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
theorem int_ind_one : ∫ x in Set.Ici (0 : ℝ), ind (x ≤ 1) = 1 := by
  have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
  simp only [one_mul] at this
  rw [this]; simp
theorem choose_real (a b : ℕ) : (((a + b).choose b : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  rw [show (a + b).choose b * a.factorial * b.factorial = (a + b).choose b * (a.factorial * b.factorial) by ring] at h
  exact_mod_cast h
theorem choose_real' (a b : ℕ) : (((a + b).choose a : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  rw [Nat.choose_symm_add, choose_real a b]
theorem RG_eq (θ : ℝ) (hθ : 0 ≤ θ) (st : Bool) (E : Fin 4 → ℕ) :
    RG θ st E = (if E 0 = 0 then (if st then 0 else (if E 1 = 0 then 1 else 0)) else
        (((E 0 - 1 + E 1).choose (E 1) : ℕ) : ℝ)) * (((E 2 + E 3).choose (E 2) : ℕ) : ℝ) *
      θ ^ (E 0 + E 1 + E 2 + E 3) / ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  rw [RG, split0 _ (rgI_integrable θ st E)]
  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 3 → ℝ), rgI θ st E (Fin.cons x y) =
      nw (E 0) x * ((∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) *
        ((∫ t in Set.Ici (0 : ℝ), nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x)) *
          (∫ t in Set.Ici (0 : ℝ), nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)))) := by
    intro x
    have hp : ∀ y : Fin 3 → ℝ, rgI θ st E (Fin.cons x y) = nw (E 0) x * ∏ i : Fin 3,
        (![fun t => nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x),
          fun t => nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x),
          fun t => nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)] : Fin 3 → ℝ → ℝ) i (y i) := by
      intro y
      have c2 : (Fin.cons x y : Fin 4 → ℝ) 2 = y 1 := rfl
      have c3 : (Fin.cons x y : Fin 4 → ℝ) 3 = y 2 := rfl
      simp only [rgI, Fin.prod_univ_four, Fin.prod_univ_three]
      simp [c2, c3]
      ring
    simp_rw [hp]
    rw [integral_const_mul, setIntegral_Ici_prod]
    simp only [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hin]
  have hrel : ∀ x : ℝ, 0 ≤ x → (∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) =
      if st then (if 0 < sv (E 0) x then sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) else 0)
      else sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) := by
    intro x hx
    cases st
    · simp only [rel, Bool.false_eq_true, if_false]
      rw [int_nw_le, if_pos (sv_nonneg _ hx)]
    · simp only [rel, if_true]
      rw [int_nw_lt]
  simp only [int_nw_le]
  rcases Nat.eq_zero_or_pos (E 0) with h0 | h0
  ·
    have hsv : ∀ x, sv (E 0) x = 0 := fun x => by simp [sv, h0]
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun x => ind (x ≤ 1) *
      ((if st then 0 else 0 ^ (E 1) / ((E 1).factorial : ℝ)) * ((θ ^ (E 2) / ((E 2).factorial : ℝ)) *
        (θ ^ (E 3) / ((E 3).factorial : ℝ))))) (fun x hx => by
      simp only
      rw [hrel x hx, hsv x, h0]
      simp only [nw, sub_zero, if_pos hθ]
      cases st <;> simp)]
    rw [integral_mul_const, int_ind_one, one_mul, if_pos h0, h0]
    simp only [zero_add]
    cases st
    · simp only [Bool.false_eq_true, if_false]
      rcases Nat.eq_zero_or_pos (E 1) with h1 | h1
      · rw [if_pos h1, h1, zero_add, choose_real']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_add]
        have h2 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
        have h4 : ((E 2 + E 3).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg h1.ne', zero_pow h1.ne']
        simp
    · simp
  ·
    obtain ⟨e, he⟩ : ∃ e, E 0 = e + 1 := ⟨E 0 - 1, by omega⟩
    have hsv : ∀ x, sv (E 0) x = x := fun x => by simp [sv, he]
    rw [integral_Ici_eq_integral_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => (x ^ (e + E 1) * (θ - x) ^ (E 2 + E 3) /
        ((e.factorial : ℝ) * (E 1).factorial * (E 2).factorial * (E 3).factorial)) * ind (x ≤ θ)) (fun x hx => by
      simp only [Set.mem_Ioi] at hx
      simp only
      rw [hrel x hx.le, hsv x, he]
      simp only [nw]
      have hx' : (0 : ℝ) < x := hx
      by_cases hxt : x ≤ θ
      · have : 0 ≤ θ - x := by linarith
        rw [if_pos this, if_pos this]
        simp only [ind, hxt, if_true, mul_one]
        cases st <;> simp only [Bool.false_eq_true, if_false, if_true, if_pos hx'] <;> ring
      · have : ¬ 0 ≤ θ - x := by linarith
        rw [if_neg this, if_neg this]
        simp [ind, hxt])]
    rw [← integral_Ici_eq_integral_Ioi, int_ind_le _ hθ, intervalIntegral.integral_div, beta_int _ _ hθ]
    rw [if_neg (by omega), he, show e + 1 - 1 + E 1 = e + E 1 by omega]
    rw [show e + 1 + E 1 + E 2 + E 3 = e + E 1 + (E 2 + E 3) + 1 by ring]
    rw [choose_real e (E 1), choose_real' (E 2) (E 3)]
    have h1 : (e.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((E 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
    have h4 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
    have h5 : ((e + E 1 + (E 2 + E 3) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
def chi (θ : ℝ) (s : Fin 4 → ℝ) : ℝ := ind (s 2 + s 0 ≤ θ ∧ s 1 + s 3 ≤ θ ∧ s 2 + s 1 ≤ θ ∧ s 0 + s 3 ≤ θ)
def MQ (θ : ℝ) (E : Fin 4 → ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin 4 → ℝ), (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))
theorem chi_split (θ : ℝ) (s : Fin 4 → ℝ) :
    chi θ s = ind (s 1 ≤ s 0) * ind (s 2 ≤ θ - s 0) * ind (s 3 ≤ θ - s 0) +
      ind (s 0 < s 1) * ind (s 2 ≤ θ - s 1) * ind (s 3 ≤ θ - s 1) := by
  unfold chi ind
  by_cases h : s 1 ≤ s 0
  · have h' : ¬ s 0 < s 1 := not_lt.mpr h
    simp only [h, h', if_true, if_false, mul_zero, add_zero, one_mul]
    by_cases h2 : s 2 ≤ θ - s 0
    · by_cases h3 : s 3 ≤ θ - s 0
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.2.2])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.1])), if_neg h2]; norm_num
  · have h' : s 0 < s 1 := lt_of_not_ge h
    simp only [h, h', if_true, if_false, zero_mul, zero_add, one_mul]
    by_cases h2 : s 2 ≤ θ - s 1
    · by_cases h3 : s 3 ≤ θ - s 1
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.1])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.2.2.1])), if_neg h2]; norm_num
theorem choose_pascal (a b : ℕ) :
    (if a = 0 then (if b = 0 then 1 else 0) else (a - 1 + b).choose b) +
      (if b = 0 then 0 else (b - 1 + a).choose a) = (a + b).choose a := by
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [ha, hb]
  · obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    simp [ha]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    simp [hb]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    have h1 : e + 1 - 1 + (f + 1) = e + f + 1 := by omega
    have h2 : f + 1 - 1 + (e + 1) = e + f + 1 := by omega
    have h3 : e + 1 + (f + 1) = (e + f + 1) + 1 := by omega
    have key : (e + f + 1).choose (f + 1) = (e + f + 1).choose e := by
      have := Nat.choose_symm_add (a := e) (b := f + 1)
      rw [show e + (f + 1) = e + f + 1 by ring] at this
      exact this.symm
    simp only [Nat.succ_ne_zero, if_false, h1, h2]
    rw [h3, Nat.choose_succ_succ (e + f + 1) e, key]
theorem choose_pascal_real (a b : ℕ) :
    (if a = 0 then (if b = 0 then (1 : ℝ) else 0) else (((a - 1 + b).choose b : ℕ) : ℝ)) +
      (if b = 0 then (0 : ℝ) else (((b - 1 + a).choose a : ℕ) : ℝ)) = (((a + b).choose a : ℕ) : ℝ) := by
  rw [← choose_pascal a b]
  push_cast
  split_ifs <;> simp
theorem MQ_integrable (θ : ℝ) (E : Fin 4 → ℕ) :
    IntegrableOn (fun t : Fin 4 → ℝ => (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => chi θ (fun k => sv (E k) (t k)))
    (Measurable.ite (((measurableSet_le ((hm 2).add (hm 0)) measurable_const).inter
      ((measurableSet_le ((hm 1).add (hm 3)) measurable_const).inter
      ((measurableSet_le ((hm 2).add (hm 1)) measurable_const).inter
      (measurableSet_le ((hm 0).add (hm 3)) measurable_const))))) measurable_const measurable_const)
    (C := 1) (B := max 1 θ) (le_max_left _ _) (fun x _ => abs_ind_le _) (fun x hx hne i hi => ?_)
  have hc : sv (E 2) (x 2) + sv (E 0) (x 0) ≤ θ ∧ sv (E 1) (x 1) + sv (E 3) (x 3) ≤ θ ∧
      sv (E 2) (x 2) + sv (E 1) (x 1) ≤ θ ∧ sv (E 0) (x 0) + sv (E 3) (x 3) ≤ θ := by
    by_contra h; exact hne (by simp [chi, ind, h])
  have p0 := sv_nonneg (E 0) (hx 0)
  have p1 := sv_nonneg (E 1) (hx 1)
  have p2 := sv_nonneg (E 2) (hx 2)
  have p3 := sv_nonneg (E 3) (hx 3)
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rw [← sv_of_ne hi (x i)]
  refine le_trans ?_ (le_max_right 1 θ)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
theorem MQ_eq (θ : ℝ) (hθ : 0 ≤ θ) (E : Fin 4 → ℕ) :
    MQ θ E = (((E 2 + E 3).choose (E 2) * (E 0 + E 1).choose (E 0) : ℕ) : ℝ) * θ ^ (E 0 + E 1 + E 2 + E 3) /
      ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  set π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have q0 : π 0 = 1 := by decide
  have q1 : π 1 = 0 := by decide
  have q2 : π 2 = 2 := by decide
  have q3 : π 3 = 3 := by decide
  set Bf : (Fin 4 → ℝ) → ℝ := fun t => (∏ k, nw (E k) (t k)) *
      (ind (sv (E 0) (t 0) < sv (E 1) (t 1)) * ind (sv (E 2) (t 2) ≤ θ - sv (E 1) (t 1)) *
        ind (sv (E 3) (t 3) ≤ θ - sv (E 1) (t 1))) with hBf
  have hB : ∫ t in Set.Ici (0 : Fin 4 → ℝ), Bf t = RG θ true (E ∘ π) := by
    rw [RG, ← setIntegral_Ici_comp_perm Bf π]
    congr 1
    ext t
    simp only [hBf, rgI, Fin.prod_univ_four, Function.comp, rel, if_true, q0, q1, q2, q3]
    ring
  have hsplit : ∀ t : Fin 4 → ℝ, (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k)) =
      rgI θ false E t + Bf t := by
    intro t
    rw [chi_split]
    simp only [rgI, hBf, rel, Bool.false_eq_true, if_false]
    ring
  have hA := rgI_integrable θ false E
  have hBi : IntegrableOn Bf (Set.Ici 0) := by
    refine ((MQ_integrable θ E).sub hA).congr_fun (fun t _ => ?_) measurableSet_Ici
    simp only [Pi.sub_apply]
    rw [hsplit]
    ring
  rw [MQ]
  simp_rw [hsplit]
  rw [integral_add hA hBi, hB, ← RG, RG_eq θ hθ false E, RG_eq θ hθ true (E ∘ π)]
  simp only [Function.comp, q0, q1, q2, q3, Bool.false_eq_true, if_false, if_true]
  rw [show E 1 + E 0 + E 2 + E 3 = E 0 + E 1 + E 2 + E 3 by ring]
  have hp := choose_pascal_real (E 0) (E 1)
  push_cast
  rw [← hp]
  ring
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASInt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

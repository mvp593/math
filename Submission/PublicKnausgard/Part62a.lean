/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part61
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSBlock
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def wS {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : Fin n → ℝ) : ℝ :=
  if w = 0 then 1
  else if w = 1 then 1 / 2 - ∑ i ∈ Sᶜ, x i + (∑ i ∈ Sᶜ, x i) ^ 2 / 2 - ∑ i ∈ Sᶜ, x i ^ 2
  else ∑ i ∈ Sᶜ, x i
def Lam {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * φ (∑ i ∈ S, x i)
def bval : BD → (ℝ → ℝ) → ℝ
  | BD.a α, φ => (α : ℝ) * φ 0
  | BD.r s ρ, φ => (s : ℝ) * ∫ t in Ici 0, pf ρ t * φ t
  | BD.r2 s ρ1 ρ2, φ => (s : ℝ) * ∫ u in Ici 0, pf ρ1 u * ∫ v in Ici 0, pf ρ2 v * φ (u + v)
def BlockOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → Lam F S w φ = bval (bdata L S.card w) φ) ∧
    (∀ k w s ρ, bdata L k w = BD.r s ρ → PcsOK ρ) ∧
    (∀ k w s ρ1 ρ2, bdata L k w = BD.r2 s ρ1 ρ2 → PcsOK ρ1 ∧ PcsOK ρ2)
theorem w0_zero : w0 0 = 1 := rfl
theorem w0_one : w0 1 = 1 / 2 := rfl
theorem w0_two : w0 2 = 0 := rfl
theorem wJ_zero : wJ 0 = [1] := rfl
theorem wJ_one : wJ 1 = [1 / 2, -1, -1 / 2] := rfl
theorem wJ_two : wJ 2 = [0, 1] := rfl
theorem w0_cast (w : ℕ) (hw : w < 3) : ((w0 w : ℚ) : ℝ) = if w = 0 then 1 else if w = 1 then 1 / 2 else 0 := by
  interval_cases w <;> simp [w0_zero, w0_one, w0_two]
theorem wS_univ {n : ℕ} (w : ℕ) (hw : w < 3) (x : Fin n → ℝ) : wS Finset.univ w x = ((w0 w : ℚ) : ℝ) := by
  rw [w0_cast w hw]; simp [wS]
theorem intOn_Ici_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hb : ∀ x ∈ Ici (0 : Fin n → ℝ), |G x| ≤ C) (hs : ∀ x ∈ Ici (0 : Fin n → ℝ), G x ≠ 0 → ∀ i, x i ≤ R) :
    IntegrableOn G (Ici 0) := by
  have h1 : IntegrableOn ((Ici (0 : Fin n → ℝ)).indicator G) (Ici 0) := by
    refine integrableOn_Ici_of_bdd (C := max C 0) (R := R)
      (hG.indicator measurableSet_Ici).aestronglyMeasurable (fun x _ => ?_) (fun x hx => ?_)
    · by_cases h : x ∈ Ici (0 : Fin n → ℝ)
      · rw [indicator_of_mem h]; exact (hb x h).trans (le_max_left _ _)
      · rw [indicator_of_notMem h]; simp
    · have h : x ∈ Ici (0 : Fin n → ℝ) := by
        by_contra h; exact hx (indicator_of_notMem h _)
      rw [indicator_of_mem h] at hx
      exact fun i => ⟨h i, hs x h hx i⟩
  exact h1.congr_fun (fun x hx => indicator_of_mem hx _) measurableSet_Ici
theorem mem_Ici_iff {n : ℕ} (x : Fin n → ℝ) : x ∈ Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [mem_Ici, Pi.le_def]
theorem sum_nonneg_of_Ici {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ)) (S : Finset (Fin n)) :
    0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg fun i _ => (mem_Ici_iff x).mp hx i
theorem wS_measurable {n : ℕ} (S : Finset (Fin n)) (w : ℕ) : Measurable (wS S w) := by
  unfold wS
  split_ifs
  · exact measurable_const
  · fun_prop
  · fun_prop
theorem wS_abs_le {n : ℕ} (S : Finset (Fin n)) (w : ℕ) {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ))
    (hs : ∑ i, x i ≤ 1) : |wS S w x| ≤ 4 := by
  have h0 : ∀ i, 0 ≤ x i := (mem_Ici_iff x).mp hx
  have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
  have hX1 : ∑ i ∈ Sᶜ, x i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i).trans hs
  have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ1 : ∑ i ∈ Sᶜ, x i ^ 2 ≤ (∑ i ∈ Sᶜ, x i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x i * x j) (fun j _ => mul_nonneg (h0 i) (h0 j)) hi
  unfold wS
  split_ifs
  · norm_num
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> linarith
theorem blockOK_E : BlockOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => by simp [bdata] at h, fun k w s r1 r2 h => by simp [bdata] at h⟩
  have hS : S = Finset.univ := Subsingleton.elim _ _
  subst hS
  rw [Lam, setIntegral_Ici_fin0, wS_univ w hw]
  simp [bdata, bval]
theorem intOn_pf_cont (ps : List (ℚ × List ℚ)) {h : ℝ → ℝ} (hh : Continuous h) (hps : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) :
    IntegrableOn (fun t => pf ps t * h t) (Ici 0) := by
  obtain ⟨M, hM⟩ := pf_bdd ps
  obtain ⟨Mh, hMh⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine intOn_Ici_of_bdd ((pf_measurable ps).mul hh.measurable) (R := 1) (C := M * Mh) (fun t ht0 ht1 => ?_)
    (fun t ht => ?_)
  · rw [abs_mul]
    have := hMh t ⟨ht0, ht1⟩; rw [Real.norm_eq_abs] at this
    exact mul_le_mul (hM t) this (abs_nonneg _) ((abs_nonneg _).trans (hM t))
  · suffices pf ps t = 0 by rw [this, zero_mul]
    clear hM
    induction ps with
    | nil => rfl
    | cons x ps ih =>
      rw [pf_cons, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)), pc,
        if_neg (fun h => by linarith [h.2, hps x (List.mem_cons_self ..)]), add_zero]
theorem momJ_eq (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (q : List ℚ) :
    ((momJ ps q : ℚ) : ℝ) = ∫ t in Ici 0, pf ps t * pe q t := by
  induction ps with
  | nil => simp [momJ]
  | cons x ps ih =>
    have e : momJ (x :: ps) q = pintM (pmul x.2 q) 0 x.1 + momJ ps q := rfl
    have hx := hps x (List.mem_cons_self ..)
    have e2 : (fun t => pf (x :: ps) t * pe q t) = fun t => pc x.1 x.2 t * pe q t + pf ps t * pe q t := by
      funext t; rw [pf_cons]; ring
    rw [e, Rat.cast_add, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy))
      (fun y hy => hps1 y (List.mem_cons_of_mem _ hy)), e2, integral_add, pintM_eq]
    · congr 1
      rw [setIntegral_Ici_eq_interval hx (fun t ht => by
        rw [pc, if_neg (fun h => not_le.mpr ht h.2), zero_mul])]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      simp only [pc, if_pos (show 0 ≤ t ∧ t ≤ (x.1 : ℝ) from ht), pe_pmul, pow_zero, one_mul]
    · have := intOn_pf_cont [x] (pe_continuous q) (fun y hy => by
        rw [List.mem_singleton] at hy; rw [hy]; exact hps1 x (List.mem_cons_self ..))
      simp only [pf_cons, pf_nil, add_zero] at this; exact this
    · exact intOn_pf_cont ps (pe_continuous q) (fun y hy => hps1 y (List.mem_cons_of_mem _ hy))
theorem wJ_eq (w : ℕ) (hw : w < 3) (t : ℝ) :
    wS (∅ : Finset (Fin 1)) w (fun _ => t) = pe (wJ w) t := by
  interval_cases w <;> simp [wS, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
theorem finset_fin1 (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  rcases Finset.eq_empty_or_nonempty S with h | ⟨i, hi⟩
  · exact Or.inl h
  · right; ext j
    simp only [Finset.mem_univ, iff_true]
    rwa [Subsingleton.elim j i]
theorem blockOK_J (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (σ : ℝ → ℝ)
    (hσ : ∀ t, 0 < t → σ t = pf ps t) : BlockOK (LD.J ps) (fun x : Fin 1 → ℝ => σ (x 0)) := by
  have hae : ∀ G : ℝ → ℝ, ∫ t in Ici 0, σ t * G t = ∫ t in Ici 0, pf ps t * G t := by
    intro G
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hσ t ht]
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdata] at h⟩
  · rw [Lam, setIntegral_Ici_fin1]
    rcases finset_fin1 S with rfl | rfl
    · simp only [Finset.sum_empty, Finset.card_empty]
      rw [show bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) from rfl, bval,
        momJ_eq ps hps hps1, ← hae, ← integral_mul_const]
      congr 1; funext t; rw [wJ_eq w hw]
    · rw [Finset.card_univ, Fintype.card_fin, show bdata (LD.J ps) 1 w = BD.r (w0 w) ps from rfl, bval, ← hae,
        ← integral_const_mul]
      congr 1; funext t
      rw [wS_univ w hw]
      have : ∑ i ∈ (Finset.univ : Finset (Fin 1)), (fun _ : Fin 1 => t) i = t := by simp
      rw [this]; ring
  · cases k with
    | zero => simp [bdata] at h
    | succ k =>
      simp only [bdata, BD.r.injEq] at h
      rw [← h.2]; exact hps
theorem pf_scalePcs (c : ℚ) (ps : List (ℚ × List ℚ)) (t : ℝ) :
    pf (scalePcs c ps) t = (c : ℝ) * pf ps t := by
  induction ps with
  | nil => simp [scalePcs]
  | cons x ps ih =>
    have e : scalePcs c (x :: ps) = (x.1, pscale c x.2) :: scalePcs c ps := rfl
    rw [e, pf_cons, pf_cons, ih, pc, pc]
    split_ifs
    · rw [pe_pscale]; ring
    · ring
theorem pf_append (l1 l2 : List (ℚ × List ℚ)) (t : ℝ) : pf (l1 ++ l2) t = pf l1 t + pf l2 t := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => rw [List.cons_append, pf_cons, pf_cons, ih]; ring
theorem pcsOK_scalePcs (c : ℚ) (ps : List (ℚ × List ℚ)) (h : PcsOK ps) : PcsOK (scalePcs c ps) := by
  induction ps with
  | nil => intro x hx; simp [scalePcs] at hx
  | cons a ps ih =>
    intro x hx
    have e : scalePcs c (a :: ps) = (a.1, pscale c a.2) :: scalePcs c ps := rfl
    rw [e, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h a (List.mem_cons_self ..)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
theorem pcsOK_append {l1 l2 : List (ℚ × List ℚ)} (h1 : PcsOK l1) (h2 : PcsOK l2) : PcsOK (l1 ++ l2) := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx
theorem pf_zero_gt1 (ps : List (ℚ × List ℚ)) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) {t : ℝ} (ht : 1 < t) : pf ps t = 0 := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    rw [pf_cons, ih (fun y hy => hps1 y (List.mem_cons_of_mem _ hy)), pc,
      if_neg (fun h => by linarith [h.2, hps1 x (List.mem_cons_self ..)]), add_zero]
theorem setIntegral_Ici_fin2 (G : (Fin 2 → ℝ) → ℝ) (hG : IntegrableOn G (Ici 0)) :
    ∫ x in Ici (0 : Fin 2 → ℝ), G x = ∫ u in Ici (0 : ℝ), ∫ v in Ici (0 : ℝ), G (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) := by
  rw [setIntegral_Ici_append (k := 1) (m := 1) G hG, setIntegral_Ici_fin1]
  refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
  rw [setIntegral_Ici_fin1]
theorem append_fin1_0 (u v : ℝ) : Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 2) = u :=
  Fin.append_left (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 1)
theorem append_fin1_1 (u v : ℝ) : Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (1 : Fin 2) = v :=
  Fin.append_right (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 1)
theorem finset_fin2 (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
theorem intOn_fin2_pf (ps1 ps2 : List (ℚ × List ℚ)) (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1)
    {H : (Fin 2 → ℝ) → ℝ} (hHm : Measurable H) {C : ℝ} (hHb : ∀ x ∈ Ici (0 : Fin 2 → ℝ), |H x| ≤ C) :
    IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * H x) (Ici 0) := by
  obtain ⟨M1, hM1⟩ := pf_bdd ps1
  obtain ⟨M2, hM2⟩ := pf_bdd ps2
  refine intOn_Ici_box (C := M1 * M2 * max C 0) (R := 1)
    ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul hHm)
    (fun x hx => ?_) (fun x _ hne i => ?_)
  · rw [abs_mul, abs_mul]
    have h1 := hM1 (x 0); have h2 := hM2 (x 1); have h3 := (hHb x hx).trans (le_max_left C 0)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3 (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
  · fin_cases i
    · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
    · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
theorem setIntegral_Ici_fin2_ae (ps1 ps2 : List (ℚ × List ℚ)) (σ1 σ2 : ℝ → ℝ)
    (hσ1 : ∀ t, 0 < t → σ1 t = pf ps1 t) (hσ2 : ∀ t, 0 < t → σ2 t = pf ps2 t)
    (G : (Fin 2 → ℝ) → ℝ) :
    ∫ x in Ici (0 : Fin 2 → ℝ), (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * G x =
      ∫ x in Ici (0 : Fin 2 → ℝ), (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * G x := by
  have h0 : ∀ i : Fin 2, MeasureTheory.volume {x : Fin 2 → ℝ | x i = 0} = 0 := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure ℝ)) i
    have hs : {x : Fin 2 → ℝ | x i = 0} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) i) ⁻¹' ({0} ×ˢ Set.univ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      rfl
    rw [hs]
    show (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = 0
    rw [hmp.measure_preimage (MeasurableSet.nullMeasurableSet ((measurableSet_singleton 0).prod MeasurableSet.univ)),
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ x ∂(volume.restrict (Ici (0 : Fin 2 → ℝ))), 0 < x 0 ∧ 0 < x 1 := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
      have h00 : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 := ae_iff.mpr (by simpa using h0 0)
      have h01 : ∀ᵐ x : Fin 2 → ℝ, x 1 ≠ 0 := ae_iff.mpr (by simpa using h0 1)
      exact h00.and h01
    filter_upwards [hne] with x ⟨hx0, hx1⟩ hxI
    exact ⟨lt_of_le_of_ne ((mem_Ici_iff x).mp hxI 0) hx0.symm, lt_of_le_of_ne ((mem_Ici_iff x).mp hxI 1) hx1.symm⟩
  refine setIntegral_congr_ae measurableSet_Ici ?_
  filter_upwards [ae_restrict_iff' measurableSet_Ici |>.mp hae] with x hx _
  obtain ⟨hpos0, hpos1⟩ := hx (by assumption)
  rw [hσ1 _ hpos0, hσ2 _ hpos1, hσ1 _ hpos1, hσ2 _ hpos0]
theorem int_prod_pf (ps1 ps2 : List (ℚ × List ℚ)) (h1 : PcsOK ps1) (h2 : PcsOK ps2)
    (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1) (q1 q2 : List ℚ) :
    ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (pe q1 (x 0) * pe q2 (x 1)) =
      ((momJ ps1 q1 : ℚ) : ℝ) * ((momJ ps2 q2 : ℚ) : ℝ) := by
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous q1).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous q2).continuousOn
  have hInt : IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe q1 (x 0) * pe q2 (x 1))) (Ici 0) := by
    obtain ⟨B1, hB1⟩ := pf_bdd ps1
    obtain ⟨B2, hB2⟩ := pf_bdd ps2
    refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
      ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
        (((pe_continuous q1).measurable.comp (measurable_pi_apply 0)).mul
          ((pe_continuous q2).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
    · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
      · have h0 := (mem_Ici_iff x).mp hx
        have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
        have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
          (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
          (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
      · push_neg at hle
        have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
          by_cases h0 : x 0 ≤ 1
          · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
          · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
        rw [hz, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
          (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
    · fin_cases i
      · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
      · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
  rw [setIntegral_Ici_fin2 _ hInt]
  have hin : ∀ u, ∫ v in Ici (0 : ℝ),
      pf ps1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
      pf ps2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
      (pe q1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
       pe q2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1)) =
      (pf ps1 u * pe q1 u) * ((momJ ps2 q2 : ℚ) : ℝ) := by
    intro u
    simp only [append_fin1_0, append_fin1_1]
    rw [momJ_eq ps2 h2 h2b, ← integral_const_mul]
    congr 1; funext v; ring
  simp_rw [hin]
  rw [integral_mul_const, ← momJ_eq ps1 h1 h1b]
theorem blockOK_J2 (ps1 ps2 : List (ℚ × List ℚ)) (h1 : PcsOK ps1) (h2 : PcsOK ps2)
    (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1)
    (σ1 σ2 : ℝ → ℝ) (hσ1 : ∀ t, 0 < t → σ1 t = pf ps1 t) (hσ2 : ∀ t, 0 < t → σ2 t = pf ps2 t) :
    BlockOK (LD.J2 ps1 ps2) (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => ?_⟩
  · have hS_eq : Lam (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) S w φ =
        ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) := by
      unfold Lam
      rw [show (fun x : Fin 2 → ℝ => (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * wS S w x * φ (∑ i ∈ S, x i)) =
          fun x => (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) from funext fun x => by ring]
      exact setIntegral_Ici_fin2_ae ps1 ps2 σ1 σ2 hσ1 hσ2 _
    rw [hS_eq]
    obtain ⟨Cφ, hCφ⟩ := hφ.bdd
    have hHalf : ∀ (pa pb : List (ℚ × List ℚ)), (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
        IntegrableOn (fun x : Fin 2 → ℝ => pf pa (x 0) * pf pb (x 1) * (wS S w x * φ (∑ i ∈ S, x i))) (Ici 0) := by
      intro pa pb ha hb
      obtain ⟨Ba, hBa⟩ := pf_bdd pa
      obtain ⟨Bb, hBb⟩ := pf_bdd pb
      refine intOn_Ici_box (C := Ba * Bb * (8 * max Cφ 0)) (R := 1)
        ((((pf_measurable pa).comp (measurable_pi_apply 0)).mul ((pf_measurable pb).comp (measurable_pi_apply 1))).mul
          ((wS_measurable S w).mul (hφ.meas.comp (by fun_prop)))) (fun x hx => ?_) (fun x _ hne i => ?_)
      · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
        · have h0 := (mem_Ici_iff x).mp hx
          have hw8 : |wS S w x| ≤ 8 := by
            have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
            have hX2 : ∑ i ∈ Sᶜ, x i ≤ 2 := by
              calc ∑ i ∈ Sᶜ, x i ≤ ∑ i : Fin 2, x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
                _ = x 0 + x 1 := Fin.sum_univ_two x
                _ ≤ 2 := by linarith
            have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            have hQ2 : ∑ i ∈ Sᶜ, x i ^ 2 ≤ 2 := by
              calc ∑ i ∈ Sᶜ, x i ^ 2 ≤ ∑ i : Fin 2, x i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
                _ = x 0 ^ 2 + x 1 ^ 2 := Fin.sum_univ_two _
                _ ≤ 2 := by nlinarith [h0 0, h0 1, hle.1, hle.2]
            unfold wS; split_ifs
            · norm_num
            · rw [abs_le]; constructor <;> nlinarith
            · rw [abs_le]; constructor <;> linarith
          have hφb := (hCφ _ (sum_nonneg_of_Ici hx S)).trans (le_max_left Cφ 0)
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hBa _) (hBb _) (abs_nonneg _) ((abs_nonneg _).trans (hBa 0)))
            (mul_le_mul hw8 hφb (abs_nonneg _) (by norm_num)) (by positivity)
            (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
        · push_neg at hle
          have hz : pf pa (x 0) * pf pb (x 1) = 0 := by
            by_cases h0 : x 0 ≤ 1
            · rw [pf_zero_gt1 pb hb (hle h0), mul_zero]
            · rw [pf_zero_gt1 pa ha (not_le.mp h0), zero_mul]
          rw [hz, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
            (mul_nonneg (by norm_num) (le_max_right Cφ 0))
      · fin_cases i
        · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pa ha (not_le.mp hgt)]; ring)
        · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pb hb (not_le.mp hgt)]; ring)
    have hSwap : ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)) =
        ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) *
          (wS S w (fun i => x (Equiv.swap 0 1 i)) * φ (∑ i ∈ S, x (Equiv.swap 0 1 i))) := by
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using
        (setIntegral_Ici_perm (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)))
          (Equiv.swap (0 : Fin 2) 1)).symm
    have hSplit : ∫ x in Ici (0 : Fin 2 → ℝ),
        (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) =
        (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (wS S w x * φ (∑ i ∈ S, x i))) +
        (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) := by
      have e : (fun x : Fin 2 → ℝ => (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i))) =
          fun x => pf ps1 (x 0) * pf ps2 (x 1) * (wS S w x * φ (∑ i ∈ S, x i)) +
            pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)) := by funext x; ring
      have h2' : IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) (Ici 0) := by
        have h' := hHalf ps2 ps1 h2b h1b
        have e' : (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) =
            fun x => pf ps2 (x 0) * pf ps1 (x 1) * (wS S w x * φ (∑ i ∈ S, x i)) := by funext x; ring
        rwa [e']
      rw [e, integral_add (hHalf ps1 ps2 h1b h2b) h2']
    rcases finset_fin2 S with rfl | rfl | rfl | rfl
    ·
      rw [hSplit, hSwap]
      have hsym : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) = wS ∅ w x := by
        intro x; unfold wS; simp only [Finset.compl_empty, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
        split_ifs <;> ring
      simp_rw [Finset.sum_empty, hsym]
      rw [← two_mul, Finset.card_empty, show bdata (LD.J2 ps1 ps2) 0 w = BD.a (momJ2 ps1 ps2 w) from rfl, bval]
      have econst : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (wS ∅ w x * φ 0)) =
          fun x => (pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ w x) * φ 0 := by funext x; ring
      rw [econst, integral_mul_const, ← mul_assoc]
      congr 1
      interval_cases w
      ·
        have ew : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 0 x) =
            fun x => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)) := by
          funext x; simp [wS, wJ_zero, pe_cons]
        rw [ew, int_prod_pf ps1 ps2 h1 h2 h1b h2b, show momJ2 ps1 ps2 0 = 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) from rfl]
        push_cast; ring
      ·
        have ew : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) 1 x =
            pe (wJ 1) (x 0) * pe (wJ 0) (x 1) + pe (wJ 0) (x 0) * pe (wJ 1) (x 1) -
            1 / 2 * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)) + pe (wJ 2) (x 0) * pe (wJ 2) (x 1) := by
          intro x; simp [wS, Fin.sum_univ_two, wJ_zero, wJ_one, wJ_two, pe_cons]; ring
        have hI : ∀ a b : ℕ, IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ a) (x 0) * pe (wJ b) (x 1))) (Ici 0) := by
          intro a b
          obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ a)).continuousOn
          obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ b)).continuousOn
          obtain ⟨B1, hB1⟩ := pf_bdd ps1; obtain ⟨B2, hB2⟩ := pf_bdd ps2
          refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
            ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
              (((pe_continuous (wJ a)).measurable.comp (measurable_pi_apply 0)).mul
                ((pe_continuous (wJ b)).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
          · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
            · have h0 := (mem_Ici_iff x).mp hx
              have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
              have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
              rw [abs_mul, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
                (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
                (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
            · push_neg at hle
              have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
                by_cases h0 : x 0 ≤ 1
                · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
                · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
              rw [hz, zero_mul, abs_zero]
              exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
                (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
          · fin_cases i
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
        have ef : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 1 x) = fun x =>
            ((pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 1) (x 0) * pe (wJ 0) (x 1)) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 1) (x 1))) -
              1 / 2 * (pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)))) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 2) (x 0) * pe (wJ 2) (x 1)) := by
          funext x; rw [ew]; ring
        rw [ef, integral_add, integral_sub, integral_add, integral_const_mul,
          int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          show momJ2 ps1 ps2 1 = 2 * (momJ ps1 (wJ 1) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 1) -
            1 / 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) + momJ ps1 (wJ 2) * momJ ps2 (wJ 2)) from rfl]
        · push_cast; ring
        · exact hI 1 0
        · exact hI 0 1
        · exact (hI 1 0).add (hI 0 1)
        · exact (hI 0 0).const_mul _
        · exact ((hI 1 0).add (hI 0 1)).sub ((hI 0 0).const_mul _)
        · exact hI 2 2
      ·
        have ew : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) 2 x =
            pe (wJ 2) (x 0) * pe (wJ 0) (x 1) + pe (wJ 0) (x 0) * pe (wJ 2) (x 1) := by
          intro x; simp [wS, Fin.sum_univ_two, wJ_zero, wJ_two, pe_cons]
        have hI : ∀ a b : ℕ, IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ a) (x 0) * pe (wJ b) (x 1))) (Ici 0) := by
          intro a b
          obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ a)).continuousOn
          obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ b)).continuousOn
          obtain ⟨B1, hB1⟩ := pf_bdd ps1; obtain ⟨B2, hB2⟩ := pf_bdd ps2
          refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
            ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
              (((pe_continuous (wJ a)).measurable.comp (measurable_pi_apply 0)).mul
                ((pe_continuous (wJ b)).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
          · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
            · have h0 := (mem_Ici_iff x).mp hx
              have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
              have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
              rw [abs_mul, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
                (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
                (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
            · push_neg at hle
              have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
                by_cases h0 : x 0 ≤ 1
                · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
                · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
              rw [hz, zero_mul, abs_zero]
              exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
                (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
          · fin_cases i
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
        have ef : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 2 x) = fun x =>
            pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 2) (x 0) * pe (wJ 0) (x 1)) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 2) (x 1)) := by
          funext x; rw [ew]; ring
        rw [ef, integral_add (hI 2 0) (hI 0 2), int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          show momJ2 ps1 ps2 2 = 2 * (momJ ps1 (wJ 2) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 2)) from rfl]
        push_cast; ring
    ·
      rw [Finset.card_singleton, show bdata (LD.J2 ps1 ps2) 1 w =
          BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) from rfl, bval, Rat.cast_one, one_mul]
      have hcomp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      have hw0 : ∀ x : Fin 2 → ℝ, wS ({0} : Finset (Fin 2)) w x = pe (wJ w) (x 1) := by
        intro x; interval_cases w <;> simp [wS, hcomp, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
      have hterm : ∀ (pa pb : List (ℚ × List ℚ)), PcsOK pb → (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          ∫ x in Ici (0 : Fin 2 → ℝ), pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * ∫ u in Ici 0, pf pa u * φ u := by
        intro pa pb hpb hap hbp
        rw [setIntegral_Ici_fin2 _ (hHalf pa pb hap hbp)]
        have hin : ∀ u, ∫ v in Ici (0 : ℝ),
            pf pa (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
            pf pb (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
            (wS {0} w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
              φ (∑ i ∈ ({0} : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * (pf pa u * φ u) := by
          intro u
          simp only [Finset.sum_singleton, hw0, append_fin1_0, append_fin1_1]
          rw [momJ_eq pb hpb hbp, ← integral_mul_const]
          congr 1; funext v; ring
        simp_rw [hin]
        rw [integral_const_mul]
      rw [hSplit]
      have h2eq : (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) =
          fun x => pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by
        funext x; ring
      rw [h2eq, hterm ps1 ps2 h2 h1b h2b, hterm ps2 ps1 h1 h2b h1b]
      have e : (fun t => pf (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) t * φ t) =
          fun t => ((momJ ps2 (wJ w) : ℚ) : ℝ) * (pf ps1 t * φ t) + ((momJ ps1 (wJ w) : ℚ) : ℝ) * (pf ps2 t * φ t) := by
        funext t; rw [pf_append, pf_scalePcs, pf_scalePcs]; ring
      rw [e, integral_add ((intOn_pf_adm ps1 hφ).const_mul _) ((intOn_pf_adm ps2 hφ).const_mul _),
        integral_const_mul, integral_const_mul]
    ·
      have hSwapS : ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) *
            (wS ({1} : Finset (Fin 2)) w x * φ (∑ i ∈ ({1} : Finset (Fin 2)), x i)) =
          ∫ x in Ici (0 : Fin 2 → ℝ),
            (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) *
              (wS ({0} : Finset (Fin 2)) w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by
        rw [← setIntegral_Ici_perm _ (Equiv.swap (0 : Fin 2) 1)]
        congr 1; funext x
        have hcomp1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
        have hcomp0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
        have hws : wS ({1} : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) = wS ({0} : Finset (Fin 2)) w x := by
          unfold wS; simp [hcomp1, hcomp0]
        simp only [Finset.sum_singleton, Equiv.swap_apply_left, Equiv.swap_apply_right, hws]
        ring
      rw [hSwapS, Finset.card_singleton, show bdata (LD.J2 ps1 ps2) 1 w =
          BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) from rfl, bval, Rat.cast_one, one_mul]
      have hcomp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      have hw0 : ∀ x : Fin 2 → ℝ, wS ({0} : Finset (Fin 2)) w x = pe (wJ w) (x 1) := by
        intro x; interval_cases w <;> simp [wS, hcomp, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
      have hHalf0 : ∀ (pa pb : List (ℚ × List ℚ)), (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          IntegrableOn (fun x : Fin 2 → ℝ => pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) (Ici 0) := by
        intro pa pb ha hb
        obtain ⟨Ba, hBa⟩ := pf_bdd pa; obtain ⟨Bb, hBb⟩ := pf_bdd pb
        obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ w)).continuousOn
        refine intOn_Ici_box (C := Ba * Bb * (max Mw 0 * max Cφ 0)) (R := 1)
          ((((pf_measurable pa).comp (measurable_pi_apply 0)).mul ((pf_measurable pb).comp (measurable_pi_apply 1))).mul
            ((wS_measurable {0} w).mul (hφ.meas.comp (by fun_prop)))) (fun x hx => ?_) (fun x _ hne i => ?_)
        · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
          · have h0 := (mem_Ici_iff x).mp hx
            have e1 := hMw (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs, ← hw0 x] at e1
            have e2 := (hCφ _ (sum_nonneg_of_Ici hx {0})).trans (le_max_left Cφ 0)
            rw [abs_mul, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hBa _) (hBb _) (abs_nonneg _) ((abs_nonneg _).trans (hBa 0)))
              (mul_le_mul (e1.trans (le_max_left Mw 0)) e2 (abs_nonneg _) (le_max_right Mw 0)) (by positivity)
              (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
          · push_neg at hle
            have hz : pf pa (x 0) * pf pb (x 1) = 0 := by
              by_cases h0 : x 0 ≤ 1
              · rw [pf_zero_gt1 pb hb (hle h0), mul_zero]
              · rw [pf_zero_gt1 pa ha (not_le.mp h0), zero_mul]
            rw [hz, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
              (mul_nonneg (le_max_right Mw 0) (le_max_right Cφ 0))
        · fin_cases i
          · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pa ha (not_le.mp hgt)]; ring)
          · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pb hb (not_le.mp hgt)]; ring)
      have hterm0 : ∀ (pa pb : List (ℚ × List ℚ)), PcsOK pb → (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          ∫ x in Ici (0 : Fin 2 → ℝ), pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * ∫ u in Ici 0, pf pa u * φ u := by
        intro pa pb hpb hap hbp
        rw [setIntegral_Ici_fin2 _ (hHalf0 pa pb hap hbp)]
        have hin : ∀ u, ∫ v in Ici (0 : ℝ),
            pf pa (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
            pf pb (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
            (wS {0} w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
              φ (∑ i ∈ ({0} : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * (pf pa u * φ u) := by
          intro u
          simp only [Finset.sum_singleton, hw0, append_fin1_0, append_fin1_1]
          rw [momJ_eq pb hpb hbp, ← integral_mul_const]
          congr 1; funext v; ring
        simp_rw [hin]
        rw [integral_const_mul]
      have hSplit0 : ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
          (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) +
          (∫ x in Ici (0 : Fin 2 → ℝ), pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) := by
        have e : (fun x : Fin 2 → ℝ => (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) =
            fun x => pf ps1 (x 0) * pf ps2 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) +
              pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by funext x; ring
        rw [e, integral_add (hHalf0 ps1 ps2 h1b h2b) (hHalf0 ps2 ps1 h2b h1b)]
      rw [hSplit0, hterm0 ps1 ps2 h2 h1b h2b, hterm0 ps2 ps1 h1 h2b h1b]
      have e : (fun t => pf (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) t * φ t) =
          fun t => ((momJ ps2 (wJ w) : ℚ) : ℝ) * (pf ps1 t * φ t) + ((momJ ps1 (wJ w) : ℚ) : ℝ) * (pf ps2 t * φ t) := by
        funext t; rw [pf_append, pf_scalePcs, pf_scalePcs]; ring
      rw [e, integral_add ((intOn_pf_adm ps1 hφ).const_mul _) ((intOn_pf_adm ps2 hφ).const_mul _),
        integral_const_mul, integral_const_mul]
    ·
      rw [hSplit, hSwap]
      have hsym : ∀ x : Fin 2 → ℝ, wS (Finset.univ : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) *
          φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), x (Equiv.swap 0 1 i)) =
          wS Finset.univ w x * φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), x i) := by
        intro x; rw [wS_univ w hw, wS_univ w hw, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
      simp_rw [hsym]
      rw [← two_mul, Finset.card_univ, Fintype.card_fin,
        show bdata (LD.J2 ps1 ps2) 2 w = BD.r2 (2 * w0 w) ps1 ps2 from rfl, bval]
      rw [setIntegral_Ici_fin2 _ (hHalf ps1 ps2 h1b h2b)]
      have hin : ∀ u, ∫ v in Ici (0 : ℝ),
          pf ps1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
          pf ps2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
          (wS Finset.univ w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
            φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
          ((w0 w : ℚ) : ℝ) * (pf ps1 u * ∫ v in Ici 0, pf ps2 v * φ (u + v)) := by
        intro u
        simp only [wS_univ w hw, Fin.sum_univ_two, append_fin1_0, append_fin1_1]
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; funext v; ring
      simp_rw [hin]
      rw [integral_const_mul]; push_cast; ring
  · cases k with
    | zero => simp [bdata] at h
    | succ k' =>
      cases k' with
      | zero =>
        change BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) = BD.r s ρ at h
        injection h with _ h2'
        rw [← h2']
        exact pcsOK_append (pcsOK_scalePcs _ _ h1) (pcsOK_scalePcs _ _ h2)
      | succ _ =>
        change BD.r2 (2 * w0 w) ps1 ps2 = BD.r s ρ at h
        exact absurd h (by simp)
  · cases k with
    | zero => simp [bdata] at h
    | succ k' =>
      cases k' with
      | zero =>
        change BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) = BD.r2 s r1 r2 at h
        exact absurd h (by simp)
      | succ _ =>
        change BD.r2 (2 * w0 w) ps1 ps2 = BD.r2 s r1 r2 at h
        injection h with _ h1' h2'
        rw [← h1', ← h2']
        exact ⟨h1, h2⟩
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

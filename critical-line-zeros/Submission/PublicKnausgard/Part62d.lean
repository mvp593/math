/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62c
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSSym
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem single_mul_f (n1 n2 : ℕ) (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (Kern.single n1 F1 * Kern.single n2 F2).f r u =
      ∑ S : Finset (Fin r), (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i)))
        else 0) * (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) := by
  rw [Kern.mul_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcompl : (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (Classical.decEq (Fin r)))) S) = (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (instDecidableEqFin r))) S) := by ext x; simp [Finset.mem_compl]
  rw [hcompl]
  simp only [Kern.single, Kern.restrict]
theorem conc_single_mul (n1 n2 : ℕ) (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) :
    Conc (Kern.single n1 F1 * Kern.single n2 F2) (n1 + n2) := by
  intro r hr u
  rw [single_mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  split_ifs with h1 h2
  · exfalso
    have hc := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at hc
    omega
  all_goals simp
theorem Dd_perm (P : Polynomial ℝ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    Dd P θ r (fun i => u (π i)) = Dd P θ r u := by
  unfold Dd
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_map_equiv]
  simp only [Finset.card_map, Finset.sum_map]
  have hsumc : ∀ f : Fin r → ℝ, ∑ i ∈ (Finset.map (Equiv.toEmbedding π) S)ᶜ, f i = ∑ x ∈ Sᶜ, f (π x) := by
    intro f
    refine Finset.sum_bij (fun i _ => π.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk] at hi
      simp only [Finset.mem_compl]
      intro hmem
      apply hi
      exact ⟨π.symm i, hmem, π.apply_symm_apply i⟩
    · intro a _ b _ h
      exact π.symm.injective h
    · intro b hb
      refine ⟨π b, ?_, ?_⟩
      · simp only [Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk]
        intro h
        obtain ⟨j, hj, hji⟩ := h
        have hbj : j = b := π.injective hji
        subst hbj
        simp only [Finset.mem_compl] at hb
        exact hb hj
      · simp
    · intro i _
      simp
  have hcompl : (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (Classical.decEq (Fin r)))) (Finset.map (Equiv.toEmbedding π) S)) = (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (instDecidableEqFin r))) (Finset.map (Equiv.toEmbedding π) S)) := by ext x; simp [Finset.mem_compl]
  rw [hcompl]
  simp only [hsumc, Equiv.coe_toEmbedding, Equiv.toEmbedding_apply]
  have hcomplS : (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (Classical.decEq (Fin r)))) S) = (@compl (Finset (Fin r)) (@BooleanAlgebra.toCompl (Finset (Fin r)) (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (instDecidableEqFin r))) S) := by ext x; simp [Finset.mem_compl]
  rw [hcomplS]
def permS {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) :
    Equiv.Perm (Fin (n1 + n2)) :=
  Equiv.ofBijective (fun i => Fin.addCases (fun a => S.orderEmbOfFin rfl (Fin.cast h1.symm a))
      (fun b => Sᶜ.orderEmbOfFin rfl (Fin.cast h2.symm b)) i)
    (Finite.injective_iff_bijective.mp (by
      intro i j hij
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left] at hij
          have := (S.orderEmbOfFin rfl).injective hij
          simp only [Fin.cast_inj] at this; rw [this]
        | right b =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have h1' := Finset.orderEmbOfFin_mem S rfl (Fin.cast h1.symm a)
          have h2' := Finset.orderEmbOfFin_mem Sᶜ rfl (Fin.cast h2.symm b)
          rw [hij] at h1'
          exact absurd h1' (Finset.mem_compl.mp h2')
      | right a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have h1' := Finset.orderEmbOfFin_mem S rfl (Fin.cast h1.symm b)
          have h2' := Finset.orderEmbOfFin_mem Sᶜ rfl (Fin.cast h2.symm a)
          rw [← hij] at h1'
          exact absurd h1' (Finset.mem_compl.mp h2')
        | right b =>
          simp only [Fin.addCases_right] at hij
          have := (Sᶜ.orderEmbOfFin rfl).injective hij
          simp only [Fin.cast_inj] at this; rw [this]))
theorem permS_left {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) (a : Fin n1) :
    permS S h1 h2 (Fin.castAdd n2 a) = S.orderEmbOfFin rfl (Fin.cast h1.symm a) := by
  simp [permS]
theorem permS_right {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) (b : Fin n2) :
    permS S h1 h2 (Fin.natAdd n1 b) = Sᶜ.orderEmbOfFin rfl (Fin.cast h2.symm b) := by
  simp [permS]
def gF {n1 n2 : ℕ} (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (u : Fin (n1 + n2) → ℝ) : ℝ :=
  F1 (fun i => u (Fin.castAdd n2 i)) * F2 (fun j => u (Fin.natAdd n1 j))
theorem intOn_mul_Dd {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * Dd P θ r u) (Ici 0) := by
  have hD := Dd_continuousOn hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
    (hD.mono Icc_subset_Ici_self)
  refine integrableOn_Ici_of_bdd (C := C * M) (R := R)
    (hH.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) (fun x hx => ?_)
    (fun x hx => hR x (left_ne_zero_of_mul hx))
  have hxB : x ∈ Icc (0 : Fin r → ℝ) (fun _ => R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  have h1 := hM x hxB
  rw [Real.norm_eq_abs] at h1
  rw [abs_mul]
  exact mul_le_mul (hC x) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC x))
theorem delta_single_mul {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    Delta P θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ * ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd P θ (n1 + n2) u := by
  rw [Delta_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd P θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd P θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      rw [if_pos h1, ← setIntegral_Ici_perm (fun u => gF F1 F2 u * Dd P θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, dif_pos h1, dif_pos h2, permS_left, permS_right, Dd_perm]
    · rw [if_neg h1]
      simp_all
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd P θ (n1 + n2) u) (Ici 0) := by
    intro S
    split_ifs with h1 h2
    · refine intOn_mul_Dd hP0 hθ ((hm1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
        (hm2.comp (Measurable.of_eval fun i => measurable_pi_apply _))) (C := C1 * C2) (R := R) ?_ ?_
      · intro u
        rw [abs_mul]
        exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC1 0))
      · intro u hu i
        have hA := hR1 _ (left_ne_zero_of_mul hu)
        have hB := hR2 _ (right_ne_zero_of_mul hu)
        by_cases hi : i ∈ S
        · obtain ⟨a, ha⟩ : ∃ a, S.orderEmbOfFin rfl a = i := by
            have hmem : i ∈ Set.range (S.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hi
            exact hmem
          have hAi := hA (Fin.cast h1 a)
          simp only [Fin.cast_cast, Fin.cast_eq_self] at hAi
          rwa [ha] at hAi
        · obtain ⟨b, hb⟩ : ∃ b, Sᶜ.orderEmbOfFin rfl b = i := by
            have hmem : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hi
            exact hmem
          have hcompl2 : (@compl (Finset (Fin (n1 + n2))) (@BooleanAlgebra.toCompl (Finset (Fin (n1 + n2))) (@Finset.booleanAlgebra (Fin (n1 + n2)) (Fin.fintype (n1 + n2)) (fun a b => Classical.propDecidable (a = b)))) S).card = Sᶜ.card := by congr 1; ext x; simp [Finset.mem_compl]
          have hBi := hB (Fin.cast (hcompl2.symm.trans (hcompl2.trans h2)) b)
          simp only [Fin.cast_cast, Fin.cast_eq_self] at hBi
          rwa [hb] at hBi
    all_goals simp
  rw [integral_finsetSum _ fun S _ => hint S, Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((Finset.univ : Finset (Finset (Fin (n1 + n2)))).filter fun S => S.card = n1).card =
      (n1 + n2).choose n1 := by
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcount, ← mul_assoc, Nat.choose_symm_add]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial n1 n2
  have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (n2.factorial : ℝ) ≠ 0 := by positivity
  have hf : ((n1 + n2).factorial : ℝ) ≠ 0 := by positivity
  have hc : (((n1 + n2).choose n2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← h]; push_cast
  field_simp
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSSym
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

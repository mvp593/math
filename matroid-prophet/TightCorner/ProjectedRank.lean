/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.NominalGenerators
import TightCorner.PathCost
import OAI.Probability.MatroidProphet.LayerRank
import OAI.Probability.MatroidProphet.Residual.Capped
import OAI.Probability.MatroidProphet.Residual.CappedTail

/-! Monotonicity of the nominal rank statistic under projecting the comparison set.

This is the order-theoretic step needed when the proof chooses witnesses inside the fixed
comparison optimum: their projected rank cannot exceed the full nominal statistic. -/

namespace TightCorner

open OAI.MatroidProphet OAI.MatroidProphet.Pivots

variable {α : Type*} [Fintype α]

/-- Restricting the candidate universe in every nominal layer cannot increase its rank
statistic. In particular, the statistic computed on a projected comparison set is bounded by
the statistic computed on the full set. -/
theorem nominalRankStatistic_mono_subset
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (O : Set α) (ε : Fin 2)
    {U V : Set α} (hUV : U ⊆ V) :
    nominalRankStatistic M hE κ D C T h U O ε ≤
      nominalRankStatistic M hE κ D C T h V O ε := by
  unfold nominalRankStatistic
  apply Finset.sum_le_sum
  intro b _
  apply conditionalRank_mono_left
  intro e he
  have he' : e ∈ nominalLayerSet M hE κ D C h U ε b \ O := he
  have heU : e ∈ nominalLayerSet M hE κ D C h U ε b := he'.1
  have heV : e ∈ nominalLayerSet M hE κ D C h V ε b := by
    rcases heU with ⟨heU, hrest⟩
    exact ⟨hUV heU, hrest⟩
  exact ⟨heV, he'.2⟩

/-- Enlarging the excluded mask can only decrease the nominal rank statistic. -/
theorem nominalRankStatistic_antitone_mask
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U : Set α) (ε : Fin 2)
    {O₁ O₂ : Set α} (hO : O₁ ⊆ O₂) :
    nominalRankStatistic M hE κ D C T h U O₂ ε ≤
      nominalRankStatistic M hE κ D C T h U O₁ ε := by
  classical
  unfold nominalRankStatistic
  apply Finset.sum_le_sum
  intro b hb
  apply conditionalRank_mono_left
  intro e he
  exact ⟨he.1, fun heO => he.2 (hO heO)⟩

/-- Choose rank witnesses using only a projected comparison set `Y`, while accounting their
cardinality against the full candidate-set statistic. This packages the projection step: the
witness labels remain inside `Y`, but monotonicity bounds their total size by the statistic on
`U`. -/
theorem nominal_projected_rank_witnesses
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (O : Set α) (ε : Fin 2)
    (Y U : Finset α) (hYU : Y ⊆ U) :
    ∃ W : ParityWindow (activation h) ε → Set α,
      (∀ b, W b ⊆ nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) ∧
      (∑ b, (W b).ncard) =
        nominalRankStatistic M hE κ D C T h (Y : Set α) O ε ∧
      (∀ b, nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O ⊆
        M.closure ((nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h) ∪ W b)) ∧
      ∃ Z : Finset α, Z ⊆ Y ∧
        Z.card ≤ nominalRankStatistic M hE κ D C T h (U : Set α) O ε ∧
        ∃ β : Z → ParityWindow (activation h) ε,
          ∀ b, (fun z : Z => z.val) '' {z | β z = b} = W b := by
  obtain ⟨W, hW, hsum, hspan, Z, hZY, hZcard, β, hβ⟩ :=
    nominal_rank_witnesses M hE κ D C T h Y O ε
  refine ⟨W, hW, hsum, hspan, Z, hZY, ?_, β, hβ⟩
  have hmono := nominalRankStatistic_mono_subset M hE κ D C T h O ε
    (U := (Y : Set α)) (V := (U : Set α)) (by
      intro x hx
      exact Finset.mem_coe.mpr (hYU (Finset.mem_coe.mp hx)))
  exact hZcard.trans hmono

/-- Layerwise independent generators from a projected comparison universe retain their exact
closure-spanning property, with aggregate size bounded by the full-universe statistic. -/
theorem nominal_projected_independent_generators
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (Y U : Finset α)
    (hYU : Y ⊆ U) (O : Set α) (ε : Fin 2) :
    ∃ R K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.IsBasis (R b)
        (nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, K b ⊆
        (nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) \
          M.closure (nominalPath M hE κ D C h (b.val.val - 2) ∪
            lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, M.Indep (R b ∪ K b)) ∧
      (∀ b, M.closure (R b ∪ K b) =
        M.closure ((nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h) ∪
          (nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O))) ∧
      (∑ b, (K b).ncard) ≤
        nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
  obtain ⟨R, K, hR, hK, hInd, hSpan, hsum⟩ :=
    nominal_independent_generators M hE κ D C T h Y O ε
  refine ⟨R, K, hR, hK, hInd, hSpan, ?_⟩
  rw [hsum]
  exact nominalRankStatistic_mono_subset M hE κ D C T h O ε
    (U := (Y : Set α)) (V := (U : Set α)) (by
      intro x hx
      exact Finset.mem_coe.mpr (hYU (Finset.mem_coe.mp hx)))

/-- Projected independent generators remain rank-accounted by the full candidate universe.
This combines layerwise independent extensions with the comparison-set projection. -/
theorem nominal_projected_independent_generator_union
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (Y U : Finset α)
    (hYU : Y ⊆ U) (O : Set α) (ε : Fin 2) :
    ∃ R K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.IsBasis (R b)
        (nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, K b ⊆
        (nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) \
          M.closure (nominalPath M hE κ D C h (b.val.val - 2) ∪
            lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, M.Indep (R b ∪ K b)) ∧
      ∃ Z : Finset α, (Z : Set α) = ⋃ b, K b ∧ Z ⊆ Y ∧
        Disjoint (Z : Set α) O ∧
        Z.card ≤ nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
  obtain ⟨R, K, hR, hK, hInd, Z, hZ, hZY, hZO, hZcard⟩ :=
    nominal_independent_generator_union M hE κ D C T h Y O ε
  refine ⟨R, K, hR, ?_, hInd, Z, hZ, hZY, hZO, ?_⟩
  · intro b
    simpa only [Finset.coe_subset] using (hK b)
  · rw [hZcard]
    exact nominalRankStatistic_mono_subset M hE κ D C T h O ε
      (U := (Y : Set α)) (V := (U : Set α)) (by
        intro x hx
        exact Finset.mem_coe.mpr (hYU (Finset.mem_coe.mp hx)))

/-- Collect the projected layer generators without losing their layerwise closure witnesses.
The union is contained in the projected comparison set, avoids the comparison mask, and has
finite cardinality bounded by the full candidate-set rank statistic. -/
theorem nominal_projected_independent_generator_union_with_span
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (Y U : Finset α)
    (hYU : Y ⊆ U) (O : Set α) (ε : Fin 2) :
    ∃ R K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.IsBasis (R b)
        (nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, K b ⊆
        (nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) \
          M.closure (nominalPath M hE κ D C h (b.val.val - 2) ∪
            lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, M.Indep (R b ∪ K b)) ∧
      (∀ b, M.closure (R b ∪ K b) =
        M.closure ((nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h) ∪
          (nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O))) ∧
      ∃ Z : Set α, Z = ⋃ b, K b ∧ Z ⊆ (Y : Set α) ∧ Disjoint Z O ∧
        Z.ncard ≤ nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
  classical
  obtain ⟨R, K, hR, hK, hInd, hSpan, hsum⟩ :=
    nominal_projected_independent_generators M hE κ D C T h Y U hYU O ε
  let Z : Set α := ⋃ b, K b
  have hd : Pairwise (fun b c => Disjoint (K b) (K c)) := by
    intro b c hbc
    apply (nominalLayerSet_disjoint M hE κ D C h (Y : Set α) ε hbc).mono
    · intro e he
      exact (hK b he).1.1
    · intro e he
      exact (hK c he).1.1
  have hu : Z.ncard = ∑ b, (K b).ncard := by
    dsimp [Z]
    simpa only [finsum_eq_sum_of_fintype] using
      Set.ncard_iUnion_of_finite (fun b => Set.toFinite (K b)) hd
  refine ⟨R, K, hR, hK, hInd, hSpan, Z, rfl, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
    exact nominalLayerSet_subset M hE κ D C h (Y : Set α) ε b ((hK b hb).1.1)
  · apply Set.disjoint_left.mpr
    intro e he hO
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
    exact (hK b hb).1.2 hO
  · rw [hu]
    exact hsum

/-- Projected residual capture retains the upstream capped-family certificate while charging
its safety statistic to the full comparison universe. The projected rank hypothesis and density
budget are explicit, so this is a usable interface for the later tail estimate. -/
theorem exists_projected_captured_residualQ
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (Y U : Finset α) (hYU : Y ⊆ U)
    (O I : Set α) (hDY : D h ⊆ (Y : Set α)) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (hDq : (D h).ncard / κ ≤ q)
    (hzsmall : nominalRankStatistic M hE κ D C T h (Y : Set α) O ε ≤ q) :
    ∃ R ∈ labeledResidualFamilyQ M Y q (guardedPath M hE κ D C h)
        (activation h) ε (fun b => lowerCompetition M hE κ D C T b.val.val h),
      (R : Set α) ⊆ O ∧ safeLayerStatistic M hE κ D C T h (Y : Set α) I ε ≤
        κ * nominalRankStatistic M hE κ D C T h (U : Set α) O ε + R.card := by
  have hmono := nominalRankStatistic_mono_subset M hE κ D C T h O ε
    (U := (Y : Set α)) (V := (U : Set α)) (by
      intro x hx
      exact Finset.mem_coe.mpr (hYU (Finset.mem_coe.mp hx)))
  obtain ⟨R, hR, hRO, hbound⟩ := exists_captured_residualQ M hE κ hκ D C T h Y O I
    hDY hI hnonloop ε q hDq hzsmall
  refine ⟨R, hR, hRO, ?_⟩
  exact hbound.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left κ hmono) R.card)

/-- Specialize projected residual capture to the natural group-size budget. The density
budget follows directly from `D h ⊆ Y`, leaving only the projected nominal-rank cap. -/
theorem exists_projected_captured_residualQ_card
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (Y U : Finset α) (hYU : Y ⊆ U)
    (O I : Set α) (hDY : D h ⊆ (Y : Set α)) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2)
    (hzsmall : nominalRankStatistic M hE κ D C T h (Y : Set α) O ε ≤ Y.card / κ) :
    ∃ R ∈ labeledResidualFamilyQ M Y (Y.card / κ) (guardedPath M hE κ D C h)
        (activation h) ε (fun b => lowerCompetition M hE κ D C T b.val.val h),
      (R : Set α) ⊆ O ∧ safeLayerStatistic M hE κ D C T h (Y : Set α) I ε ≤
        κ * nominalRankStatistic M hE κ D C T h (U : Set α) O ε + R.card := by
  have hcard : (D h).ncard ≤ Y.card := by
    simpa using Set.ncard_mono hDY
  have hDq : (D h).ncard / κ ≤ Y.card / κ := Nat.div_le_div_right hcard
  exact exists_projected_captured_residualQ M hE κ hκ D C T h Y U hYU O I hDY hI
    hnonloop ε (Y.card / κ) hDq hzsmall

/-- The capped transfer-gap estimate on a projected comparison set can be charged to the
nominal rank statistic of the full universe. This is the deterministic safety-to-rank interface
needed before taking expectations over the masks. -/
theorem projected_safe_le_full_rank_add_capped_gap
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (Y U S : Finset α) (hYU : Y ⊆ U)
    (O I : Set α) (hDY : D h ⊆ (Y : Set α)) (hI : I ⊆ D h)
    (hS : S ⊆ Y) (hOS : O ∩ (Y : Set α) ⊆ (S : Set α))
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ) :
    (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ) ≤
      (κ : ℝ) * nominalRankStatistic M hE κ D C T h (U : Set α) O ε +
        (capturedMax (labeledResidualFamilyQ M Y q (guardedPath M hE κ D C h)
          (activation h) ε (fun b => lowerCompetition M hE κ D C T b.val.val h)) S : ℝ) +
        (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  have hgap := nominalTransferGap_le_capped M hE κ hκ D C T h Y S O I
    hDY hI hS hOS hnonloop ε q
  have hsafe := safe_le_rank_add_gap M hE κ D C T h (Y : Set α) O I ε
  have hmono := nominalRankStatistic_mono_subset M hE κ D C T h O ε
    (U := (Y : Set α)) (V := (U : Set α)) (by
      intro x hx
      exact Finset.mem_coe.mpr (hYU (Finset.mem_coe.mp hx)))
  have hrank : (κ : ℝ) *
      (nominalRankStatistic M hE κ D C T h (Y : Set α) O ε : ℝ) ≤
      (κ : ℝ) * nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmono) (by positivity)
  linarith

/-- Residual families can budget density generators against the full ground set while their
sample labels lie in a projected comparison set. This avoids requiring every random density
sample to land inside that projection. -/
noncomputable def projectedLabeledResidualFamilyQ
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (budget Y : Finset α) (q : ℕ) (F : ℤ → Set α)
    (a : ℤ) (ε : Fin 2) (K : ParityWindow a ε → Set α) : Finset (Finset α) :=
  (integerResidualFamily M budget q F a ε K (groupLabel Y)).image
    (fun R => R.image (groupLabel Y))

/-- The nominal residual's projected labeling is encoded in the family with a larger density
budget. -/
theorem nominal_residual_mem_projected_familyQ
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C : ℕ → Set α) (h : ℕ) (budget Y Z : Finset α)
    (hDY : D h ⊆ (budget : Set α)) (hY : Y ⊆ budget) (hZ : Z ⊆ Y)
    (q : ℕ) (hDq : (D h).ncard / κ ≤ q) (hZq : Z.card ≤ q)
    (ε : Fin 2) (K : ParityWindow (activation h) ε → Set α)
    (hK : ∀ b, K b ⊆ guardedPath M hE κ D C h b.val.val)
    (β : Z → ParityWindow (activation h) ε)
    (hz : ∀ w, w.val ∈ nominalPath M hE κ D C h (β w).val.val)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) :
    (integerResidual M (nominalPath M hE κ D C h) (groupLabel Y)
      (activation h) ε K (fun w : Z => w.val) β).image (groupLabel Y) ∈
      projectedLabeledResidualFamilyQ M budget Y q
        (guardedPath M hE κ D C h) (activation h) ε K := by
  have hZbudget : Z ⊆ budget := Finset.Subset.trans hZ hY
  have hnonloop' : ∀ f, groupLabel Y f ∉ M.closure ∅ := by
    intro f
    exact hnonloop (groupLabel Y f) (groupLabel_mem Y f)
  have hmem := nominal_residual_mem_familyQ M hE κ hκ D C h budget Z hDY hZbudget q
    hDq hZq ε K hK β hz (groupLabel Y) hnonloop'
  exact Finset.mem_image.mpr ⟨_, hmem, rfl⟩

/-- Increasing the universe size cannot decrease the truncated binomial sum. -/
lemma binomialSum_mono_universe {n m d : ℕ} (hn : n ≤ m) :
    OAI.MatroidProphet.Pivots.binomialSum n d ≤
      OAI.MatroidProphet.Pivots.binomialSum m d := by
  unfold OAI.MatroidProphet.Pivots.binomialSum
  apply Finset.sum_le_sum
  intro k hk
  exact Nat.choose_le_choose k hn

/-- The generalized projected residual family retains the source exponential cardinality
bound, with the larger generator universe controlling its size even though its tests are
indexed only by the projection. -/
theorem projectedLabeledResidualFamilyQ_card
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (budget Y : Finset α)
    (hBudget : budget.Nonempty) (hY : Y.card ≤ budget.card)
    (q : ℕ) (κ : ℝ) (hκ : 2 ≤ κ)
    (hq : (q : ℝ) ≤ (budget.card : ℝ) / κ)
    (F : ℤ → Set α) (a : ℤ) (ε : Fin 2)
    (K : ParityWindow a ε → Set α) :
    ((projectedLabeledResidualFamilyQ M budget Y q F a ε K).card : ℝ) ≤
      Real.exp (OAI.MatroidProphet.Pivots.residualExponent κ * budget.card) := by
  obtain ⟨d, hd⟩ := hBudget
  have hc :
      ((integerResidualFamily M budget q F a ε K (groupLabel Y)).image
        (fun R => R.image (groupLabel Y))).card ≤
        (integerResidualFamily M budget q F a ε K (groupLabel Y)).card :=
    Finset.card_image_le
  have hsharp : (integerResidualFamily M budget q F a ε K (groupLabel Y)).card ≤
      OAI.MatroidProphet.Pivots.binomialSum budget.card q ^ 2 *
        (4 ^ q * OAI.MatroidProphet.Pivots.binomialSum Y.card q) *
        (4 ^ (2 * q) * OAI.MatroidProphet.Pivots.binomialSum Y.card (2 * q)) := by
    unfold integerResidualFamily
    apply OAI.MatroidProphet.Pivots.card_residualFamily_le_sharp M d budget q _ _ _ _
      (groupLabel Y) (by simp [hE]) (by intro; simp [hE]) (by intro; simp [hE])
  have hnq : (q : ℝ) ≤ (budget.card : ℝ) / κ := hq
  have hexp := OAI.MatroidProphet.Pivots.residual_sharp_product_le_exp
      budget.card q κ hκ hnq
  have hnY : Y.card ≤ budget.card := hY
  have hbq := binomialSum_mono_universe (d := q) hnY
  have hb2q := binomialSum_mono_universe (d := 2 * q) hnY
  have hprod :
      (((OAI.MatroidProphet.Pivots.binomialSum budget.card q) ^ 2 *
        (4 ^ q * OAI.MatroidProphet.Pivots.binomialSum Y.card q) *
        (4 ^ (2 * q) * OAI.MatroidProphet.Pivots.binomialSum Y.card (2 * q)) : ℕ) : ℝ) ≤
      (((OAI.MatroidProphet.Pivots.binomialSum budget.card q) ^ 2 *
        (4 ^ q * OAI.MatroidProphet.Pivots.binomialSum budget.card q) *
        (4 ^ (2 * q) * OAI.MatroidProphet.Pivots.binomialSum budget.card (2 * q)) : ℕ) : ℝ) := by
    exact_mod_cast (by
      gcongr)
  have hcard :
      ((projectedLabeledResidualFamilyQ M budget Y q F a ε K).card : ℝ) ≤
        (((OAI.MatroidProphet.Pivots.binomialSum budget.card q) ^ 2 *
          (4 ^ q * OAI.MatroidProphet.Pivots.binomialSum Y.card q) *
          (4 ^ (2 * q) * OAI.MatroidProphet.Pivots.binomialSum Y.card (2 * q)) : ℕ) : ℝ) := by
    unfold projectedLabeledResidualFamilyQ
    exact (show ((Finset.image (fun R : Finset (Fin Y.card) => R.image (groupLabel Y))
        (integerResidualFamily M budget q F a ε K (groupLabel Y))).card : ℝ) ≤
        (integerResidualFamily M budget q F a ε K (groupLabel Y)).card by
          exact_mod_cast hc).trans (by exact_mod_cast hsharp)
  exact hcard.trans (hprod.trans hexp)

/-- Every member of the projected residual family is supported on its label set. -/
lemma projectedLabeledResidualFamilyQ_subsets
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (budget Y : Finset α) (q : ℕ) (F : ℤ → Set α)
    (a : ℤ) (ε : Fin 2) (K : ParityWindow a ε → Set α) :
    ∀ R ∈ projectedLabeledResidualFamilyQ M budget Y q F a ε K, R ⊆ Y := by
  rintro R hR e he
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  exact groupLabel_mem Y i

/-- Integrate a pointwise safety estimate over independent mask bits. This is the
expectation step needed to feed the deterministic projected-residual inequality into the
layerwise path-rank accounting: deterministic rank charges remain unchanged, while only the
captured residual term is averaged. -/
theorem bitsExpectation_of_pointwise_safety_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    (maskRate : α → ℝ) (budget : Finset α)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRate1 : ∀ e, maskRate e ≤ 1)
    (safe residual : Finset α → ℝ) (rankCharge fallback : ℝ)
    (hpoint : ∀ S ⊆ budget, safe S ≤ rankCharge + residual S + fallback) :
    OAI.MatroidProphet.bitsExpectation maskRate budget safe ≤
      rankCharge + OAI.MatroidProphet.bitsExpectation maskRate budget residual + fallback := by
  have hmono := OAI.MatroidProphet.bitsExpectation_mono maskRate hRate0 hRate1 budget
    (f := safe) (g := fun S => rankCharge + residual S + fallback) hpoint
  have hrewrite : OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun S => rankCharge + residual S + fallback) =
      rankCharge + OAI.MatroidProphet.bitsExpectation maskRate budget residual + fallback := by
    calc
      _ = OAI.MatroidProphet.bitsExpectation maskRate budget
            (fun S => rankCharge + residual S) +
          OAI.MatroidProphet.bitsExpectation maskRate budget (fun _ => fallback) := by
            rw [OAI.MatroidProphet.bitsExpectation_add]
      _ = _ := by
            rw [OAI.MatroidProphet.bitsExpectation_add,
              OAI.MatroidProphet.bitsExpectation_const,
              OAI.MatroidProphet.bitsExpectation_const]
  rw [hrewrite] at hmono
  exact hmono

/-- Capturing more labels cannot decrease the largest fully captured residual. -/
lemma capturedMax_mono_subset {α : Type*} (F : Finset (Finset α))
    {S T : Finset α} (hST : S ⊆ T) :
    OAI.MatroidProphet.capturedMax F S ≤ OAI.MatroidProphet.capturedMax F T := by
  classical
  unfold OAI.MatroidProphet.capturedMax
  apply Finset.sup_le
  intro R hR
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨(Finset.mem_filter.mp hR).1, ?_⟩
  exact (Finset.mem_filter.mp hR).2.trans hST

/-- Integrate a pointwise bound with both a random rank charge and a random residual charge. -/
theorem bitsExpectation_of_pointwise_two_random_charges
    {α : Type*} [Fintype α] [DecidableEq α]
    (maskRate : α → ℝ) (budget : Finset α)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRate1 : ∀ e, maskRate e ≤ 1)
    (f rank residual : Finset α → ℝ) (a fallback : ℝ)
    (hpoint : ∀ S ⊆ budget, f S ≤ a * rank S + residual S + fallback) :
    OAI.MatroidProphet.bitsExpectation maskRate budget f ≤
      a * OAI.MatroidProphet.bitsExpectation maskRate budget rank +
        OAI.MatroidProphet.bitsExpectation maskRate budget residual + fallback := by
  have hmono := OAI.MatroidProphet.bitsExpectation_mono maskRate hRate0 hRate1 budget
    (f := f) (g := fun S => a * rank S + residual S + fallback) hpoint
  have hmul : OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun S => a * rank S) =
      a * OAI.MatroidProphet.bitsExpectation maskRate budget rank := by
    unfold OAI.MatroidProphet.bitsExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  have hrewrite : OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun S => a * rank S + residual S + fallback) =
      a * OAI.MatroidProphet.bitsExpectation maskRate budget rank +
        OAI.MatroidProphet.bitsExpectation maskRate budget residual + fallback := by
    calc
      _ = OAI.MatroidProphet.bitsExpectation maskRate budget
            (fun S => a * rank S + residual S) +
          OAI.MatroidProphet.bitsExpectation maskRate budget (fun _ => fallback) := by
            rw [OAI.MatroidProphet.bitsExpectation_add]
      _ = _ := by
            rw [OAI.MatroidProphet.bitsExpectation_add, hmul,
              OAI.MatroidProphet.bitsExpectation_const]
  rw [hrewrite] at hmono
  exact hmono

/-- The residual-family exponent is nonnegative throughout the admissible range `κ ≥ 2`. -/
lemma projected_residualExponent_nonneg (κ : ℝ) (hκ : 2 ≤ κ) :
    0 ≤ OAI.MatroidProphet.Pivots.residualExponent κ := by
  have hκ0 : 0 < κ := by linarith
  have hlogκ : 0 ≤ Real.log κ := Real.log_nonneg (by linarith)
  have hloghalf : 0 ≤ Real.log (κ / 2) := Real.log_nonneg (by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    norm_num
    linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold OAI.MatroidProphet.Pivots.residualExponent
  apply div_nonneg
  · positivity
  · exact hκ0.le

/-- Expected captured maximum for the projected labeled residual family. The mask bits may
have nonuniform rates bounded by `ρ`; the family-size estimate is charged to the larger
budget universe, while residual members remain supported on `Y`. -/
theorem projectedLabeledResidualFamilyQ_expected_capturedMax
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (budget Y : Finset α)
    (hBudget : budget.Nonempty) (hY : Y ⊆ budget)
    (q : ℕ) (κ : ℝ) (hκ : 2 ≤ κ)
    (hq : (q : ℝ) ≤ (budget.card : ℝ) / κ)
    (F : ℤ → Set α) (a : ℤ) (ε : Fin 2)
    (K : ParityWindow a ε → Set α) (maskRate : α → ℝ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRateρ : ∀ e, maskRate e ≤ ρ) :
    OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun S => (OAI.MatroidProphet.capturedMax
        (projectedLabeledResidualFamilyQ M budget Y q F a ε K) S : ℝ)) ≤
      OAI.MatroidProphet.Pivots.residualExponent κ * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) := by
  have hcard := projectedLabeledResidualFamilyQ_card M hE budget Y hBudget
    (Finset.card_le_card hY) q κ hκ hq F a ε K
  have hsub := projectedLabeledResidualFamilyQ_subsets M budget Y q F a ε K
  have hfamily : ∀ R ∈ projectedLabeledResidualFamilyQ M budget Y q F a ε K, R ⊆ budget := by
    intro R hR
    exact (hsub R hR).trans hY
  exact OAI.MatroidProphet.bitsExpectation_capturedMax_le maskRate ρ
    hRate0 hRateρ hρ0 hρ1 budget
    (projectedLabeledResidualFamilyQ M budget Y q F a ε K) hfamily
    (OAI.MatroidProphet.Pivots.residualExponent κ)
    (projected_residualExponent_nonneg κ hκ) hcard

/-- Capture the projected nominal residual without assuming the density sample lies in
`Y`: its generators are budgeted against `budget`, but its labels are drawn from `Y`. -/
theorem exists_projected_captured_residualQ_budget
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (budget Y : Finset α)
    (hDY : D h ⊆ (budget : Set α)) (hY : Y ⊆ budget)
    (O I : Set α) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (hDq : (D h).ncard / κ ≤ q)
    (hzsmall : nominalRankStatistic M hE κ D C T h (Y : Set α) O ε ≤ q) :
    ∃ R ∈ projectedLabeledResidualFamilyQ M budget Y q
        (guardedPath M hE κ D C h) (activation h) ε
        (fun b => lowerCompetition M hE κ D C T b.val.val h),
      (R : Set α) ⊆ O ∧ safeLayerStatistic M hE κ D C T h (Y : Set α) I ε ≤
        κ * nominalRankStatistic M hE κ D C T h (budget : Set α) O ε + R.card := by
  classical
  obtain ⟨W, hW, hsum, hspan, Z, hZY, hZcard, β, hβ⟩ :=
    nominal_rank_witnesses M hE κ D C T h Y O ε
  let R := (Set.toFinite (nominalResidualSet M hE κ D C T h (Y : Set α) ε W)).toFinset
  have hmask : (R : Set α) ⊆ O := by
    intro e he
    exact residualUnion_subset_mask M _ _ W O hspan ((Set.Finite.mem_toFinset _).mp he)
  have hdet : safeLayerStatistic M hE κ D C T h (Y : Set α) I ε ≤
      κ * nominalRankStatistic M hE κ D C T h (Y : Set α) O ε + R.card := by
    have h := safeStatistic_le_witness_residual M hE κ D C T h (Y : Set α) I hI ε W
    rwa [hsum, Set.ncard_eq_toFinset_card] at h
  have hmono := nominalRankStatistic_mono_subset M hE κ D C T h O ε
    (U := (Y : Set α)) (V := (budget : Set α)) (by
      intro x hx
      exact Finset.mem_coe.mpr (hY (Finset.mem_coe.mp hx)))
  refine ⟨R, ?_, hmask, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨integerResidual M (nominalPath M hE κ D C h) (groupLabel Y)
        (activation h) ε (fun b => lowerCompetition M hE κ D C T b.val.val h)
        (fun w : Z => w.val) β, ?_, ?_⟩
    · apply nominal_residual_mem_familyQ M hE κ hκ D C h budget Z hDY
        (Finset.Subset.trans hZY hY) q hDq (hZcard.trans hzsmall) ε
        (fun b => lowerCompetition M hE κ D C T b.val.val h)
        (fun b => lowerCompetition_subset_guarded M hE κ D C T b.val.val h) β
      · intro w
        have hw : w.val ∈ W (β w) := by
          rw [← hβ (β w)]
          exact ⟨w, rfl, rfl⟩
        exact (hW (β w) hw).1.2.2.2.1
      · intro f
        exact hnonloop (groupLabel Y f) (groupLabel_mem Y f)
    · exact nominalResidualSet_eq_labeled M hE κ D C T h Y Z ε W β hβ
  · exact hdet.trans (Nat.add_le_add_right (Nat.mul_le_mul_left κ hmono) R.card)

/-- Deterministic capped safety inequality for projected labels with a separate
full-universe generator budget. -/
lemma projected_safeLayer_le_capped_budget
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (budget Y S : Finset α)
    (hDY : D h ⊆ (budget : Set α)) (hY : Y ⊆ budget)
    (O I : Set α) (hI : I ⊆ D h) (hS : S ⊆ Y)
    (hOS : O ∩ (Y : Set α) ⊆ (S : Set α))
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ) :
    (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ) ≤
      (κ : ℝ) * nominalRankStatistic M hE κ D C T h (budget : Set α) O ε +
        (capturedMax (projectedLabeledResidualFamilyQ M budget Y q
          (guardedPath M hE κ D C h) (activation h) ε
          (fun b => lowerCompetition M hE κ D C T b.val.val h)) S : ℝ) +
        (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  classical
  set F := projectedLabeledResidualFamilyQ M budget Y q
    (guardedPath M hE κ D C h) (activation h) ε
    (fun b => lowerCompetition M hE κ D C T b.val.val h)
  set z := nominalRankStatistic M hE κ D C T h (budget : Set α) O ε
  set σ := safeLayerStatistic M hE κ D C T h (Y : Set α) I ε
  have hcap0 : (0 : ℝ) ≤ capturedMax F S := Nat.cast_nonneg _
  have hσY : (σ : ℝ) ≤ Y.card := by
    have hs := safeLayerStatistic_le_ncard M hE κ D C T h (Y : Set α) I ε
    rw [Set.ncard_coe_finset] at hs
    exact_mod_cast hs
  have hσD : σ ≤ (D h).ncard :=
    (safeLayerStatistic_le_sample M hE κ D C T h (Y : Set α) I ε).trans
      (Set.ncard_le_ncard hI (Set.toFinite _))
  by_cases hq : (D h).ncard / κ ≤ q
  · by_cases hz : z ≤ (D h).ncard / κ
    · have hmono := nominalRankStatistic_mono_subset M hE κ D C T h O ε
        (U := (Y : Set α)) (V := (budget : Set α)) (by
          intro x hx
          exact Finset.mem_coe.mpr (hY (Finset.mem_coe.mp hx)))
      obtain ⟨R, hR, hRO, hdet⟩ := exists_projected_captured_residualQ_budget
        M hE κ hκ D C T h budget Y hDY hY O I hI hnonloop ε q hq (hmono.trans (hz.trans hq))
      have hRY := projectedLabeledResidualFamilyQ_subsets M budget Y q
        (guardedPath M hE κ D C h) (activation h) ε
        (fun b => lowerCompetition M hE κ D C T b.val.val h) R hR
      have hRS : R ⊆ S := fun e he => hOS ⟨hRO he, hRY he⟩
      have hcap : (R.card : ℝ) ≤ capturedMax F S := by
        exact_mod_cast card_le_capturedMax F S R hR hRS
      have hdet' : (σ : ℝ) ≤ (κ : ℝ) * z + R.card := by exact_mod_cast hdet
      change (σ : ℝ) ≤ (κ : ℝ) * z + capturedMax F S + _
      have hind : (if q < (D h).ncard / κ then (1 : ℝ) else 0) = 0 := by
        rw [if_neg]; omega
      rw [hind, mul_zero, add_zero]
      linarith
    · have hlt : (D h).ncard < κ * z := by
        have h1 : (D h).ncard / κ + 1 ≤ z := by omega
        have h2 := Nat.lt_mul_div_succ (D h).ncard hκ
        calc (D h).ncard < κ * ((D h).ncard / κ + 1) := h2
          _ ≤ κ * z := Nat.mul_le_mul_left κ h1
      have hσz : (σ : ℝ) ≤ (κ : ℝ) * z := by exact_mod_cast hσD.trans hlt.le
      change (σ : ℝ) ≤ (κ : ℝ) * z + capturedMax F S + _
      have hind : (if q < (D h).ncard / κ then (1 : ℝ) else 0) = 0 := by
        rw [if_neg]; omega
      rw [hind, mul_zero, add_zero]
      linarith
  · change (σ : ℝ) ≤ (κ : ℝ) * z + capturedMax F S + _
    have hind : (if q < (D h).ncard / κ then (1 : ℝ) else 0) = 1 := by
      rw [if_pos]; omega
    rw [hind, mul_one]
    have hz0 : (0 : ℝ) ≤ (κ : ℝ) * z := by positivity
    linarith

/-- Expected projected safety with a random mask `O`: apply the deterministic bound to
`O ∩ Y`, then dominate its captured residual by the one on the full mask `O`. The rank charge
remains random and is exposed explicitly for the later path-rank estimate. -/
theorem projected_safeLayer_bitsExpectation_randomMask_le
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h : ℕ) (budget Y : Finset α)
    (hBudget : budget.Nonempty) (hDY : D h ⊆ (budget : Set α))
    (hY : Y ⊆ budget) (I : Set α) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (κr ρ : ℝ) (hκr : 2 ≤ κr) (hqκ : (q : ℝ) ≤ (budget.card : ℝ) / κr)
    (maskRate : α → ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRate1 : ∀ e, maskRate e ≤ 1)
    (hRateρ : ∀ e, maskRate e ≤ ρ) :
    OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun A => (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ)) ≤
      (κ : ℝ) * (nominalRankStatistic M hE κ D C T h
        (budget : Set α) ∅ ε : ℝ) +
      OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) +
      (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  classical
  let F := projectedLabeledResidualFamilyQ M budget Y q
    (guardedPath M hE κ D C h) (activation h) ε
    (fun b => lowerCompetition M hE κ D C T b.val.val h)
  let fallback := (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0)
  have hpoint : ∀ A ⊆ budget,
      (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ) ≤
        (κ : ℝ) * (nominalRankStatistic M hE κ D C T h
          (budget : Set α) (A : Set α) ε : ℝ) +
          (capturedMax F A : ℝ) + fallback := by
    intro A hA
    have hdet := projected_safeLayer_le_capped_budget M hE κ hκ D C T h budget Y
      (A ∩ Y) hDY hY (A : Set α) I hI Finset.inter_subset_right (by
        intro e he
        exact Finset.mem_inter.mpr ⟨he.1, he.2⟩) hnonloop ε q
    have hcap := capturedMax_mono_subset F (Finset.inter_subset_left : A ∩ Y ⊆ A)
    have hcap' : (capturedMax F (A ∩ Y) : ℝ) ≤ (capturedMax F A : ℝ) := by
      exact_mod_cast hcap
    linarith
  have hbase := bitsExpectation_of_pointwise_two_random_charges maskRate budget
    hRate0 hRate1
    (fun _ => (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ))
    (fun A => (nominalRankStatistic M hE κ D C T h
      (budget : Set α) (A : Set α) ε : ℝ))
    (fun A => (capturedMax F A : ℝ)) (κ : ℝ) fallback hpoint
  have hRankExp : OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun A => (nominalRankStatistic M hE κ D C T h
        (budget : Set α) (A : Set α) ε : ℝ)) ≤
      (nominalRankStatistic M hE κ D C T h (budget : Set α) ∅ ε : ℝ) := by
    rw [← OAI.MatroidProphet.bitsExpectation_const maskRate budget
      (nominalRankStatistic M hE κ D C T h (budget : Set α) ∅ ε : ℝ)]
    apply OAI.MatroidProphet.bitsExpectation_mono maskRate hRate0 hRate1 budget
    intro A hA
    have hmono := nominalRankStatistic_antitone_mask M hE κ D C T h
      (budget : Set α) ε (O₁ := (∅ : Set α)) (O₂ := (A : Set α)) (by simp)
    exact_mod_cast hmono
  have htail := projectedLabeledResidualFamilyQ_expected_capturedMax M hE budget Y
    hBudget hY q κr hκr hqκ (guardedPath M hE κ D C h) (activation h) ε
    (fun b => lowerCompetition M hE κ D C T b.val.val h) maskRate ρ
    hρ0 hρ1 hRate0 hRateρ
  have htail' : OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun A => (capturedMax F A : ℝ)) ≤
      OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) := by
    simpa [F] using htail
  have hrank' := mul_le_mul_of_nonneg_left hRankExp
    (Nat.cast_nonneg κ : (0 : ℝ) ≤ (κ : ℝ))
  calc
    _ ≤ (κ : ℝ) * OAI.MatroidProphet.bitsExpectation maskRate budget
          (fun A => (nominalRankStatistic M hE κ D C T h
            (budget : Set α) (A : Set α) ε : ℝ)) +
        OAI.MatroidProphet.bitsExpectation maskRate budget
          (fun A => (capturedMax F A : ℝ)) + fallback := hbase
    _ ≤ (κ : ℝ) * (nominalRankStatistic M hE κ D C T h
          (budget : Set α) ∅ ε : ℝ) +
        OAI.MatroidProphet.bitsExpectation maskRate budget
          (fun A => (capturedMax F A : ℝ)) + fallback := by linarith
    _ ≤ (κ : ℝ) * (nominalRankStatistic M hE κ D C T h
          (budget : Set α) ∅ ε : ℝ) +
        (OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
          Real.log (1 / ρ) + 1 / (1 - ρ)) + fallback := by linarith
    _ = _ := by dsimp [fallback]; ring

/-- Compose expected projected safety, residual capture, and the checked actual path-cost
comparison. The surviving quantity is now a future guarded final-rank term plus explicit
path-cost and residual-cap errors. -/
theorem projected_safeLayer_bitsExpectation_finalPathCost_le
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C T : ℕ → Set α) (h later : ℕ) (budget Y : Finset α)
    (hBudget : budget.Nonempty) (hDY : D h ⊆ (budget : Set α))
    (hY : Y ⊆ budget) (I : Set α) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (κr ρ : ℝ) (hκr : 2 ≤ κr) (hqκ : (q : ℝ) ≤ (budget.card : ℝ) / κr)
    (maskRate : α → ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRate1 : ∀ e, maskRate e ≤ 1)
    (hRateρ : ∀ e, maskRate e ≤ ρ) :
    OAI.MatroidProphet.bitsExpectation maskRate budget
      (fun A => (safeLayerStatistic M hE κ D C T h (Y : Set α) I ε : ℝ)) ≤
      (κ : ℝ) * OAI.MatroidProphet.finalRankStatistic M hE κ D C T h
        (h + 1 + later) (budget : Set α) ∅ Set.univ ε +
      (κ * (C h).ncard : ℝ) +
      (∑ j ∈ Finset.range later,
        ((κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard : ℕ) : ℝ)) +
      OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) +
      (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  have hsafe := projected_safeLayer_bitsExpectation_randomMask_le M hE κ hκ D C T h
    budget Y hBudget hDY hY I hI hnonloop ε q κr ρ hκr hqκ maskRate
    hρ0 hρ1 hRate0 hRate1 hRateρ
  have hpath := nominalRankStatistic_le_final_path_cost M hE κ hκ D C T h later
    (budget : Set α) ε
  have hpath' : (κ : ℝ) *
      (OAI.MatroidProphet.nominalRankStatistic M hE κ D C T h
        (budget : Set α) ∅ ε : ℝ) ≤
      (κ : ℝ) *
        (OAI.MatroidProphet.finalRankStatistic M hE κ D C T h
          (h + 1 + later) (budget : Set α) ∅ Set.univ ε : ℝ) +
      (κ * (C h).ncard : ℝ) +
      (∑ j ∈ Finset.range later,
        (κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard) : ℝ) := by
    exact_mod_cast hpath
  push_cast at hpath'
  push_cast
  linarith

/-- Average the projected safety/path-cost estimate over an independent outer candidate
mask. This keeps the candidate-dependent layer sequence explicit and moves all deterministic
residual and path-cost errors outside the outer expectation. -/
theorem bitsExpectation_outer_projected_safeLayer_finalPathCost_le
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C : ℕ → Set α) (h later : ℕ) (budget Y : Finset α)
    (hBudget : budget.Nonempty) (hDY : D h ⊆ (budget : Set α))
    (hY : Y ⊆ budget) (I : Set α) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (κr ρ : ℝ) (hκr : 2 ≤ κr) (hqκ : (q : ℝ) ≤ (budget.card : ℝ) / κr)
    (maskRate outerRate : α → ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hRate0 : ∀ e, 0 ≤ maskRate e) (hRate1 : ∀ e, maskRate e ≤ 1)
    (hRateρ : ∀ e, maskRate e ≤ ρ)
    (hOuter0 : ∀ e, 0 ≤ outerRate e) (hOuter1 : ∀ e, outerRate e ≤ 1)
    (G : ℕ → Finset α) :
    OAI.MatroidProphet.bitsExpectation outerRate Finset.univ (fun X =>
      OAI.MatroidProphet.bitsExpectation maskRate budget (fun A =>
        (safeLayerStatistic M hE κ D C (fun j => (X : Set α) ∩ (G j : Set α)) h
          (Y : Set α) I ε : ℝ))) ≤
      (κ : ℝ) * OAI.MatroidProphet.bitsExpectation outerRate Finset.univ (fun X =>
        (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (budget : Set α) ∅ Set.univ ε : ℝ)) +
      (κ * (C h).ncard : ℝ) +
      (∑ j ∈ Finset.range later,
        ((κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard : ℕ) : ℝ)) +
      OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) +
      (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  classical
  have hpoint : ∀ X : Finset α, X ⊆ Finset.univ →
      OAI.MatroidProphet.bitsExpectation maskRate budget (fun A =>
        (safeLayerStatistic M hE κ D C (fun j => (X : Set α) ∩ (G j : Set α)) h
          (Y : Set α) I ε : ℝ)) ≤
      (κ : ℝ) * OAI.MatroidProphet.finalRankStatistic M hE κ D C
        (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
        (budget : Set α) ∅ Set.univ ε +
      (κ * (C h).ncard : ℝ) +
      (∑ j ∈ Finset.range later,
        ((κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard : ℕ) : ℝ)) +
      OAI.MatroidProphet.Pivots.residualExponent κr * budget.card /
        Real.log (1 / ρ) + 1 / (1 - ρ) +
      (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
    intro X hX
    exact projected_safeLayer_bitsExpectation_finalPathCost_le M hE κ hκ D C
      (fun j => (X : Set α) ∩ (G j : Set α)) h later budget Y hBudget hDY hY I hI
      hnonloop ε q κr ρ hκr hqκ maskRate hρ0 hρ1 hRate0 hRate1 hRateρ
  have houter := OAI.MatroidProphet.bitsExpectation_mono outerRate
    hOuter0 hOuter1 Finset.univ hpoint
  simp only [OAI.MatroidProphet.bitsExpectation_add,
    OAI.MatroidProphet.bitsExpectation_const] at houter
  have hscale : OAI.MatroidProphet.bitsExpectation outerRate Finset.univ
      (fun X => (κ : ℝ) *
        (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (budget : Set α) ∅ Set.univ ε : ℝ)) =
      (κ : ℝ) * OAI.MatroidProphet.bitsExpectation outerRate Finset.univ
        (fun X => (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (budget : Set α) ∅ Set.univ ε : ℝ)) := by
    simp only [OAI.MatroidProphet.bitsExpectation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X hX
    ring
  rw [hscale] at houter
  simpa only [OAI.MatroidProphet.bitsExpectation_const] using houter

/-- With a constant-rate thinning mask and disjoint groups, replace the untested final-rank
term in the outer safety estimate by the test-restricted final rank, paying the exact factor
`1/t` from the checked thinning inequality. -/
theorem bitsExpectation_outer_projected_safeLayer_testRank_le
    {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D C : ℕ → Set α) (h later : ℕ) (G : ℕ → Finset α)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
    (hBudget : (G h).Nonempty) (hDY : D h ⊆ (G h : Set α))
    (Y : Finset α) (hY : Y ⊆ G h) (I : Set α) (hI : I ⊆ D h)
    (hnonloop : ∀ e ∈ Y, e ∉ M.closure ∅) (ε : Fin 2) (q : ℕ)
    (κr ρ t : ℝ) (hκr : 2 ≤ κr) (hqκ : (q : ℝ) ≤ ((G h).card : ℝ) / κr)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (maskRate : α → ℝ) (hRate0 : ∀ e, 0 ≤ maskRate e)
    (hRate1 : ∀ e, maskRate e ≤ 1) (hRateρ : ∀ e, maskRate e ≤ ρ) :
    OAI.MatroidProphet.bitsExpectation (fun _ : α => t) Finset.univ (fun X =>
      OAI.MatroidProphet.bitsExpectation maskRate (G h) (fun A =>
        (safeLayerStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (Y : Set α) I ε : ℝ))) ≤
      ((κ : ℝ) / t) * OAI.MatroidProphet.bitsExpectation (fun _ : α => t) Finset.univ
        (fun X => (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (G h : Set α) ∅ (X : Set α) ε : ℝ)) +
      (κ * (C h).ncard : ℝ) +
      (∑ j ∈ Finset.range later,
        ((κ * (C (h + 1 + j)).ncard + (D (h + 1 + j)).ncard : ℕ) : ℝ)) +
      OAI.MatroidProphet.Pivots.residualExponent κr * (G h).card /
        Real.log (1 / ρ) + 1 / (1 - ρ) +
      (Y.card : ℝ) * (if q < (D h).ncard / κ then 1 else 0) := by
  classical
  have hbase := bitsExpectation_outer_projected_safeLayer_finalPathCost_le M hE κ hκ
    D C h later (G h) Y hBudget hDY hY I hI hnonloop ε q κr ρ hκr hqκ
    maskRate (fun _ => t) hρ0 hρ1 hRate0 hRate1 hRateρ
    (by intro; exact le_of_lt ht0) (by intro; exact ht1) G
  have hthin := OAI.MatroidProphet.thinning_finalRankStatistic M hE κ D C G hG
    h (h + 1 + later) ∅ ε t (le_of_lt ht0) ht1
  have hscaled : OAI.MatroidProphet.bitsExpectation (fun _ : α => t) Finset.univ
      (fun X => (OAI.MatroidProphet.finalRankStatistic M hE κ D C
        (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
        (G h : Set α) ∅ Set.univ ε : ℝ)) ≤
      OAI.MatroidProphet.bitsExpectation (fun _ : α => t) Finset.univ
        (fun X => (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (G h : Set α) ∅ (X : Set α) ε : ℝ)) / t := by
    exact (le_div_iff₀ ht0).2 (by simpa [mul_comm] using hthin)
  have hmul := mul_le_mul_of_nonneg_left hscaled
    (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)
  have hbase' := hbase
  have hconvert : (κ : ℝ) * OAI.MatroidProphet.bitsExpectation
      (fun _ : α => t) Finset.univ (fun X =>
        (OAI.MatroidProphet.finalRankStatistic M hE κ D C
          (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
          (G h : Set α) ∅ Set.univ ε : ℝ)) ≤
      ((κ : ℝ) / t) * OAI.MatroidProphet.bitsExpectation
        (fun _ : α => t) Finset.univ (fun X =>
          (OAI.MatroidProphet.finalRankStatistic M hE κ D C
            (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
            (G h : Set α) ∅ (X : Set α) ε : ℝ)) := by
    calc
      _ ≤ (κ : ℝ) *
          (OAI.MatroidProphet.bitsExpectation (fun _ : α => t) Finset.univ
            (fun X => (OAI.MatroidProphet.finalRankStatistic M hE κ D C
              (fun j => (X : Set α) ∩ (G j : Set α)) h (h + 1 + later)
              (G h : Set α) ∅ (X : Set α) ε : ℝ)) / t) := hmul
      _ = _ := by ring
  linarith

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

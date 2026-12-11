/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthSharpGeometry

namespace OAI.QuantitativeVanDerWaerden

open AnchoredPatterns Filter FiniteProbability
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The weights on a restricted position set are its literal label-fiber sizes. -/
def sharpPositionWeight {k : ℕ} (word : Fin k → L) (S : Finset (Fin k)) (b : L) : ℝ :=
  (S.filter fun j => word j = b).card

omit [Fintype L] in
theorem sharp_position_weight_mass {k : ℕ} (word : Fin k → L) (S : Finset (Fin k))
    (P : L → Prop) [DecidablePred P] :
    ∑ b ∈ (S.image word).filter P, sharpPositionWeight word S b =
      ((S.filter fun j => P (word j)).card : ℝ) := by
  unfold sharpPositionWeight
  rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
  apply congrArg (fun t : Finset (Fin k) => (t.card : ℝ))
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image.mpr ⟨j, h.1, rfl⟩, h.2⟩⟩

/-- Direct weighted concentration for the selected light positions avoids
having to choose a row partition of the subset of the progression. -/
theorem oneNinth_sharp_outside_tail {k M h : ℕ} (hk : 0 < k) (hM : 0 < M)
    (word : Fin k → L) (hS : (1 / 3355443200 : ℝ) * k ≤ (oneNinthSharpOutside M h word).card) :
    let S := oneNinthSharpOutside M h word
    prob (bernoulliWeight (1 / 2)) (weightedBad (S.image word) (sharpPositionWeight word S) (1 / 3355443200)) ≤
      2 * Real.exp (-(2 * ((M : ℝ) / 37778931862957161709568000000))) := by
  dsimp only
  let S := oneNinthSharpOutside M h word
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hmass : ∑ b ∈ S.image word, sharpPositionWeight word S b = (S.card : ℝ) := by
    simpa using sharp_position_weight_mass word S (fun _ => True)
  refine (weightedBad_tail (S.image word) (sharpPositionWeight word S) (1 / 3355443200)
    ((k : ℝ) / M) (by norm_num) (div_pos hkR hMR) ?_).trans ?_
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hj' := Finset.mem_sdiff.mp hj
    have hl : ¬ oneNinthSharpHeavy M word j := (Finset.mem_filter.mp hj'.1).2
    unfold oneNinthSharpHeavy at hl
    have hcard : (S.filter fun z => word z = word j).card ≤
        (Finset.univ.filter fun z => word z = word j).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hmul := (Nat.mul_le_mul_left M hcard).trans (Nat.le_of_not_gt hl)
    refine ⟨Nat.cast_nonneg _, (le_div_iff₀ hMR).2 ?_⟩
    unfold sharpPositionWeight
    rw [mul_comm]
    exact_mod_cast hmul
  · rw [hmass]
    gcongr 1
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, le_div_iff₀ (div_pos hkR hMR)]
    have heq : 2 * ((M : ℝ) / 37778931862957161709568000000) * ((k : ℝ) / M) = 2 * (1 / 3355443200 : ℝ)^2 * (k / 3355443200) := by
      field_simp
      ring
    rw [heq]
    gcongr
    simpa [div_eq_mul_inv, mul_comm] using hS

/-- A weighted test also gives the exact both-bit conclusion on literal
positions, without any requirement of distinct labels in the subset. -/
theorem sharp_position_balance_of_avoid {k : ℕ} (word : Fin k → L) (S : Finset (Fin k))
    (color : L → Bool)
    (h : color ∉ weightedBad (S.image word) (sharpPositionWeight word S) (1 / 3355443200)) (c : Bool) :
    (1677721599/3355443200 : ℝ) * S.card ≤ ((S.filter fun j => color (word j) = c).card : ℝ) := by
  have hh := light_weight_color_gt _ _ _ _ h c
  rw [show (∑ b ∈ S.image word, sharpPositionWeight word S b) = (S.card : ℝ) by
    simpa using sharp_position_weight_mass word S (fun _ => True)] at hh
  rw [sharp_position_weight_mass] at hh
  linarith

omit [Fintype L] in
/-- The covered blocks and the tested exterior are disjoint, and only the
short final remainder can contain uncovered heavy positions. -/
theorem oneNinth_sharp_cover_balance {k M h : ℕ} (word : Fin k → L) (color : L → Bool)
    (hh : 0 < h) (hsize : 26843545600 * h ≤ k)
    (hblock : ∀ b ∈ BlockCoverage.usedBlocks k h (oneNinthSharpHeavy M word), ∀ c : Bool,
      (335544318122278401/671088640000000000 : ℝ) * h ≤
        (BlockCoverage.blockColorCount k h (fun z => color (word z)) c b : ℝ))
    (hout : (1 / 3355443200 : ℝ) * k ≤ (oneNinthSharpOutside M h word).card → ∀ c : Bool,
      (1677721599/3355443200 : ℝ) * (oneNinthSharpOutside M h word).card ≤
        (((oneNinthSharpOutside M h word).filter fun j => color (word j) = c).card : ℝ))
    (c : Bool) : (2047999987 / 4096000000 : ℝ) * k ≤ (BlockCoverage.colorCount (fun z => color (word z)) c : ℝ) := by
  let used := BlockCoverage.usedBlocks k h (oneNinthSharpHeavy M word)
  let E := BlockCoverage.blockUnion k h used
  let F := BlockCoverage.blockUnion k h Finset.univ
  let S := oneNinthSharpOutside M h word
  let good := fun j => color (word j) = c
  have hEF : E ⊆ F := BlockCoverage.blockUnion_mono _ _ (Finset.subset_univ _)
  have hS : F \ E ⊆ S := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨BlockCoverage.unused_full_positions_light _ _ _ hj,
      (Finset.mem_sdiff.mp hj).2⟩
  have hcardE := BlockCoverage.card_blockUnion k h hh used
  have hcardF : F.card = k / h * h := by simp [F, BlockCoverage.card_blockUnion k h hh]
  have hcov : (k : ℝ) - h ≤ (E.card : ℝ) + S.card := by
    have hpartition := Finset.card_sdiff_add_card_eq_card hEF
    have hsub := Finset.card_le_card hS
    have hrem := Nat.mod_lt k hh
    have hdecomp := Nat.div_add_mod' k h
    have hn : k ≤ h + E.card + S.card := by omega
    have hr : (k : ℝ) ≤ (h : ℝ) + E.card + S.card := by exact_mod_cast hn
    linarith
  have hsum : (335544318122278401/671088640000000000 : ℝ) * E.card ≤ ((E.filter good).card : ℝ) := by
    have heq : (E.filter good).card = ∑ b ∈ used,
        BlockCoverage.blockColorCount k h (fun z => color (word z)) c b := by
      change ((used.biUnion (BlockCoverage.blockPositions k h)).filter good).card = _
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      · rfl
      · intro b _ b' _ hbb'
        exact (BlockCoverage.blockPositions_disjoint k h hh hbb').mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [heq, Nat.cast_sum, hcardE, Nat.cast_mul]
    calc
      _ = ∑ _b ∈ used, (335544318122278401/671088640000000000 : ℝ) * h := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun b hb => hblock b hb c)
  have hdisj : Disjoint (E.filter good) (S.filter good) := by
    apply Finset.disjoint_left.mpr
    intro j hj hjs
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hjs).1).2 (Finset.mem_filter.mp hj).1
  have htotal := Finset.card_le_card (show E.filter good ∪ S.filter good ⊆
      Finset.univ.filter good from Finset.union_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
      (Finset.filter_subset_filter _ (Finset.subset_univ _)))
  rw [Finset.card_union_of_disjoint hdisj] at htotal
  have ht : ((E.filter good).card : ℝ) + ((S.filter good).card : ℝ) ≤
      (BlockCoverage.colorCount (fun z => color (word z)) c : ℝ) := by
    exact_mod_cast htotal
  have hsizeR : (26843545600 : ℝ) * h ≤ k := by exact_mod_cast hsize
  by_cases hTest : (1 / 3355443200 : ℝ) * k ≤ S.card
  · have hC := hout hTest c
    have hs : (0 : ℝ) ≤ S.card := by positivity
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith
  · have hcS : (0 : ℝ) ≤ (S.filter good).card := by positivity
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith

/-- Sharp both-bit test on all eligible long recorded patterns. -/
def OneNinthSharpPatterns {k : ℕ} (s : OneNinthPrimeScale k) (color : OneNinthSharpLabel s → Bool) : Prop :=
  ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k), ∀ (t : Fin s.D → Fin h) (R : Realization s.D),
    EligibleRealization (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) s.mesh
      (1 / (1000000000 * (s.D : ℝ))) (oneNinthSourceDilation k) t R → ∀ c : Bool,
    (1677721599/3355443200 : ℝ) * (regularPositions (1 / (1000000000 * (s.D : ℝ))) R
      (oneNinthSourceDilation k) t).card ≤
      (((regularPositions (1 / (1000000000 * (s.D : ℝ))) R (oneNinthSourceDilation k) t).filter
        fun z => color (fullLabel (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s)
          s.mesh R (oneNinthSourceDilation k) t z) = c).card : ℝ)

/-- The global sharp tests are indexed by a word and a proposed block length,
including zero as the test with no blocks. This avoids selecting a canonical
heavy label while costing only a factor `2*k+1` in the global incidence. -/
def OneNinthSharpOutsideAvoids {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) : Prop :=
  ∀ word ∈ o.words, ∀ h ≤ 2 * k,
    let S := oneNinthSharpOutside (oneNinthSharpThreshold k) h word
    (1 / 3355443200 : ℝ) * k ≤ S.card →
      o.color ∉ weightedBad (S.image word) (sharpPositionWeight word S) (1 / 3355443200)

/-- The archived modified outer tests imply the exact sharp premise at each
scale. The heavy threshold, short run-code threshold and final remainder are
kept separate. -/
theorem oneNinth_sharp_outer_of_tests {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hk : 1000000001 ≤ k) (hDk : s.D ≤ k) (hcut : 1000000000 * s.D ≤ shortRunCodeScale k)
    (hMk : 53687091200 * oneNinthSharpThreshold k ≤ k)
    (hpattern : OneNinthSharpPatterns s o.color) (houtside : OneNinthSharpOutsideAvoids s o) :
    ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
      (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
      ∀ b : Bool, OneNinthTargetRich s o a d b := by
  intro a d hd haff b
  let M := oneNinthSharpThreshold k
  let word := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) a d
  have hM : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hWM : word ∈ o.words := o.word_mem a d
  have heq (h : ℕ) (hh : h ≤ 2 * k) :
      (1 / 3355443200 : ℝ) * k ≤ (oneNinthSharpOutside M h word).card → ∀ c : Bool,
      (1677721599/3355443200 : ℝ) * (oneNinthSharpOutside M h word).card ≤
        (((oneNinthSharpOutside M h word).filter fun j => o.color (word j) = c).card : ℝ) :=
    fun hS c => sharp_position_balance_of_avoid _ _ _ (houtside word hWM h hh hS) c
  have hgoal : (2047999987 / 4096000000 : ℝ) * k ≤ (BlockCoverage.colorCount (fun z => o.color (word z)) (!b) : ℝ) := by
    by_cases hExists : ∃ i : Fin k, oneNinthSharpHeavy M word i
    · obtain ⟨i, hi⟩ := hExists
      have hBeta : k < M * (oneNinthLabelFiber s a d (word i)).card := by
        rw [card_oneNinthLabelFiber]
        exact hi
      obtain ⟨j, h, R⟩ := oneNinth_heavy_label_has_return_at_scale s a d (word i) M hM
        (by dsimp [M] at *; omega) hBeta
      have hn : ¬ h ∣ oneNinthSourceDilation k := fun hdiv => haff
        ((CyclicColoring.mem_affineProgressions (a, d)).mpr ⟨hd,
          OneNinthOuterChoice.heavyReturn_affine s R (by dsimp [M] at *; omega) (by omega) hdiv⟩)
      have hgap := R.gap_le
      have hMk' : 53687091200 * M ≤ k := hMk
      exact oneNinth_sharp_cover_balance word o.color R.gap_pos (by omega)
        (oneNinth_sharp_return_blocks s o.color R hM (by omega) hk hDk hcut hn hpattern)
        (heq h (by omega)) (!b)
    · have hS : oneNinthSharpOutside M 0 word = Finset.univ := by
        have hn (j : Fin k) : ¬ oneNinthSharpHeavy M word j := fun hj => hExists ⟨j, hj⟩
        simp [oneNinthSharpOutside, BlockCoverage.lightPositions, BlockCoverage.blockUnion,
          BlockCoverage.usedBlocks, hn]
      have h := heq 0 (by omega) (by rw [hS]; simp only [Finset.card_univ, Fintype.card_fin]; linarith [Nat.cast_nonneg (α := ℝ) k]) (!b)
      rw [hS] at h
      simp only [Finset.card_univ, Fintype.card_fin] at h
      change _ ≤ ((_ : ℕ) : ℝ)
      have hkR : (0 : ℝ) ≤ k := by positivity
      exact (show (2047999987 / 4096000000 : ℝ) * k ≤ (1677721599/3355443200 : ℝ) * k by linarith).trans h
  unfold OneNinthTargetRich
  have hpos : SparsePerturbation.oppositePositions
      (oneNinthProgressionSignature s o (oneNinthSourceUniformCount_pos s) a d) b =
      Finset.univ.filter (fun z => o.color (word z) = !b) := by
    ext z
    simp only [SparsePerturbation.oppositePositions, Finset.mem_filter, Finset.mem_univ, true_and]
    change o.color (word z) ≠ b ↔ o.color (word z) = !b
    cases b <;> cases o.color (word z) <;> decide
  rw [hpos]
  exact hgoal

end

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

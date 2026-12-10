/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SharpSeed
import Submission.OAI.Combinatorics.Sensitivity.Recursive
import Submission.OAI.Combinatorics.Sensitivity.TowerProfiles

namespace OAI.Paper320.SharpSeed2

/-!
# Sharp seed with `tc = 15` and small label count `r = 79`

Generalisation of `SharpSeed` with two improvements, both justified
upstream:

1. **`tc = 15` for free.**  Upstream `targetCandidates_card` proves
   `(targetCandidates T A.label F q x).card < 16` (strict), because
   `GoodLabeling.good_implies_card_lt_sixteen` rules out a set of
   `card ≥ 16` satisfying the constant-label condition on a 16-subset.
   Hence `card ≤ 15` by `Nat.le_of_lt_succ`.  The two zero-side
   recurrences are copied below from `RecursiveZero`/`RecursiveJointZero`
   with `16` replaced by `15` in exactly the two places where
   `Nat.le_of_lt (targetCandidates_card ...)` was used to bound `U.card`,
   plus the statements.  Everything else in the proofs is verbatim.
2. **Small `r`.**  Upstream `goodLabeling_exists` requires `M ≤ r^2`, but
   the underlying `Tournament.goodLabeling_exists_of_power_bound` only
   needs `0 < r`, `120 ≤ k*k` and `k^16 < r^104` for `k = 2*M^2+1`.
   For `M = 10^6` the least such `r` is `79` (`(2*10^12+1)^16 < 79^104`
   by kernel `decide`), far below `Nat.ceil (sqrt M) = 1000`.  A smaller
   `r` shrinks the `r * S1` terms in the one-side recurrences.

With `(M, r, d) = (10^6, 79, 15)`, `L = d+2 = 17`, the exact iterated
profile (tc=15) gives `A = max (M*S0) S1` (98 digits) and
`B = M^2*(2*M^2+1)^15` (197 digits) with `log B / log A ≈ 2.01771`,
certified as `A^228 < B^113` (228/113 ≈ 2.017699), improving on
`SharpSeed`'s certified 501/250 = 2.004 (actual ≈ 2.00956).
-/

noncomputable section
open scoped Classical

/-! ## Zero-side recurrences with `tc = 15` (copied proofs, `16 → 15`) -/
theorem recursive_sensitivity_zero_at15 {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool)
    (hx : recursiveFamily T A.label F q x = false) :
    sensitivityAt (recursiveFamily T A.label F q) x ≤
      15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true := by
  let TC := targetCandidates T A.label F q x
  let GC := gateCandidates T A.label F q x
  let SC := gateSinks T A.label F q x
  let NC := GC \ SC
  let w := gateWitness T A.label F q x
  let U := TC.biUnion fun i => childChanges F (Fin.last h) x i (targetWitness F x hr i)
  let V := NC.biUnion fun i => childJointChanges F (gateIndex q) (Fin.last h) x (w i) (A.label i (w i))
  let W := SC.biUnion fun i => childChanges F (gateIndex q) x (w i) (A.label i (w i))
  have hsub : (Finset.univ.filter fun p =>
      recursiveFamily T A.label F q (flip x {p}) ≠ recursiveFamily T A.label F q x) ⊆ U ∪ (V ∪ W) := by
    rintro ⟨⟨j, c⟩, a⟩ hp
    have hchange := (Finset.mem_filter.mp hp).2
    have hon : recursiveFamily T A.label F q (flip x {((j, c), a)}) = true := by
      cases hy : recursiveFamily T A.label F q (flip x {((j, c), a)})
      · exact False.elim (hchange (hy.trans hx.symm))
      · rfl
    obtain ⟨i, hi⟩ := (recursiveFamily_eq_true_iff T A.label F q _).mp hon
    have hioff := (recursiveFamily_eq_false_iff T A.label F q x).mp hx i
    rcases rowClause_repair_cases T A.label F q x i j c a hioff hi with
      ⟨hit, hji, htoff, hton⟩ | ⟨hig, hij, rfl, hgon, hgoff⟩
    · subst j
      have hc := targetWitness_unique T A.label F q x hr i hit c htoff
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hit, ?_⟩
      have hn : F (Fin.last h) (flip (recursiveChild x i c) {a}) ≠
          F (Fin.last h) (recursiveChild x i c) := by simp [hton, htoff]
      simpa [childChanges, hc] using hn
    · have hj := gateWitness_unique T A.label F q x i hig j hij hgon
      apply Finset.mem_union_right
      by_cases hs : i ∈ SC
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨i, hs, ?_⟩
        have hn : F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
            F (gateIndex q) (recursiveChild x j (A.label i j)) := by simp [hgon, hgoff]
        simpa [childChanges, w, hj] using hn
      · have hwg := nonsink_gateWitness_mem T A.label F hF q x i hig hs
        have hjg : j ∈ gateCandidates T A.label F q x := by simpa [hj] using hwg
        have hton := (targetFailures_empty_iff F x j).mp (Finset.mem_filter.mp hjg).2.1 (A.label i j)
        have htoff := hF.rejects_of_le (gateIndex_lt_last q).le hgoff
        apply Finset.mem_union_left
        apply Finset.mem_biUnion.mpr
        refine ⟨i, Finset.mem_sdiff.mpr ⟨hig, hs⟩, ?_⟩
        have hn :
            F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
              F (gateIndex q) (recursiveChild x j (A.label i j)) ∧
            F (Fin.last h) (flip (recursiveChild x j (A.label i j)) {a}) ≠
              F (Fin.last h) (recursiveChild x j (A.label i j)) := by
          simp [hgon, hgoff, hton, htoff]
        simpa [childJointChanges, w, hj] using hn
  have hU : U.card ≤ 15 * sideSensitivity F false := by
    calc
      U.card ≤ TC.card * sideSensitivity F false :=
        card_biUnion_le_mul TC _ _ (fun i hi => by
          rw [childChanges_card]
          exact sensitivityAt_le_sideSensitivity F false _ _
            (targetWitness_false T A.label F q x hr i hi))
      _ ≤ 15 * sideSensitivity F false := Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (targetCandidates_card T A F hF q x hr))
  have hV : V.card ≤ 3 * jointSensitivity F true := by
    calc
      V.card ≤ NC.card * jointSensitivity F true :=
        card_biUnion_le_mul NC _ _ (fun i hi => by
          have hg := Finset.mem_sdiff.mp hi
          have hw := nonsink_gateWitness_mem T A.label F hF q x i hg.1 hg.2
          have hgate := (gateWitness_spec T A.label F q x i hg.1).2
          have htarget := (targetFailures_empty_iff F x _).mp (Finset.mem_filter.mp hw).2.1
            (A.label i (w i))
          rw [childJointChanges_card]
          exact jointSensitivityAt_le_jointSensitivity F true _ _ _ (gateIndex_lt_last q) hgate htarget)
      _ ≤ GC.card * jointSensitivity F true := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      _ ≤ 3 * jointSensitivity F true := Nat.mul_le_mul_right _ (gateCandidates_card T A.label F hF q x)
  have hW : W.card ≤ sideSensitivity F true := by
    calc
      W.card ≤ SC.card * sideSensitivity F true :=
        card_biUnion_le_mul SC _ _ (fun i hi => by
          rw [childChanges_card]
          exact sensitivityAt_le_sideSensitivity F true _ _
            (gateWitness_spec T A.label F q x i (Finset.mem_filter.mp hi).1).2)
      _ ≤ 1 * sideSensitivity F true := Nat.mul_le_mul_right _ (gateSinks_card T A.label F q x)
      _ = _ := Nat.one_mul _
  calc
    sensitivityAt (recursiveFamily T A.label F q) x ≤ (U ∪ (V ∪ W)).card := Finset.card_le_card hsub
    _ ≤ U.card + (V ∪ W).card := Finset.card_union_le _ _
    _ ≤ U.card + (V.card + W.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 15 * sideSensitivity F false + (3 * jointSensitivity F true + sideSensitivity F true) :=
      Nat.add_le_add hU (Nat.add_le_add hV hW)
    _ = _ := by omega



theorem recursive_joint_zero_at15 {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r)
    (q q' : Fin h) (hqq : q < q') (x : ((Fin k × Fin r) × I) → Bool)
    (hx : recursiveFamily T A.label F q x = false)
    (hx' : recursiveFamily T A.label F q' x = false) :
    jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F q') x ≤
      15 * sideSensitivity F false + 3 * jointSensitivity F true := by
  let TC := targetCandidates T A.label F q x
  let GC := gateCandidates T A.label F q x
  let w := gateWitness T A.label F q x
  let U := TC.biUnion fun i => childChanges F (Fin.last h) x i (targetWitness F x hr i)
  let V := GC.biUnion fun i => childJointChanges F (gateIndex q') (gateIndex q) x (w i) (A.label i (w i))
  have hsub : (Finset.univ.filter fun p =>
      recursiveFamily T A.label F q (flip x {p}) ≠ recursiveFamily T A.label F q x ∧
      recursiveFamily T A.label F q' (flip x {p}) ≠ recursiveFamily T A.label F q' x) ⊆ U ∪ V := by
    rintro ⟨⟨j, c⟩, a⟩ hp
    have hchange := (Finset.mem_filter.mp hp).2
    have hon' : recursiveFamily T A.label F q' (flip x {((j, c), a)}) = true := by
      cases hy : recursiveFamily T A.label F q' (flip x {((j, c), a)})
      · exact False.elim (hchange.2 (hy.trans hx'.symm))
      · rfl
    obtain ⟨i, hi'⟩ := (recursiveFamily_eq_true_iff T A.label F q' _).mp hon'
    have hi := rowClause_nested T A.label F hF hqq.le _ i hi'
    have hioff := (recursiveFamily_eq_false_iff T A.label F q x).mp hx i
    rcases rowClause_repair_cases T A.label F q x i j c a hioff hi with
      ⟨hit, hji, htoff, hton⟩ | ⟨hig, hij, rfl, hgon, hgoff⟩
    · subst j
      have hc := targetWitness_unique T A.label F q x hr i hit c htoff
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hit, ?_⟩
      have hn : F (Fin.last h) (flip (recursiveChild x i c) {a}) ≠
          F (Fin.last h) (recursiveChild x i c) := by simp [hton, htoff]
      simpa [childChanges, hc] using hn
    · have hj := gateWitness_unique T A.label F q x i hig j hij hgon
      have hgon' := hF.accepts_of_le (gateIndex_strictAnti hqq).le hgon
      have hgoff' := ((rowClause_eq_true_iff T A.label F q' _ i).mp hi').2 j hij
      rw [recursiveChild_flip_same] at hgoff'
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hig, ?_⟩
      have hn :
          F (gateIndex q') (flip (recursiveChild x j (A.label i j)) {a}) ≠
            F (gateIndex q') (recursiveChild x j (A.label i j)) ∧
          F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
            F (gateIndex q) (recursiveChild x j (A.label i j)) := by
        simp [hgon, hgoff, hgon', hgoff']
      simpa [childJointChanges, w, hj] using hn
  have hU : U.card ≤ 15 * sideSensitivity F false := by
    calc
      U.card ≤ TC.card * sideSensitivity F false :=
        card_biUnion_le_mul TC _ _ (fun i hi => by
          rw [childChanges_card]
          exact sensitivityAt_le_sideSensitivity F false _ _
            (targetWitness_false T A.label F q x hr i hi))
      _ ≤ 15 * sideSensitivity F false := Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (targetCandidates_card T A F hF q x hr))
  have hV : V.card ≤ 3 * jointSensitivity F true := by
    calc
      V.card ≤ GC.card * jointSensitivity F true :=
        card_biUnion_le_mul GC _ _ (fun i hi => by
          rw [childJointChanges_card]
          have hg := (gateWitness_spec T A.label F q x i hi).2
          exact jointSensitivityAt_le_jointSensitivity F true _ _ _
            (gateIndex_strictAnti hqq) (hF.accepts_of_le (gateIndex_strictAnti hqq).le hg) hg)
      _ ≤ 3 * jointSensitivity F true := Nat.mul_le_mul_right _ (gateCandidates_card T A.label F hF q x)
  calc
    jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F q') x ≤
        (U ∪ V).card := Finset.card_le_card hsub
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hU hV

theorem recursive_side_zero15 {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    sideSensitivity (recursiveFamily T A.label F) false ≤
      15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true := by
  apply sideSensitivity_le
  exact fun q x hx => recursive_sensitivity_zero_at15 T A F hF hr q x hx

theorem recursive_joint_zero15 {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    jointSensitivity (recursiveFamily T A.label F) false ≤
      15 * sideSensitivity F false + 3 * jointSensitivity F true := by
  apply jointSensitivity_le
  exact fun q q' x hqq hx hx' => recursive_joint_zero_at15 T A F hF hr q q' hqq x hx hx'

/-- Four recurrences with `tc = 15` (cf. `recursive_four_recurrences`). -/
theorem recursive_four_recurrences15 {M r h : ℕ} {I : Type} [Fintype I]
    (T : RegularTournament M) (A : GoodLabeling T.toTournament r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    let P := recursiveFamily T.toTournament A.label F
    (sideSensitivity P true ≤ M ^ 2 * sideSensitivity F false + r * sideSensitivity F true) ∧
    (jointSensitivity P true ≤ M ^ 2 * jointSensitivity F false + r * sideSensitivity F true) ∧
    (sideSensitivity P false ≤ 15 * sideSensitivity F false + sideSensitivity F true +
      3 * jointSensitivity F true) ∧
    (jointSensitivity P false ≤ 15 * sideSensitivity F false + 3 * jointSensitivity F true) := by
  exact ⟨recursive_side_one T.toTournament A.label F (M ^ 2) T.outdegree,
    recursive_joint_one T.toTournament A.label F hF (M ^ 2) T.outdegree,
    recursive_side_zero15 T.toTournament A F hF hr,
    recursive_joint_zero15 T.toTournament A F hF hr⟩

/-- Tower four recurrences with `tc = 15` (cf. `tower_four_recurrences`;
proof verbatim with `recursive_four_recurrences15`). -/
theorem tower_four_recurrences15 {M r : ℕ} {I : Type} [Fintype I]
    (T : RegularTournament M) (A : GoodLabeling T.toTournament r)
    (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (hn : n < D) (hr : 0 < r) (hbase : NestedFamily (base D)) :
    (towerSide T.toTournament A.label base D (n + 1) true ≤
      M ^ 2 * towerSide T.toTournament A.label base D n false +
      r * towerSide T.toTournament A.label base D n true) ∧
    (towerJoint T.toTournament A.label base D (n + 1) true ≤
      M ^ 2 * towerJoint T.toTournament A.label base D n false +
      r * towerSide T.toTournament A.label base D n true) ∧
    (towerSide T.toTournament A.label base D (n + 1) false ≤
      15 * towerSide T.toTournament A.label base D n false +
      towerSide T.toTournament A.label base D n true +
      3 * towerJoint T.toTournament A.label base D n true) ∧
    (towerJoint T.toTournament A.label base D (n + 1) false ≤
      15 * towerSide T.toTournament A.label base D n false +
      3 * towerJoint T.toTournament A.label base D n true) := by
  have he : (D - (n + 1) + 1) + n = D := by omega
  have hf : NestedFamily (towerFamily T.toTournament A.label base n (D - (n + 1) + 1)) := by
    apply towerFamily_nested
    rwa [he]
  have H := recursive_four_recurrences15 T A
    (towerFamily T.toTournament A.label base n (D - (n + 1) + 1)) hf hr
  dsimp only at H
  change (sideSensitivity (towerFamily T.toTournament A.label base (n + 1) (D - (n + 1))) true ≤ _) ∧
    (jointSensitivity (towerFamily T.toTournament A.label base (n + 1) (D - (n + 1))) true ≤ _) ∧
    (sideSensitivity (towerFamily T.toTournament A.label base (n + 1) (D - (n + 1))) false ≤ _) ∧
    (jointSensitivity (towerFamily T.toTournament A.label base (n + 1) (D - (n + 1))) false ≤ _) at H
  have hcount : D - (n + 1) + 1 = D - n := by omega
  rw [hcount] at H
  exact H

/-! ## Sharp profile bounds with `tc = 15` -/

theorem sharp_profile_bounds15 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    ∀ n ≤ d,
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).1 ∧
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.2.2 := by
  have hstep (n : ℕ) (hn : n < d) := tower_four_recurrences15 T A (constructionBase d M)
    (d + 1) n (by omega) hr (construction_base_nested d M)
  apply SharpSeed.profile_le_iterate
    (S := towerSide T.toTournament A.label (constructionBase d M) (d + 1))
    (J := towerJoint T.toTournament A.label (constructionBase d M) (d + 1))
    (p₀ := (d + 2, (d + 2) * M, 0, 0))
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_zero d M
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_one d M
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M false).le
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M true).le
  · intro n hn; simpa using (hstep n hn).2.2.1
  · intro n hn; exact (hstep n hn).1
  · intro n hn; exact (hstep n hn).2.2.2
  · intro n hn; exact (hstep n hn).2.1

theorem sharp_terminalPredicate_sensitivityAt15 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    (∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).1) ∧
    (∀ x, terminalPredicate d T A x = true →
      sensitivityAt (terminalPredicate d T A) x ≤
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).2.1) := by
  have hs := sharp_profile_bounds15 d T A hr d (le_refl d)
  have he : d + 1 - d = 1 := by omega
  simp only [towerSide] at hs
  rw [he] at hs
  exact ⟨fun x hx => (sensitivityAt_le_sideSensitivity _ false 0 x hx).trans hs.1,
    fun x hx => (sensitivityAt_le_sideSensitivity _ true 0 x hx).trans hs.2.1⟩

theorem sharp_finalBoolean_sensitivity15 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    sensitivity (finalBoolean d T A) ≤
      max (M * (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).1)
        (SharpSeed.iterateProfile (M ^ 2) r 15 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).2.1 := by
  obtain ⟨h₀, h₁⟩ := sharp_terminalPredicate_sensitivityAt15 d T A hr
  have h := sensitivity_orCopies_le (K := Fin M) (terminalPredicate d T A) _ _ h₀ h₁
  simpa only [finalBoolean, Fintype.card_fin] using h

/-! ## Concrete seed: `M = 10^6`, `r = 79`, depth `d = 15`, `L = 17`, `tc = 15` -/
namespace Concrete
/-- Exact profile after stage 0. -/
def q0 : ℕ × ℕ × ℕ × ℕ := (17, 17000000, 0, 0)

/-- Exact profile after stage 1. -/
def q1 : ℕ × ℕ × ℕ × ℕ := (17000255, 17001343000000, 255, 1343000000)

/-- Exact profile after stage 2. -/
def q2 : ℕ × ℕ × ℕ × ℕ := (17005627003825, 17001598106097000000, 4284003825, 1598106097000000)

/-- Exact profile after stage 3. -/
def q3 : ℕ × ℕ × ℕ × ℕ := (17006647508793057375, 17006970130075381663000000, 5049402696057375, 5627130075381663000000)

/-- Exact profile after stage 4. -/
def q4 : ℕ × ℕ × ℕ × ℕ := (17024106620014158547860625, 17007991059433333330151377000000, 17136489938776884860625, 6392953336333330151377000000)

/-- Exact profile after stage 5. -/
def q5 : ℕ × ℕ × ℕ × ℕ := (17027425281041633532983725909375, 17025450251307853781193706958783000000, 19434221608300202832348909375, 18480121232472118193706958783000000)

/-- Exact profile after stage 6. -/
def q6 : ℕ × ℕ × ℕ × ℕ := (17081146026384485760277822591020640625, 17028770291611486853432440212224743857000000, 55695775076631979084115632237640625, 20779232178153523281063212224743857000000)

/-- Exact profile after stage 7. -/
def q7 : ℕ × ℕ × ℕ × ℕ := (17091364205336343190562034016237840737609375, 17082491299237523067739243753797406379764703000000, 62593913724856337129593804013096880609375, 57041047929669286545536795014406379764703000000)

/-- Exact profile after stage 8. -/
def q8 : ℕ × ℕ × ℕ × ℕ := (17253870813489610972523712569350869086669876140625, 17092713722148982954884385416494390732713376411537000000, 171379514252087904784468815553462706905173140625, 63943430537496101451945204269646875713376411537000000)

/-- Exact profile after stage 9. -/
def q9 : ℕ × ℕ × ℕ × ℕ := (17284802821823673603404808884991871622889805694290109375, 17255221137873660742177148435798772143537760497361511423000000, 192089099674690648520423468497480890176429282753109375, 172729838636137674437904682001365763773057497361511423000000)

/-- Exact profile after stage 10. -/
def q10 : ℕ × ℕ × ℕ × ℕ := (17773669925824401120594913553936144312931276336531460043640625, 17286165984293565622603440879718299725889145177369400934402417000000, 518448787950740378417765118137372169393515839169948620640625, 193452262144582667719055463223908993175768765832400934402417000000)

/-- Exact profile after stage 11. -/
def q11 : ℕ × ℕ × ℕ × ℕ := (17866789375776200991777416193093335747581145444011651709510322609375, 17775035532937160312279099225765642058609621579000472226314442790943000000, 580623391482635369173975313375036021692000266642250775107905609375, 519814395063499570101950789966869915071861081638960803314442790943000000)

/-- Exact profile after stage 12. -/
def q12 : ℕ × ℕ × ℕ × ℕ := (19334746719968295665599828256909148203861418541099014811033413818611140625, 17868193603583303027442086241932171233303775604116392746816201450355484497000000, 1559711187031135353320729031143506145251796962098542584718971027668140625, 582027619289737404838645362213871507414630426746991812413784450355484497000000)

/-- Exact profile after stage 13. -/
def q13 : ℕ × ℕ × ℕ × ℕ := (19614566482653314766393006325997639392770724805635484669279720302629217155109375, 19336158307262978746538996181722260845388849539371740006060412298525718708275263000000, 1746372879070011738950920084065468159466949201519091922463518852273732658109375, 1561122774325818434259896955956618786779227960371267779745969507582718708275263000000)

/-- Exact profile after stage 14. -/
def q14 : ℕ × ℕ × ℕ × ℕ := (24019820848737673849040182944687007170317424981357627877568360017078414271358378640625, 19616094039159588541713982906695995451377510524749095036740199075200800686887328745777000000, 4683662541474695102501186762964746324928575441985887871507947718552695563083115640625, 1747900435576285514271896664763824218073734920632702289923997624845316189887328745777000000)

/-- Exact profile after stage 15. -/
def q15 : ℕ × ℕ × ℕ × ℕ := (24860155643201176149637408503731638410706270048021922270930355475137005432763385358787609375, 24021370520166767456534978349336636153958083804689083056076262492805355134612642739595916383000000, 5244061604041587607923425597035642959328759523272827234190156399936204745876056613010609375, 4685212212903788709995982167614375308569234265317343050015850194279636426337379739595916383000000)

/-- `A = max (M * S0) S1` at stage 15 (the `M * S0` branch). -/
def A : ℕ := 24860155643201176149637408503731638410706270048021922270930355475137005432763385358787609375000000

/-- `B = M^2 * (2*M^2+1)^15`. -/
def B : ℕ := 32768000000245760000000860160000001863680000002795520000003075072000002562560000001647360000000823680000000320320000000096096000000021840000000003640000000000420000000000030000000000001000000000000

theorem step_q0 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q0 = q1 := by decide
theorem step_q1 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q1 = q2 := by decide
theorem step_q2 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q2 = q3 := by decide
theorem step_q3 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q3 = q4 := by decide
theorem step_q4 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q4 = q5 := by decide
theorem step_q5 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q5 = q6 := by decide
theorem step_q6 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q6 = q7 := by decide
theorem step_q7 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q7 = q8 := by decide
theorem step_q8 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q8 = q9 := by decide
theorem step_q9 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q9 = q10 := by decide
theorem step_q10 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q10 = q11 := by decide
theorem step_q11 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q11 = q12 := by decide
theorem step_q12 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q12 = q13 := by decide
theorem step_q13 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q13 = q14 := by decide
theorem step_q14 : SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1 q14 = q15 := by decide

/-- The iterated profile at stage 15 is `q15`, assembled from chunked step lemmas. -/
theorem iterate_fifteen :
    SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 (17, 17 * 1000000, 0, 0) 15 = q15 := by
  have h0 : ((17, 17 * 1000000, 0, 0) : ℕ × ℕ × ℕ × ℕ) = q0 := by decide
  rw [h0]
  have e1 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 1 = q1 := step_q0
  have e2 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 2 = q2 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 1) = q2
    rw [e1]; exact step_q1
  have e3 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 3 = q3 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 2) = q3
    rw [e2]; exact step_q2
  have e4 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 4 = q4 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 3) = q4
    rw [e3]; exact step_q3
  have e5 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 5 = q5 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 4) = q5
    rw [e4]; exact step_q4
  have e6 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 6 = q6 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 5) = q6
    rw [e5]; exact step_q5
  have e7 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 7 = q7 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 6) = q7
    rw [e6]; exact step_q6
  have e8 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 8 = q8 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 7) = q8
    rw [e7]; exact step_q7
  have e9 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 9 = q9 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 8) = q9
    rw [e8]; exact step_q8
  have e10 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 10 = q10 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 9) = q10
    rw [e9]; exact step_q9
  have e11 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 11 = q11 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 10) = q11
    rw [e10]; exact step_q10
  have e12 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 12 = q12 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 11) = q12
    rw [e11]; exact step_q11
  have e13 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 13 = q13 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 12) = q13
    rw [e12]; exact step_q12
  have e14 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 14 = q14 := by
    show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
      (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 13) = q14
    rw [e13]; exact step_q13
  show SharpSeed.stepProfile (1000000 ^ 2) 79 15 3 3 1
    (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1 q0 14) = q15
  rw [e14]; exact step_q14

/-- `A` is the `max (M * S0) S1` of the final profile `q15`. -/
theorem A_eq : A = max (1000000 * q15.1) q15.2.1 := by decide

/-- `B` is `M^2 * (2*M^2+1)^15` for `M = 10^6`. -/
theorem B_eq : B = 1000000 ^ 2 * (2 * 1000000 ^ 2 + 1) ^ 15 := by decide

set_option exponentiation.threshold 1000 in
/-- **Exponent certificate (kernel `decide`):** `A^228 < B^113`, i.e.
`log B / log A > 228/113 ≈ 2.017699` (numerically `≈ 2.01771`). -/
theorem exponent_gap : A ^ 228 < B ^ 113 := by decide

theorem one_lt_A : 1 < A := by decide

theorem A_sq_lt_B : A ^ 2 < B := by decide

end Concrete

/-! ## The concrete finite-seed certificate and exponent -/

/-- **The sharp seed theorem with `tc = 15`, `r = 79`.**  For
`M = 10^6`, `r = 79` (least `r` with `(2*M^2+1)^16 < r^104`, via
`Tournament.goodLabeling_exists_of_power_bound`), depth `d = 15`
(`L = 17`), there is `f` on `Fin n → Bool` with `0 < n`,
`f (fun _ => false) = false`, nonconstant, `sensitivity f ≤ A`,
`B ≤ blockSensitivityAt f (fun _ => false)`, and `A^228 < B^113`. -/
theorem sharp_seed_bounds15 :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < n ∧ f (fun _ => false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ Concrete.A ∧
      Concrete.B ≤ blockSensitivityAt f (fun _ => false) ∧
      Concrete.A ^ 228 < Concrete.B ^ 113 := by
  have hM : (0 : ℕ) < 1000000 := by norm_num
  have hr : (0 : ℕ) < 79 := by norm_num
  obtain ⟨A⟩ := (regularCyclicTournament 1000000).toTournament.goodLabeling_exists_of_power_bound
    hr (by norm_num) (by decide)
  have hs0 : sensitivity (finalWitness 15 (regularCyclicTournament 1000000) A) ≤
      max (1000000 * (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1
          (15 + 2, (15 + 2) * 1000000, 0, 0) 15).1)
        (SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1
          (15 + 2, (15 + 2) * 1000000, 0, 0) 15).2.1 := by
    rw [finalWitness, sensitivity_reindex]
    exact sharp_finalBoolean_sensitivity15 15 (regularCyclicTournament 1000000) A hr
  have hs : sensitivity (finalWitness 15 (regularCyclicTournament 1000000) A) ≤ Concrete.A := by
    refine hs0.trans ?_
    have h15 : SharpSeed.iterateProfile (1000000 ^ 2) 79 15 3 3 1
        (15 + 2, (15 + 2) * 1000000, 0, 0) 15 = Concrete.q15 :=
      Concrete.iterate_fifteen
    rw [Concrete.A_eq, h15]
  have hb : Concrete.B ≤ blockSensitivityAt
      (finalWitness 15 (regularCyclicTournament 1000000) A) (fun _ => false) := by
    rw [Concrete.B_eq]
    exact finalWitness_blockSensitivity 15 (regularCyclicTournament 1000000) A hr
  have hbp : 0 < Concrete.B := by
    rw [Concrete.B_eq]; positivity
  have hnc : ∃ x y, finalWitness 15 (regularCyclicTournament 1000000) A x ≠
      finalWitness 15 (regularCyclicTournament 1000000) A y :=
    nonconstant_of_blockSensitivityAt_pos _ _ (hbp.trans_le hb)
  exact ⟨constructionDimension 15 1000000 79,
    finalWitness 15 (regularCyclicTournament 1000000) A,
    constructionDimension_pos hM hr,
    finalWitness_zero 15 _ A hr, hnc, hs, hb, Concrete.exponent_gap⟩

/-- **Logarithmic exponent form.**  `228/113 < α = log B / log A`
(numerically `α ≈ 2.01771`). -/
theorem sharp_seed_exponent_gt15 :
    ∃ α : ℝ, (228 : ℝ) / 113 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ, 1 ≤ m →
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤
            (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop := by
  obtain ⟨n, f, hn, hf, hnc, hs, hb, hgap⟩ := sharp_seed_bounds15
  obtain ⟨hα2, hall, hlim⟩ := power_amplification f hf Concrete.A Concrete.B
    hs hb Concrete.one_lt_A Concrete.A_sq_lt_B
  have hα : (228 : ℝ) / 113 < Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ) := by
    have hA1 : (1 : ℝ) < Concrete.A := by exact_mod_cast Concrete.one_lt_A
    have hlogA : (0 : ℝ) < Real.log (Concrete.A : ℝ) := Real.log_pos hA1
    apply (lt_div_iff₀ hlogA).mpr
    have hgapR : (Concrete.A : ℝ) ^ 228 < (Concrete.B : ℝ) ^ 113 := by
      exact_mod_cast hgap
    have h1 : Real.log ((Concrete.A : ℝ) ^ 228) < Real.log ((Concrete.B : ℝ) ^ 113) :=
      Real.log_lt_log (by positivity) hgapR
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  refine ⟨Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ), hα, _,
    fun m => iterateFin f m, ?_, hlim⟩
  intro m _
  obtain ⟨hn', hzero, hnc', hpow, _⟩ := hall m
  exact ⟨hn', hzero, hnc', hpow⟩

end

#print axioms sharp_seed_bounds15
#print axioms sharp_seed_exponent_gt15

end OAI.Paper320.SharpSeed2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

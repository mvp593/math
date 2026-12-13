/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedVisitProducer

/-! A pair of endpoint labels determines at most one free visit. The tape only
needs its Hamming distance, not the individual first-difference positions. -/
namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open scoped BigOperators

def hamming {L b : ℕ} (v w : BitLabel L b) : ℕ := ∑ i, if v i = w i then 0 else 1

private theorem hamming_le {L b : ℕ} (v w : BitLabel L b) : hamming v w ≤ L := by
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum (fun i _ => by split <;> decide)
    _ = L := by simp

private theorem hamming_rectangle {L b : ℕ} (v w : BitLabel L b) (R : BitRectangle L b)
    (hs : v ∈ bitSources R) (ht : w ∈ bitTargets R) : hamming v w = bitCutDistance R.1 := by
  have key := routingDistance_bitRectangle R hs ht
  change (∑ i, if bitLetterIndex b (v i) = bitLetterIndex b (w i) then 0 else 1) = _ at key
  simpa only [Equiv.apply_eq_iff_eq, hamming] using key

/-- The selected list has zero or one visit, and the coefficient index is
precisely the endpoint distance. -/
theorem walshPieceFreeStage_distance (k : ℕ) (e : WalshPieceEndpoints k) :
    walshPieceFreeStage k e.1 e.2 =
      if 2 ∣ hamming e.1 e.2 then [] else
        [walshFreeCoefficientWord (walshHalfLabels k) (hamming e.1 e.2)] := by
  obtain ⟨R, ⟨hs, ht⟩, hu⟩ := existsUnique_bitRectangle e.1 e.2
  have hd := hamming_rectangle e.1 e.2 R hs ht
  have hu' (Q : FreeBitRectangle 2 _ _) (hq : Q ∈ walshFreeRoutes e.1 e.2) : Q.val = R :=
    hu Q.val ((walshFreeRoutes_mem e.1 e.2 Q).mp hq)
  unfold walshPieceFreeStage
  by_cases even : 2 ∣ hamming e.1 e.2
  · have hn : walshFreeRoutes e.1 e.2 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro Q hQ
      exact Q.property (by rwa [hu' Q hQ, ← hd])
    simp [hn, even]
  · let Q : FreeBitRectangle 2 _ _ := ⟨R, by rwa [← hd]⟩
    have hQ : Q ∈ walshFreeRoutes e.1 e.2 := (walshFreeRoutes_mem e.1 e.2 Q).mpr ⟨hs, ht⟩
    have hn : (walshFreeRoutes e.1 e.2).Nodup :=
      (walshFreeRectangleIncidence_nodup false e.1).filter _
    have heq : walshFreeRoutes e.1 e.2 = [Q] := by
      have all (U : FreeBitRectangle 2 _ _) (hU : U ∈ walshFreeRoutes e.1 e.2) : U = Q :=
        Subtype.ext (hu' U hU)
      generalize walshFreeRoutes e.1 e.2 = xs at all hn hQ ⊢
      cases xs with
      | nil => simp at hQ
      | cons a xs =>
        have e₁ := all a (by simp)
        subst a
        congr 1
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro U hU
        have e₂ := all U (by simp [hU])
        subst U
        exact (List.nodup_cons.mp hn).1 hU
    simp [heq, even, walshRectangleAtCoefficientWord, Q, ← hd]

/-- Cut two flat labels into letters with the same ruler, then align them. -/
def walshFreeWordPairs (b : ℕ) (p : Word × (Word × Word)) : List (Word × Word) :=
  (cutLists (ruler p.1, zipSafe [] []
    (walshChargedEndpointChunks b (p.1, p.2.1),
     walshChargedEndpointChunks b (p.1, p.2.2)))).1

private theorem walshFreeWordPairs_easy (b : ℕ) : Easy (walshFreeWordPairs b) := by
  have l : Easy (fun p : Word × (Word × Word) => (p.1, p.2.1)) := by fun_prop
  have r : Easy (fun p : Word × (Word × Word) => (p.1, p.2.2)) := by fun_prop
  have e := walshChargedEndpointChunks_easy b
  exact ((Easy.pair (Easy.ruler Easy.fst) (((l.compose e).pair (r.compose e)).compose
    (Easy.zipSafe [] []))).compose (easy_cut Easy.identity)).fstCompose

private theorem walshFreeWordPairs_correct {L b : ℕ} (g : Word) (hg : g.length = L)
    (v w : BitLabel L b) :
    walshFreeWordPairs b (g, ((List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten,
      (List.ofFn fun i : Fin L => walshChargedLetterWord (w i)).flatten)) =
        List.ofFn (fun i : Fin L => (walshChargedLetterWord (v i), walshChargedLetterWord (w i))) := by
  let l := List.ofFn fun i : Fin L => walshChargedLetterWord (v i)
  let r := List.ofFn fun i : Fin L => walshChargedLetterWord (w i)
  have hl : ∀ x ∈ l, List.length x = b := by
    intro x h; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact walshChargedLetterWord_length _
  have hr : ∀ x ∈ r, List.length x = b := by
    intro x h; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact walshChargedLetterWord_length _
  change (cutLists (ruler g, zipSafe [] []
    (walshChargedEndpointChunks b (g, l.flatten), walshChargedEndpointChunks b (g, r.flatten)))).1 = _
  rw [walshChargedEndpointChunks_spec b _ l rfl hl (by simp [l, hg]),
    walshChargedEndpointChunks_spec b _ r rfl hr (by simp [r, hg]), zipSafe,
    List.zip_append (by simp [l, r]), cutLists, ruler_length, hg]
  have hzip : (l.zip r).length = L := by simp [l, r]
  conv_lhs => rw [← hzip, List.take_append_length]
  simp [l, r, List.ofFn_eq_map, List.zip_map']

/-- On equal-width letters the comparison marks exactly the differing
coordinates. The marks are reduced to a unary count. -/
def walshFreeDistance (b : ℕ) (p : Word × (Word × Word)) : Tally :=
  ((walshFreeWordPairs b p).filter (fun x => !walshEqualLengthWordTest x)).map fun _ => ()

theorem walshFreeDistance_poly (b : ℕ) : Poly (walshFreeDistance b) := by
  have test := walshEqualLengthWordTest_poly.compose Iter.negate.poly
  have ticks : Easy (fun xs : List (Word × Word) => xs.map (fun _ => ())) := by fun_prop
  exact ((walshFreeWordPairs_easy b).poly.compose (Poly.filter _ test)).compose ticks.poly

theorem walshFreeDistance_correct {L b : ℕ} (g : Word) (hg : g.length = L)
    (v w : BitLabel L b) :
    walshFreeDistance b (g, ((List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten,
      (List.ofFn fun i : Fin L => walshChargedLetterWord (w i)).flatten)) = tally (hamming v w) := by
  unfold walshFreeDistance
  rw [walshFreeWordPairs_correct g hg v w, List.ofFn_eq_map, List.filter_map, List.map_map]
  have pred : (fun i : Fin L => !walshEqualLengthWordTest
      (walshChargedLetterWord (v i), walshChargedLetterWord (w i))) = fun i => decide (v i ≠ w i) := by
    funext i
    have ht := walshEqualLengthWordTest_correct (walshChargedLetterWord (v i), walshChargedLetterWord (w i))
      (by simp only [walshChargedLetterWord_length])
    have h : walshEqualLengthWordTest (walshChargedLetterWord (v i), walshChargedLetterWord (w i)) =
        decide (v i = w i) := Bool.eq_iff_iff.mpr (ht.trans (by
          simp only [walshChargedLetterWord_inj, decide_eq_true_eq]))
    rw [h]; simp
  simp only [Function.comp_def, pred]
  apply List.ext_getElem
  · simp only [List.length_map, tally_length]
    rw [hamming, ← List.sum_ofFn, List.ofFn_eq_map]
    generalize List.finRange L = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => by_cases h : v i = w i <;> simp [h, Nat.add_comm] at ih ⊢ <;> exact ih
  · intro j h₁ h₂
    exact Subsingleton.elim _ _

private def walshOddTally (t : Tally) : Bool :=
  t.foldl (fun flag _ => !flag) false

private theorem walshOddTally_poly : Poly walshOddTally := by
  have step : Poly (fun p : Bool × Unit => !p.1) := (Easy.fst.compose Iter.negate).poly
  have fold := Poly.fold_left step 1 1 (by
    intro s qs _
    have hb (b : Bool) : size b = 1 := by cases b <;> rfl
    rw [hb, pow_one]
    omega)
  exact (Easy.identity.pair (Easy.const false)).poly.compose fold

private theorem walshOddTally_correct (t : Tally) : walshOddTally t = decide (¬ 2 ∣ t.length) := by
  have aux (b : Bool) (ts : Tally) :
      ts.foldl (fun flag _ => !flag) b = decide (¬ 2 ∣ ts.length + (if b then 1 else 0)) := by
    induction ts generalizing b with
    | nil => cases b <;> decide
    | cons u ts ih =>
      rw [List.foldl_cons, ih]
      cases b <;> simp [Nat.add_assoc]
  simpa [walshOddTally] using aux false t

/-- Emit no free word at even distance and the exact generated coefficient at
odd distance. The ruler is built from the same unary geometry as the charged
route. -/
def walshFreeVisitProducer (b : ℕ) (p : WalshPackedRouteHeader × (Tally × Tally)) :
    List HermiteFraction :=
  let dist := walshFreeDistance b (p.1.1.map (fun _ => false), p.1.2)
  bif walshOddTally dist then [walshFreeCoeffWordWire (p.2, dist)] else []

theorem walshFreeVisitProducer_poly (b : ℕ) : Poly (walshFreeVisitProducer b) := by
  let P := WalshPackedRouteHeader × (Tally × Tally)
  have prep : Easy (fun p : P => (p.1.1.map (fun _ => false), p.1.2)) := by fun_prop
  have pair : Poly (fun p : P => (p.2, walshFreeDistance b (p.1.1.map (fun _ => false), p.1.2))) :=
    Easy.snd.poly.pair (prep.poly.compose (walshFreeDistance_poly b))
  have emit : Poly (fun p : (Tally × Tally) × Tally =>
      bif walshOddTally p.2 then [walshFreeCoeffWordWire p] else []) :=
    Poly.choose (Easy.snd.poly.compose walshOddTally_poly)
      (walshFreeCoeffWordWire_poly.compose (by fun_prop : Easy (fun x : HermiteFraction => [x])).poly)
      (Easy.const []).poly
  exact pair.compose emit

theorem walshFreeVisitProducer_piece (k : ℕ) (e : WalshPieceEndpoints k) :
    let L := 2 * walshHalfLabels k
    let b := walshAlphabetExponent k
    let m := walshHalfLabels k
    walshFreeVisitProducer b
      ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (e.1 i)).flatten,
                  (List.ofFn fun i : Fin L => walshChargedLetterWord (e.2 i)).flatten)),
        (tally m, tally (walshRectangleWordWidth m))) = walshPieceFreeStage k e.1 e.2 := by
  dsimp only [walshFreeVisitProducer]
  rw [walshFreeDistance_correct _ (by simp) e.1 e.2, walshOddTally_correct, tally_length,
    walshPieceFreeStage_distance, walshFreeCoeffWordWire_eq _ _ (hamming_le e.1 e.2)]
  by_cases h : 2 ∣ hamming e.1 e.2 <;> simp [h]

end AdaptiveTape

#print axioms AdaptiveTape.walshFreeVisitProducer_poly
#print axioms AdaptiveTape.walshFreeVisitProducer_piece
#print axioms AdaptiveTape.walshPieceFreeStage_distance
#print axioms AdaptiveTape.walshFreeDistance_poly
#print axioms AdaptiveTape.walshFreeDistance_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

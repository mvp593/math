/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictBlocks

/-! Local-marker scans cost only a constant number per actual call. In
particular, there are no families of empty free descriptors: the source
set is inhabited and the one-hot bias pivot is always live. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private queries_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {k : ℕ}

private def srcWord {b : ℕ} : (c : Option (Fin b)) → BitRecord b c → BitLetter b
  | none, v => v
  | some i, (w,x) => fun j => if h : j.val < i.val then w ⟨j.val,h⟩ else x

private theorem srcWord_eq {b : ℕ} (c : Option (Fin b)) (v : BitRecord b c) :
    leftBitRecord c (srcWord c v) = v := by
  cases c with
  | none => rfl
  | some i =>
    obtain ⟨w,x⟩ := v
    apply Prod.ext
    · funext j; simp only [leftBitRecord,srcWord,Fin.val_castLE,dite_eq_left j.isLt]
    · simp [leftBitRecord,srcWord]

theorem free_positive (f : Rect k) : 0 < (scheduledFreeRequests f).length := by
  let w : WalshFilmLabel k := fun i => srcWord (f.val.1 i) (f.val.2 i)
  have h : w ∈ bitSources f.val := fun i => (srcWord_eq _ _).symm
  have rank : 0 < srcRank f := by
    rw [srcRank,Rank.target_rank _ _ (walshFreeTargetReference_mem f.val)]
    unfold Rank.measure; omega
  let s : Fin (walshShiftCount k) := ⟨0,by unfold walshShiftCount; positivity⟩
  have hax := congrArg List.length (source_axes f w)
  simp only [List.length_map,h,↓reduceIte,down,List.length_reverse,Iter.lined,List.length_ofFn] at hax
  have pos : 0 < (generatedSourceRequests f w s).length := by
    rw [generatedSourceRequests,List.length_map,hax]; omega
  obtain ⟨q,hq⟩ := List.exists_mem_of_length_pos pos
  have mem : q ∈ scheduledFreeRequests f := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(w,s), Finset.mem_toList.mpr (Finset.mem_univ _),hq⟩)
  exact List.length_pos_of_mem mem

theorem charged_positive (k : ℕ) : 0 < chargedRectCount k := by
  have e {L b t : ℕ} : Nonempty (ChargedRectangle L b t) := by
    refine ⟨⟨⟨0,Nat.zero_lt_succ t⟩,⟨∅,?_⟩,fun _ _ => false⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _,rfl⟩
  exact List.length_pos_of_mem (walshChargedRectangles_mem (Classical.choice e))

private theorem dim_positive (k : ℕ) : 0 < (Geom k).D := by
  change 0 < 1 + 2 * walshHalfLabels k * 2^walshAlphabetExponent k
  omega

private theorem free_bound (xs : List (Rect k)) : xs.length ≤
    (xs.map (fun f => (scheduledFreeRequests f).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; have := free_positive x; omega

private theorem common_count (k n : ℕ) :
    (charged k n).length = chargedRectCount k * (walshQueryCount k * walshShiftCount k * 2) := by
    simp only [charged,chargedAt,common,List.length_flatMap,List.map_const',List.sum_replicate_nat,
      List.length_cons,List.length_nil,List.length_range,scheduledChargedEntries,List.length_map,
      List.length_finRange,queries_eq]

theorem pass_bound (k n : ℕ) : (pass k n).length ≤ 4 * (scheduledFilmRequests k).length := by
  have h := free_bound (freeList k)
  have hp : 0 < chargedRectCount k * (walshQueryCount k * walshShiftCount k) := by
    have := charged_positive k
    unfold walshQueryCount walshShiftCount; positivity
  have hd := dim_positive k
  have hc := Nat.mul_le_mul_left (chargedRectCount k * (walshQueryCount k * walshShiftCount k) * 2) hd
  rw [scheduledFilmRequests_length_expanded]
  simp only [pass,List.length_append,List.length_cons,List.length_nil,common_count,List.length_flatMap,
    sides,List.map_const',List.sum_replicate_nat]
  unfold freeList at *
  simp only [← Nat.mul_assoc,Geom] at *
  omega

theorem count_bound (k : ℕ) :
    (plan k).length ≤ 4 * (scheduledOrderedRectangleRequests k).length + 2 := by
  rw [scheduledOrderedRectangleRequests_eq]
  have h (xs : List ℕ) : (xs.flatMap (pass k)).length ≤
      4 * (xs.flatMap (fun _ => scheduledFilmRequests k)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append]
      have := pass_bound k x; omega
  simp only [plan,List.length_append,List.length_cons,List.length_nil]
  have := h (scheduledDescending (walshWindowDegree k)); omega

#print axioms free_positive
#print axioms pass_bound
#print axioms count_bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

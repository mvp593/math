/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexMaskedSort
import AdaptiveWalshFlexSelectAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip Staff
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private walshFeatureIndex from AdaptiveWalshRectangleSystem
open private walshFreeConstraintSet from AdaptiveWalshFreeCharts
open private full_eq from AdaptiveWalshAstraPredictTests
noncomputable section
set_option maxHeartbeats 460000
variable {L b : ℕ}

abbrev pos (t : Fin (L * 2^b)) : Fin L × Fin (2^b) := finProdFinEquiv.symm t

def isPivot (f : FreeBitRectangle 2 L b) (t : Fin (L*2^b)) :=
  walshFreeConstraintCoordinate f.val (Fin.natAdd 1 t)

def isRef (f : FreeBitRectangle 2 L b) (t : Fin (L*2^b)) :=
  decide ((pos t).2 = walshLetterIndex b (walshFreeTargetReference f.val (pos t).1))

theorem feature_tail (t : Fin (L*2^b)) : walshFeatureIndex L (2^b) (Fin.natAdd 1 t) = .inr (pos t) := by
  rw [walshFeatureIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]; rfl

private def inspect (x : (Tests.Frame × Tally × Tally) × Tally) :=
  let u := Staff.quot (x.2,x.1.2.2)
  let a := Iter.pick ([],[]) (x.1.1,u.1)
  let w := Digits.letter (x.1.2.1,u.2)
  (Tests.pivot (a,w),walshEqualLengthWordTest (a.2,w),u.1)

private theorem inspect_poly : Poly inspect := by
  have l := Digits.letter_poly
  have a := Tests.pivot_poly
  have e := Tests.equal_poly
  unfold inspect; dsimp only; fun_prop

private theorem inspect_eq (f : FreeBitRectangle 2 L b) (t : Fin (L*2^b)) :
    inspect ((Tests.fixedFrame f,tally b,tally (2^b)),tally t.val) =
      (isPivot f t,isRef f t,tally (pos t).1.val) := by
  let v := walshFreeTargetReference f.val
  let i := (pos t).1
  let w := (walshLetterIndex b).symm (pos t).2
  have eq : Digits.letter (tally b,tally (pos t).2.val) = List.ofFn w := by
    simpa only [w,Equiv.apply_symm_apply] using Digits.letter_eq w
  simp only [inspect,Staff.quot_r]
  change (Tests.pivot (Iter.pick ([],[]) (Tests.fixedFrame f,tally i.val),Digits.letter (tally b,tally (pos t).2.val)),
    walshEqualLengthWordTest ((Iter.pick ([],[]) (Tests.fixedFrame f,tally i.val)).2,
      Digits.letter (tally b,tally (pos t).2.val)),tally i.val) = _
  rw [eq,Tests.fixedFrame,Tests.frame,Iter.entry]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) (Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl)
  · rw [Tests.pivot_iff,isPivot,walshFreeConstraintCoordinate,feature_tail]
    change Rank.allowed (f.val.1 i) (v i) w ↔ decide (w ≠ v i ∧ f.val.2 i = rightBitRecord (f.val.1 i) w) = true
    rw [decide_eq_true_eq,Rank.allowed,and_comm]
    exact and_congr Iff.rfl (eq_comm.trans (by rw [walshFreeTargetReference_mem f.val i]))
  · change walshEqualLengthWordTest (List.ofFn (v i),List.ofFn w) = true ↔ _
    rw [full_eq,isRef,decide_eq_true_eq]
    exact eq_comm.trans (walshLetterIndex b).symm_apply_eq

variable {X : Type} {r : Regime X} {P : X → Parent} {f : (i : X) → Rect (P i).k}

abbrev widthTail (k : ℕ) := 2*walshHalfLabels k * 2^walshAlphabetExponent k

theorem inspect_at (a : Environment r P) (frame : r.Has (fun i => Tests.fixedFrame (f i)))
    (t : (i : X) → Fin (widthTail (P i).k)) (ht : r.Has (fun i => tally (t i).val)) :
    r.Has (fun i => (isPivot (f i) (t i),isRef (f i) (t i),tally (pos (t i)).1.val)) := by
  simp_rw [← inspect_eq]
  exact ((frame.pair ((a.atWidth Mint.alphabet).pair (a.atWidth Mint.letters))).pair ht).thenDo inspect_poly

#print axioms inspect_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

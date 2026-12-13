/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRow
import AdaptiveNativeShiftTable

/-! Index the physical shift table without projecting away multiplicities. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open NativeGood
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 512

def shift {m : ℕ} (hm : 2 ≤ m) (i : Fin (rows m)) : Fin m → ZMod 2 := by
  let g := binaryWordPolynomial (NativeGood.q m)
  have h := q_spec hm
  letI : Fact (Irreducible g) := ⟨h.2.1⟩
  let d := Nat.clog 2 m
  let v := 6*d
  have hpos : 0 < g.natDegree := h.2.2.1.symm ▸ Nat.clog_pos (by decide : 1 < 2) hm
  have fit : m ≤ 2 ^ g.natDegree := by rw [h.2.2.1]; exact Nat.le_pow_clog (by decide) _
  exact predictorShift (shiftFieldProject h.1 ⟨0,hpos⟩) (shiftFieldNodes h.1 fit)
    (shiftFieldRowOrder h.1 v (i.cast (by rw [h.2.2.1]; exact pow_mul _ _ _)))

theorem shiftOrdered {m : ℕ} (hm : 2 ≤ m) :
    NativeGood.table m = List.ofFn (fun i : Fin (rows m) => row (shift hm i)) := by
  have h := NativeGood.table_eq ⟨m,hm⟩
  dsimp only at h
  rw [h]
  apply List.ext_getElem
  · simp only [List.length_ofFn,rows,pow_mul]
  intro j hj hj'
  rw [List.getElem_ofFn,List.getElem_ofFn]; rfl

theorem shiftGet {m : ℕ} (hm : 2 ≤ m) (i : Fin (rows m)) :
    Iter.pick [] (NativeGood.table m,tally i.val) = row (shift hm i) := by
  rw [shiftOrdered hm,Iter.entry]

abbrev ShiftJob := (m : NativeGood.Query) × Fin (rows m.val)

def shiftCost (e : ℕ) (j : ShiftJob) := (rows j.1.val+1)^e

theorem getShift : ∃ e, BoundedTask (shiftCost e) (shiftCost e)
    (fun j => send (tally j.1.val,tally j.2.val)) (fun j => send (row (shift j.1.property j.2))) := by
  obtain ⟨C,d,H⟩ := NativeGood.table_task
  let arg (j : ShiftJob) := (NativeGood.table j.1.val,tally j.2.val)
  have before := (H.on (fun j : ShiftJob => j.1)).left (fun j => send (tally j.2.val))
  have after := BoundedTask.of_time ((Iter.facile ([] : Word)).on arg)
  have leg := before.compose after
  have sizeArg (j : ShiftJob) : size (arg j) ≤ 5*(rows j.1.val+1)^2 := by
    let m := j.1.val
    have hm : m ≤ rows m := (physicalScale_bounds j.1.property).1
    have rowSz : size (NativeGood.table m) ≤ 1 + rows m * (2*m+1+1) := by
      rw [shiftOrdered j.1.property]
      exact sizeTab _ (fun i => by rw [size_word,row,List.length_ofFn])
    change size (NativeGood.table m,tally j.2.val) ≤ 5*(rows m+1)^2
    rw [size_prod,size_tally,tally_length]
    have hi : j.2.val < rows m := j.2.isLt
    nlinarith [Nat.mul_le_mul_left (rows m) hm]
  refine ⟨d+2,?_⟩
  have bound (j : ShiftJob) : (rows j.1.val + 1)^d ≤ shiftCost (d+2) j ∧
      size (arg j) ≤ 5*shiftCost (d+2) j := by
    unfold shiftCost; constructor
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (sizeArg j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have priced : BoundedTask (shiftCost (d+2)) (shiftCost (d+2))
      (fun j => send (tally j.1.val,tally j.2.val)) (fun j => send (Iter.pick [] (arg j))) := by
    refine leg.bound (C+20) (C+20) ?_ ?_
    · intro j
      change C * (rows j.1.val+1)^d + size (arg j) + 1 ≤ _
      have := Nat.mul_le_mul_left C (bound j).1; have := (bound j).2
      rw [Nat.add_mul,Nat.mul_add]; omega
    · intro j
      change max (C * (rows j.1.val+1)^d + size (tally j.2.val)) (size (arg j) + size (arg j)) + 1 ≤ _
      have h₀ : size (tally j.2.val) ≤ size (arg j) := by unfold arg; simp only [size_prod]; omega
      have := Nat.mul_le_mul_left C (bound j).1; have := (bound j).2
      rw [Nat.add_mul,Nat.mul_add]; omega
  exact priced.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun j => congrArg send (shiftGet j.1.property j.2))

#print axioms shiftOrdered
#print axioms getShift
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

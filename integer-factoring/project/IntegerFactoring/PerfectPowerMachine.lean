/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PerfectPower
import IntegerFactoring.PresieveMachine
import IntegerFactoring.FactoringScheduleMachine
import Mathlib.Data.List.Basic
import ToTuring.Lib.List1b

namespace IntegerFactoring

open Groundwork

private abbrev PowerInput := Nat × List Unit × Nat

set_option maxHeartbeats 1000000 in
private theorem powerDivisorAtSlots_polyT :
    PolyT (fun p : PowerInput => powerDivisorAt p.1 p.2.1.length (p.2.1.take p.2.2).length) := by
  let r (p : PowerInput) := floorRootDigits p.1 (p.2.1.take p.2.2).length p.2.1.length 0
  have ht : PolyT (fun p : PowerInput => p.2.1.take p.2.2) :=
    PolyT.take (by fun_prop) (by fun_prop)
  have hargs : PolyT (fun p : PowerInput => (p.1, p.2.1.take p.2.2, p.2.1, 0)) :=
    PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.prodMk ht
      (PolyT.prodMk (PolyT.fst (PolyT.snd PolyT.id')) (PolyT.const 0)))
  have hr : PolyT r := PolyT.comp floorRootDigits_polyT hargs
  have hp : PolyT (fun p : PowerInput => r p ^ (p.2.1.take p.2.2).length) :=
    PolyT.pow_unary hr (Unary.of_length ht)
  have hgood : PolyT (fun p : PowerInput =>
      decide (2 ≤ r p ∧ r p < p.1 ∧ r p ^ (p.2.1.take p.2.2).length = p.1)) :=
    PolyT.decide_and (PolyT.decide_le (PolyT.const 2) hr)
      (PolyT.decide_and (PolyT.decide_lt hr (by fun_prop)) (PolyT.decide_eq hp (by fun_prop)))
  exact PolyT.ite' hgood (PolyT.some' hr) (PolyT.const none)

private theorem rangeTwo_polyT : PolyT (fun cap : List Unit => List.range' 2 (cap.length - 1)) := by
  apply (PolyT.tail rangeOne_polyT).congr
  intro cap
  cases cap <;> simp [List.range'_succ]

set_option maxHeartbeats 1000000 in
theorem perfectPowerDivisor_polyT : PolyT perfectPowerDivisor := by
  have slots : PolyT (fun n => List.replicate (factoringLog n) ()) := factoringLog_unary
  have scan : PolyT (fun p : Nat × List Unit =>
      (List.range' 2 (p.2.length - 1)).findSome? (powerDivisorAt p.1 p.2.length)) := by
    have checkArgs : PolyT (fun q : (Nat × List Unit) × Nat => (q.1.1, q.1.2, q.2)) :=
      PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id'))
        (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))
    have check : PolyT (fun q : (Nat × List Unit) × Nat =>
        powerDivisorAt q.1.1 q.1.2.length (q.1.2.take q.2).length) :=
      PolyT.comp powerDivisorAtSlots_polyT checkArgs
    have h := PolyT.head? (PolyT.filterMap (f := fun (p : Nat × List Unit) k =>
      powerDivisorAt p.1 p.2.length (p.2.take k).length) check
      (PolyT.comp rangeTwo_polyT (show PolyT (fun p : Nat × List Unit => p.2) by fun_prop)))
    refine h.congr (fun p => ?_)
    rw [findSome?_eq_head_filterMap]
    congr 1
    apply List.filterMap_congr rfl
    intro k hk
    have hle : k ≤ p.2.length := by
      obtain ⟨hl, hh⟩ := List.mem_range'_1.mp hk
      omega
    rw [List.length_take, Nat.min_eq_left hle]
  exact (PolyT.comp scan (PolyT.prodMk PolyT.id' slots)).congr (fun n => by simp [perfectPowerDivisor])

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

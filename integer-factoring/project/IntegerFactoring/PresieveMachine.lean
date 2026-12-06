/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.Presieve
import IntegerFactoring.ModularArithmeticMachine
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

theorem cappedRange_polyT : PolyT (fun p : List Unit × Nat => cappedRange p.1 p.2) :=
  let input := PolyT.id' (α := List Unit × Nat)
  PolyT.range (Unary.of_length (PolyT.take (PolyT.snd input) (PolyT.fst input)))

theorem findSome?_eq_head_filterMap {α β : Type} (f : α → Option β) (xs : List α) :
    xs.findSome? f = (xs.filterMap f).head? := List.head?_filterMap.symm

theorem rangeOne_polyT : PolyT (fun cap : List Unit => List.range' 1 cap.length) := by
  have shifted := PolyT.map (f := fun (_ : List Unit) j => j + 1)
    (PolyT.add (PolyT.snd PolyT.id') (PolyT.const 1)) (PolyT.range (Unary.of_length PolyT.id'))
  apply shifted.congr
  intro cap
  simpa only [List.range_eq_range', Nat.add_comm 1, Nat.zero_add] using
    (List.map_add_range' (a := 1) 0 cap.length 1)

/-- Both scan limits arrive as unary words. The two GCD scans have the same
result as the short-circuiting presieve. -/
theorem boundedPresieve_polyT :
    PolyT (fun p : Nat × Nat × List Unit × List Unit => boundedPresieve p.1 p.2.1
      p.2.2.1.length p.2.2.2.length) := by
  let P := Nat × Nat × List Unit × List Unit
  have input := PolyT.id' (α := P)
  have tick := PolyT.id' (α := P × Nat)
  have context := PolyT.fst tick
  have number := PolyT.fst context
  have trial := PolyT.snd tick
  have limits := PolyT.snd (PolyT.snd input)
  have left : PolyT (fun p : P =>
      (List.range' 1 p.2.2.1.length).findSome? (properGcd p.1)) := by
    have h := PolyT.comp properGcd_polyT (PolyT.prodMk number trial)
    exact (PolyT.head? (PolyT.filterMap (f := fun (p : P) a => properGcd p.1 a) h
      (PolyT.comp rangeOne_polyT (PolyT.fst limits)))).congr
      (fun p => (findSome?_eq_head_filterMap _ _).symm)
  have right : PolyT (fun p : P => (List.range' 1 p.2.2.2.length).findSome?
      (fun a => properGcd p.1 (baseDistance a p.2.1))) := by
    have base := PolyT.fst (PolyT.snd context)
    have distance := PolyT.add (PolyT.sub trial base) (PolyT.sub base trial)
    have h := PolyT.comp properGcd_polyT (PolyT.prodMk number distance)
    exact (PolyT.head? (PolyT.filterMap (f := fun (p : P) a => properGcd p.1 (baseDistance a p.2.1))
      h (PolyT.comp rangeOne_polyT (PolyT.snd limits)))).congr
      (fun p => (findSome?_eq_head_filterMap _ _).symm)
  have h := PolyT.optionElim (f := fun (_ : P) d => some d) left right (PolyT.some' (PolyT.snd PolyT.id'))
  exact h.congr (fun p => by
    unfold boundedPresieve
    cases (List.range' 1 p.2.2.1.length).findSome? (properGcd p.1) <;> rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

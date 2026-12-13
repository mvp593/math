/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotEarly

/-! Primitive address script with ordered swap trace. All paid operations
exchange a single left/right slot pair. The free operations are directed
from earlier to later slots in the actual layout, or single-slot signs.
`pull` and `post` are triangular block additions with no self-dependence. -/
namespace AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ}

abbrev Slot (p k m : ℕ) := Axis p k ⊕ Fin m

inductive Gate (p k n m : ℕ)
  | across (a : Axis p k)
  | pair (j : Fin m)
  | signL (a : Axis p k)
  | signR (a : Axis p k)
  | feed (a b : Axis p k) (c : ZMod n)
  | feedPair (j : Fin m) (b : Axis p k) (c : ZMod n)
  | pull (j : Fin m) (g : Reserve p k n →+ Pair n)
  | post (j : Fin m) (g : Pair n →+ Reserve p k n)

namespace Gate

def step : Gate p k n m → Addr p k n m → Addr p k n m
  | .across a, x => (Function.update x.1 a (x.2.2 a),x.2.1,Function.update x.2.2 a (x.1 a))
  | .pair j, x => Q j x
  | .signL a, x => (negateSlot a x.1,x.2)
  | .signR a, x => (x.1,x.2.1,negateSlot a x.2.2)
  | .feed a b c, x => (x.1,x.2.1,x.2.2 + (c*x.1 a) • spike b)
  | .feedPair j b c, x => (x.1,x.2.1,x.2.2 + (c*(x.2.1 j).1) • spike b)
  | .pull j g, x => (x.1,Function.update x.2.1 j (x.2.1 j + g x.1),x.2.2)
  | .post j g, x => (x.1,x.2.1,x.2.2 + g (x.2.1 j))

def calls : Gate p k n m → List (Slot p k m)
  | .across a => [.inl a]
  | .pair j => [.inr j]
  | _ => []

def undo : Gate p k n m → Gate p k n m
  | .feed a b c => .feed a b (-c)
  | .feedPair j b c => .feedPair j b (-c)
  | .pull j g => .pull j (-g)
  | .post j g => .post j (-g)
  | a => a

@[simp] theorem calls_undo (g : Gate p k n m) : g.undo.calls = g.calls := by cases g <;> rfl

theorem sign_sign (a : Axis p k) (x : Reserve p k n) : negateSlot a (negateSlot a x) = x := by
  funext b; by_cases h : b = a <;> simp [negateSlot,spike,h] <;> ring

@[simp] theorem step_undo (g : Gate p k n m) (x : Addr p k n m) : g.undo.step (g.step x) = x := by
  cases g <;> simp [undo,step,sign_sign,Q]

def run (s : List (Gate p k n m)) (x : Addr p k n m) := s.foldl (fun x g => g.step x) x

def trace (s : List (Gate p k n m)) := s.flatMap calls

@[simp] theorem run_append (s t : List (Gate p k n m)) (x : Addr p k n m) :
    run (s++t) x = run t (run s x) := List.foldl_append

@[simp] theorem trace_append (s t : List (Gate p k n m)) : trace (s++t) = trace s ++ trace t :=
  List.flatMap_append

def back (s : List (Gate p k n m)) := s.reverse.map undo

theorem run_back (s : List (Gate p k n m)) (x : Addr p k n m) :
    run (back s) (run s x) = x := by
  induction s generalizing x with
  | nil => rfl
  | cons g s ih =>
    rw [show back (g::s) = back s ++ [g.undo] by simp [back],run_append]
    change g.undo.step (run (back s) (run s (g.step x))) = x
    rw [ih,step_undo]

theorem trace_back (s : List (Gate p k n m)) : trace (back s) = (trace s).reverse := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    rw [show back (g::s) = back s ++ [g.undo] by simp [back],trace_append,ih]
    cases g <;> simp [trace,calls,undo]
end Gate
end
#print axioms Gate.run_back
#print axioms Gate.trace_back
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

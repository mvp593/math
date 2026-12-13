/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import OAI.Computability.IntegerMultiplication.Code.Automata

/-! A linear delimiter codec for ragged extension words, with an Easy
inverse. The decoder never scans the accumulated word vector as part of
a bit step: `Task.left` pushes one bit onto its head at unit cost. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny.Pair
open OAI.Computability.IntegerMultiplication Code Bits
open AstraSolve
set_option maxHeartbeats 900000

abbrev Tag := Bool × Bool
abbrev State := Word × E

def push (s : State) (t : Tag) : State :=
  bif t.1 then (t.2 :: s.1,s.2) else ([],s.1 :: s.2)

theorem push_unit : Computes (fun _ => 1) (fun x : Tag × State => push x.2 x.1) := by
  apply Task.finite_select (Prod.fst : Tag × State → Tag) (p := fun i => send i.2)
  intro b
  let U := {x : Tag × State // x.1 = b}
  cases b with
  | mk u v =>
    cases u with
    | false =>
      let X := {x : Tag × State // x.1 = (false,v)}
      have h := Task.supply (send ([] : Word)) (fun i : X => send i.val.2)
      refine (h.mono (b' := fun _ => 1) (by simp)).conform (fun _ => rfl) (fun _ => rfl) ?_
      intro ⟨⟨t,s⟩,ht⟩
      change t = (false,v) at ht; subst t; rfl
    | true =>
      let X := {x : Tag × State // x.1 = (true,v)}
      have h := (Task.supply (send v) (fun i : X => send i.val.2.1)).left (fun i => send i.val.2.2)
      refine (h.mono (b' := fun _ => 1) (by simp)).conform (fun _ => rfl) (fun _ => rfl) ?_
      intro ⟨⟨t,s⟩,ht⟩
      change t = (true,v) at ht; subst t; rfl

def scan (x : List Tag × State) := x.1.foldl push x.2

theorem scan_easy : Easy scan := by
  have h := Task.foldLeft (X := Tag) (Z := State) (Y := Unit)
    (fun _ => send) (fun _ => send) (fun _ => push) (fun _ _ => 1)
    (D := fun _ _ => True)
    (push_unit.on (fun i : {u : Tag × State × Unit // True} => (i.val.1,i.val.2.1)))
  refine Easy.of_bound (f := scan) (a := fun i : List Tag × State => i.1.length + size i.1) ?_ 2 ?_
  · refine (h.on (fun i => ⟨(i.1,i.2,()),by simp⟩)).conform ?_ ?_ (by simp [scan])
    · intro x
      have hh (l : List Tag) : costSum (fun _ => 1) l = l.length := by induction l <;> simp_all [Nat.add_comm]
      dsimp only
      rw [Task.forest_send,size,hh]
    · intro; simp
  intro i
  simp only [size_prod]
  have := costSum_le_length_size i.1
  omega

def block (w : Word) : List Tag := (false,false) :: w.map (fun b => (true,b))
def tags (x : E) := (x.map block).flatten
def untag (x : List Tag) : E := (scan (x.reverse,([],[]))).2

theorem tags_easy : Easy tags := by
  have e : Easy block := ((Easy.const _).pair (Easy.mapping (Easy.finite (fun b : Bool => (true,b))))).compose Easy.cons
  exact (e.mapping).compose Easy.flatten

theorem untag_easy : Easy untag :=
  ((Easy.reverse.pair (Easy.const (([],[]) : State))).compose scan_easy).sndCompose

theorem push_bits (w : Word) (s : E) : (w.map (fun b => (true,b))).reverse.foldl push ([],s) = (w,s) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,List.reverse_cons,List.foldl_append,ih]; rfl

theorem untag_tags (x : E) : untag (tags x) = x := by
  suffices h : (tags x).reverse.foldl push ([],[]) = ([],x) from congrArg Prod.snd h
  induction x with
  | nil => rfl
  | cons w x ih =>
    change (block w ++ tags x).reverse.foldl push ([],[]) = _
    rw [List.reverse_append,List.foldl_append,ih,block,List.reverse_cons,List.foldl_append,push_bits]
    rfl

#print axioms push_unit
#print axioms untag_easy
#print axioms untag_tags
end AdaptiveTape.NativeFourier.Wire.Skinny.Pair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

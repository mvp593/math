/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRate
import AdaptiveNativeAstraMintShift

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path NativeLarge
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

/-- A stage/query on a physically enumerated shift. Only its coefficient
index, not the shift or the binary field modulus, will be supplied. -/
structure Job where
  c : Call
  i : Fin c.R
  selected : c.a.β = shift c.a.arity i

namespace Job
variable (j : Job)

def rank : ShiftJob := ⟨⟨j.c.a.m,j.c.a.arity⟩,j.i⟩

def header := (((tally j.c.a.m,tally j.i.val),tally j.c.a.p),j.c.header.2)

def due (e : ℕ) (j : Job) := Call.due e j.c

def input := send (j.header,j.c.x)

private theorem initialSize {e : ℕ} {out : Call → Code.Tree}
    (h : BoundedTask (Call.due e) (Call.due e) (fun c => send (c.header,c.x)) out) :
    ∃ K, ∀ j : Job, size (j.c.header,j.c.x) ≤ K * (due e j+1) := by
  obtain ⟨cmd,K,T⟩ := h
  refine ⟨K,fun j => ?_⟩
  obtain ⟨n,hn,H⟩ := T j.c [] (fun _ => []) 0 (fun _ => by simp [letters])
  have start := H.start 0
  rw [letters_here,List.length_append,Tree.spell_length] at start
  simpa only [size,due,letters,List.flatMap_nil,List.length_nil,Nat.add_zero,Nat.zero_add] using start

theorem monotone {d e : ℕ} (h : d ≤ e) (j : Job) : due d j ≤ due e j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem useCall {e : ℕ} {out : Call → Code.Tree}
    (h : BoundedTask (Call.due e) (Call.due e) (fun c => send (c.header,c.x)) out) :
    ∃ d, BoundedTask (due d) (due d) input (fun j => out j.c) := by
  obtain ⟨d,T⟩ := getShift
  obtain ⟨K,hs⟩ := initialSize h
  have read : BoundedTask (fun j : Job => shiftCost d j.rank) (fun j : Job => shiftCost d j.rank)
      (fun j => send (tally j.c.a.m,tally j.i.val)) (fun j => send (row j.c.a.β)) :=
    (T.on rank).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun j => congrArg send (congrArg row j.selected.symm))
  have init := ((read.left (fun j => send (tally j.c.a.p))).left
    (fun j => send j.c.header.2)).left (fun j => send j.c.x)
  have ld (j : Job) : shiftCost d j.rank ≤ due (d+e) j :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos j.c.n)).trans (monotone (Nat.le_add_right d e) j)
  have le (j : Job) := monotone (Nat.le_add_left e d) j
  refine ⟨d+e,(init.compose (h.on c)).bound 3 (K+3) ?_ ?_⟩
  · intro j; change shiftCost d j.rank + due e j + 1 ≤ _
    have := ld j; have := le j; omega
  intro j
  change max (shiftCost d j.rank + size (tally j.c.a.p) + size j.c.header.2 + size j.c.x) (due e j) + 1 ≤ _
  have hsz : size (tally j.c.a.p) + size j.c.header.2 + size j.c.x ≤ K * (due (d+e) j + 1) := by
    refine le_trans ?_ ((hs j).trans (Nat.mul_le_mul_left K (Nat.succ_le_succ (le j))))
    change _ ≤ size (((row j.c.a.β,tally j.c.a.p),j.c.header.2),j.c.x)
    simp only [size_prod]; omega
  rw [Nat.add_mul]; have := ld j; have := le j; omega

theorem wire : ∃ e, BoundedTask (due e) (due e) input (fun j => send j.c.family.toProgram.wire) := by
  obtain ⟨e,h⟩ := Call.wire
  exact useCall (out := fun c => send c.family.toProgram.wire) h

theorem execute : ∃ e, BoundedTask (due e) (due e) input (fun j => send j.c.family.toProgram.out) := by
  obtain ⟨e,h⟩ := Call.execute
  exact useCall (out := fun c => send c.family.toProgram.out) h

#print axioms wire
#print axioms execute
end Job
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

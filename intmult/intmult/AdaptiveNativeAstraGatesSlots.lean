/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesProgram

/-! One reached chart program per physical Lot slot. `stream` is the exact
list, transported only across equality of the two radix exponents. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

private theorem singles_length (l : List (EntryRow H i)) (hs : Singles H i l) :
    l.length = (l.flatMap EntryRow.ops).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨q,hq⟩ := hs d (List.mem_cons_self ..)
    have hx : d.ops = [q] := congrArg EntryRow.ops hq
    rw [List.flatMap_cons,hx,List.singleton_append,List.length_cons,List.length_cons]
    exact congrArg Nat.succ (ih (fun a h => hs a (List.mem_cons_of_mem _ h)))

private theorem cast_length {A B : Type} (e : A = B) (l : List A) :
    (cast (congrArg List e) l).length = l.length := by cases e; rfl

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))
  (bias : Fiber H i →+ Fiber H i) (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)
  (h : Handler H i (Fiber H i)) (Y : Lab parameter i → Cell H i)

def stream : List (Letter H i) :=
  cast (congrArg (fun e => List (AstraPivot.Slot (Mod (parameter := parameter) i) e (m (Jb H i))))
    (radix H i).symm) (lot H i bias moves (deck H i u r Y)).slots

include v in
theorem exact_length : (record H i h (stage H i bias moves) Y).2.length =
    (lot H i bias moves (deck H i u r Y)).slots.length :=
  (singles_length H i _ (singles_record H i h (stage H i bias moves) Y)).trans
    ((congrArg List.length (record_lot H i u v r bias moves h Y)).trans
      (cast_length (congrArg (fun e => AstraPivot.Slot (Mod (parameter := parameter) i) e (m (Jb H i)))
        (radix H i).symm) _))

include b v in
theorem slot_read (j : ℕ) (w : Letter H i)
    (e : (stream H i u r bias moves Y)[j]? = some w) :
    ∃ x, (record H i h (stage H i bias moves) Y).2[j]? = some (entry H i x w) ∧
      (one H i x w).rows i = [entry H i x w] ∧
      ((one H i x w).target.get i)[0]? = some (next H i x w).code ∧
      ∀ z : LandAt H i, ∀ p : ℕ,
        Sweep.read p ((((one H i x w).target.get i)[0]?).getD []) (place H i u r c g s z).val =
          x.atF p (place H i u r c g s ((gate (Jb H i) w).step z)) := by
  have he := (record_order H i h (stage H i bias moves) Y).symm.trans
    (record_lot H i u v r bias moves h Y)
  exact program_at H i b u v r c g s h (stage H i bias moves) Y j w
    ((congrArg (fun l : List (Letter H i) => l[j]?) he).trans e)

#print axioms exact_length
#print axioms slot_read
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

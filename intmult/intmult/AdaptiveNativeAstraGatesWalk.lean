/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesSingle

/-! Full row semantics. Free triangular steps are explicit pure reindexings, not tape programs. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Sites := Fin (P (Jb H i)) × Fin (G (Jb H i)) × Fin (S (Jb H i)) × LandAt H i

def index : Sites H i ≃ Col (Jb H i) :=
  ((Equiv.prodCongr (Equiv.refl _) (AstraPivot.layout (shape (reserve_eq H i)))).trans
    finProdFinEquiv).trans (finCongr (by unfold P T cells; ac_rfl))

def pull (t : Atom H i) (z : Col (Jb H i)) :=
  let q := (index H i).symm z
  index H i (q.1,q.2.1,q.2.2.1,t.undo.step q.2.2.2)

def free (t : Atom H i) (x : Cell H i) : Cell H i :=
  ⟨x.x ∘ pull H i t,fun _ => x.width _⟩

def advance (x : Cell H i) (t : Atom H i) : Cell H i :=
  match t.calls with
  | [] => free H i t x
  | w::_ => next H i x w

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

theorem free_read (x : Cell H i) (t : Atom H i) (z : LandAt H i) (p : ℕ) :
    (free H i t x).atF p (place H i u r c g s z) =
      x.atF p (place H i u r c g s (t.undo.step z)) := by
  change x.atF p (pull H i t (index H i (sub H i u r c,g,s,z))) = _
  rw [pull,Equiv.symm_apply_apply]; rfl

include b v in
theorem advance_read (x : Cell H i) (t : Atom H i) (z : LandAt H i) (p : ℕ) :
    (advance H i x t).atF p (place H i u r c g s z) =
      x.atF p (place H i u r c g s (t.undo.step z)) := by
  cases t with
  | across a => exact read H i b u v r c g s x (.inl a) z p
  | pair j => exact read H i b u v r c g s x (.inr j) z p
  | _ => exact free_read H i u r c g s x _ z p

def walk (x : Cell H i) (l : List (Atom H i)) := l.foldl (advance H i) x

include b v in
theorem walk_read (x : Cell H i) (l : List (Atom H i)) (z : LandAt H i) (p : ℕ) :
    (walk H i x l).atF p (place H i u r c g s z) =
      x.atF p (place H i u r c g s (AstraPivot.Gate.run (AstraPivot.Gate.back l) z)) := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    rw [show AstraPivot.Gate.back (t::l) = AstraPivot.Gate.back l ++ [t.undo] by simp [AstraPivot.Gate.back],
      AstraPivot.Gate.run_append]
    exact (ih (advance H i x t)).trans (advance_read H i b u v r c g s x t _ p)

#print axioms free_read
#print axioms advance_read
#print axioms walk_read
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

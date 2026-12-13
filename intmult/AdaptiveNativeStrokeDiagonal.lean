/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRegister

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime
variable {A D : Type}

/-- Compress a shift-indexed reference calculation into one physical row. -/
def diagonal (X : Fin (B H i).R → A → Cell H i) (a : A) : Cell H i :=
  register H i (fun u r => deck H i u r (X r) a)

theorem read_diagonal (X : Fin (B H i).R → A → Cell H i) (u : Fin (pre (Jb H i)))
    (r : Fin (B H i).R) : deck H i u r (diagonal H i X) = deck H i u r (X r) := by
  funext a t c
  exact register_at H i (fun u r => deck H i u r (X r) a) u r t c

theorem diagonal_at (X : Fin (B H i).R → A → Cell H i) (a : A) (u : Fin (pre (Jb H i)))
    (r : Fin (B H i).R) (c : Fin (B H i).C) (t : Fin (T (Jb H i))) :
    (diagonal H i X a).x (site (sub H i u r c) t) = born (deck H i u r (X r) a t c).val := by
  change born (readGrid H i (fun u r => deck H i u r (X r) a) (grid H i ((u,r,c),t))).val = _
  rw [readGrid,Equiv.symm_apply_apply]

/-- A route commutes *byte for byte* with diagonal compression. In
particular one physical walk pays for every shift, not one per shift. -/
theorem diagonal_walk (b : BatchIx H i) (v : Lab parameter i)
    (X : Fin (B H i).R → A → Cell H i) (src : D → A) (l : D → List (Atom H i)) (d : D) :
    walk H i (diagonal H i X (src d)) (l d) =
      diagonal H i (fun r j => walk H i (X r (src j)) (l j)) d := by
  have ext (a b : Cell H i) (h : a.x = b.x) : a = b := by cases a; cases b; congr 1
  apply ext
  funext y
  obtain ⟨⟨⟨u,r,c⟩,t⟩,rfl⟩ := (grid H i).surjective y
  obtain ⟨g,s,z,rfl⟩ := AstraPivot.loc_surj (shape (reserve_eq H i)) t
  change (walk H i _ _).x (place H i u r c g s z) =
    (diagonal H i (fun r j => walk H i (X r (src j)) (l j)) d).x (place H i u r c g s z)
  rw [walk_words H i b v]
  unfold place atLoc
  rw [diagonal_at,diagonal_at]
  exact congrArg (fun w => born (NativeFieldZmod.wordValZ (Mod (parameter := parameter) i) w).val)
    (walk_words H i b v u r c g s (X r (src d)) (l d) z).symm

/-- Apply a different local table at each shift to the single combined
bank. Inputs are extracted from the current row, not supplied separately. -/
def gridTable (op : Fin (B H i).R → (A → Fiber H i) → D → Fiber H i)
    (X : A → Cell H i) (d : D) : Cell H i :=
  register H i (fun u r t => op r (fun a => deck H i u r X a t) d)

theorem diagonal_table [Fintype A] [Fintype D]
    (op : Fin (B H i).R → (A → Fiber H i) → D → Fiber H i)
    (X : Fin (B H i).R → A → Cell H i) (d : D) :
    gridTable H i op (diagonal H i X) d =
      diagonal H i (fun r => tableHandler H i (op r) (X r)) d := by
  unfold gridTable diagonal
  apply congrArg (register H i)
  funext u r t c
  change op r (fun a => deck H i u r (diagonal H i X) a t) d c = _
  rw [read_diagonal]
  exact (register_at H i (fun u s t => op r (fun a => deck H i u s (X r) a t) d) u r t c).symm

#print axioms diagonal_walk
#print axioms diagonal_table
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

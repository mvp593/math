/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDiagonal

namespace AdaptiveTape.StrokeMinor.GridRead33

open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFrame.Radices
open AdaptiveTape.NativeStrideGather AdaptiveTape.NativeFourier
open AdaptiveTape.InterchangeFrameExec AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.NativeAstraChart.Slab.Walk
open AdaptiveTape.NativeSite.AstraMint AdaptiveTape.NativeSite.AstraMint.ReadyMint
open AdaptiveTape.NativeAstraChart.Slab
open AdaptiveTape.NativeAstraChart.Slab.Wing.Masks
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

local instance prime33 : Fact (NativeFourier.Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

theorem register_code (Y : Column H i) :
    (register H i Y).code = residueBuffer (readGrid H i Y) := by
  rfl

theorem diagonal_code {A : Type}
    (X : Fin (B H i).R → A → Cell H i) (a : A) :
    (diagonal H i X a).code =
      residueBuffer (fun z => readGrid H i (fun u r => deck H i u r (X r) a) z) := by
  rfl

theorem diagonal_tableHandler_code {A D : Type} [Fintype A] [Fintype D]
    (op : Fin (B H i).R → (A → Fiber H i) → D → Fiber H i)
    (X : Fin (B H i).R → A → Cell H i) (d : D) :
    (diagonal H i (fun r => tableHandler H i (op r) (X r)) d).code =
      residueBuffer (fun z =>
        (op ((grid H i).symm z).1.2.1
          (fun α => deck H i ((grid H i).symm z).1.1 ((grid H i).symm z).1.2.1
            (X ((grid H i).symm z).1.2.1) α ((grid H i).symm z).2)
          d) ((grid H i).symm z).1.2.2) := by
  have key : residueBuffer (readGrid H i
        (fun u r => deck H i u r (tableHandler H i (op r) (X r)) d)) =
      residueBuffer (fun z =>
        (op ((grid H i).symm z).1.2.1
          (fun α => deck H i ((grid H i).symm z).1.1 ((grid H i).symm z).1.2.1
            (X ((grid H i).symm z).1.2.1) α ((grid H i).symm z).2)
          d) ((grid H i).symm z).1.2.2) := by
    congr 1
    funext z
    obtain ⟨⟨⟨u, r, c⟩, t⟩, rfl⟩ := (grid H i).surjective z
    show readGrid H i _ (grid H i ((u, r, c), t)) = _
    rw [readGrid, Equiv.symm_apply_apply]
    show (tableHandler H i (op r) (X r) d).atF
        (AdaptiveTape.NativeAstraChart.Slab.Wing.Mod i)
      (AdaptiveTape.NativeAstraChart.Slab.Wing.site (sub H i u r c) t)
      = op r (fun α => deck H i u r (X r) α t) d c
    unfold tableHandler
    exact register_at H i
      (fun u s t => op r (fun α => deck H i u s (X r) α t) d) u r t c
  exact (register_code H i _).trans key

theorem diagonal_tableHandler_code_apply {A D : Type} [Fintype A] [Fintype D]
    (op : Fin (B H i).R → (A → Fiber H i) → D → Fiber H i)
    (X : Fin (B H i).R → A → Cell H i) (d : D)
    (z : AdaptiveTape.NativeAstraChart.Slab.Col
      (AdaptiveTape.NativeAstraChart.Slab.Wing.Jb H i)) :
    ((diagonal H i (fun r => tableHandler H i (op r) (X r)) d).code)[z.val]? =
      some [born ((op ((grid H i).symm z).1.2.1
        (fun α => deck H i ((grid H i).symm z).1.1 ((grid H i).symm z).1.2.1
          (X ((grid H i).symm z).1.2.1) α ((grid H i).symm z).2)
        d) ((grid H i).symm z).1.2.2).val] := by
  rw [diagonal_tableHandler_code H i op X d]
  simp only [residueBuffer, List.getElem?_ofFn, z.isLt, ↓reduceDIte]

#print axioms register_code
#print axioms diagonal_code
#print axioms diagonal_tableHandler_code
#print axioms diagonal_tableHandler_code_apply

end
end AdaptiveTape.StrokeMinor.GridRead33
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesSlots

/-! Composition rule for the route/table boundary. It suffices to prove
agreement on each table of the script, at its actual prefix bank. The
handler stays opaque; this file does not implement or assume any specific
arithmetic algorithm. No premises about routes or register selection. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime
variable {A D : Type} {K : ℕ}
  (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i) (r : Fin (B H i).R)
  (h : Handler H i (Fiber H i))

abbrev Script (A D : Type) := StageScript.Program (Instr H i) (Fiber H i) A D

def Agrees (t : Script H i A D) (book : AstraPivot.Recipe.Books K t) (X : A → Cell H i) : Prop :=
  deck H i u r (record H i h t X).1 =
    AstraPivot.Recipe.walk (recipeAddress H i) t book (deck H i u r X)

def AtTables : {A D : Type} → (t : Script H i A D) → AstraPivot.Recipe.Books K t →
    (A → Cell H i) → Prop
  | _, _, @StageScript.Program.table _ _ _ _ _ _ op, book, X =>
    Agrees H i u r h (.table op) book X
  | _, _, @StageScript.Program.route _ _ _ _ _ _ _ _, _, _ => True
  | _, _, .seq t w, book, X => AtTables t book.1 X ∧ AtTables w book.2 (record H i h t X).1

include b v in
theorem lift (t : Script H i A D) (book : AstraPivot.Recipe.Books K t) (X : A → Cell H i)
    (tables : AtTables H i u r h t book X) : Agrees H i u r h t book X := by
  induction t with
  | table => exact tables
  | route src op => exact route_deck H i b u v r src op X book
  | seq t w ih ik =>
    exact (ik book.2 (record H i h t X).1 tables.2).trans
      (congrArg (AstraPivot.Recipe.walk (recipeAddress H i) w book.2) (ih book.1 X tables.1))

#print axioms lift
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesDeck

/-! Compose the routed rows in the original stage tree. The handler for
a table is left opaque; it is not invoked at a route and cannot insert
any actions into the trace. Sources are selected from actual prefix
banks, not a separate list indexed by the op occurrence. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] prime
variable {E A D : Type}

abbrev Handler (E : Type) := ∀ {A D : Type} [Fintype A] [Fintype D],
  ((A → E) → D → E) → (A → Cell H i) → D → Cell H i

def record (h : Handler H i E) : {A D : Type} → StageScript.Program (Instr H i) E A D →
    (A → Cell H i) → (D → Cell H i) × List (EntryRow H i)
  | _, _, @StageScript.Program.table _ _ _ _ fa fd op, X => (@h _ _ fa fd op X, [])
  | _, _, @StageScript.Program.route _ _ _ _ fa fd src op, X =>
      (route H i src op X, routeRows H i src op X)
  | _, _, .seq before after, X =>
      let a := record h before X
      let d := record h after a.1
      (d.1, a.2 ++ d.2)

theorem record_order (h : Handler H i E) (t : StageScript.Program (Instr H i) E A D) (X : A → Cell H i) :
    (record H i h t X).2.flatMap EntryRow.ops =
      AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) t := by
  induction t with
  | table => rfl
  | route src op => exact route_order H i src op X
  | seq t w ih ik =>
    exact List.flatMap_append.trans (congrArg₂ List.append (ih X) (ik (record H i h t X).1))

#print axioms record_order
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

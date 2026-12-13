/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeStrokeFeedBank
import AdaptiveNativeAstraFourierPlan

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFeed
open OAI.Computability.IntegerMultiplication Code Bits Strip
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512

/-- All physical parameters, including the Ready clock, vary within one machine. -/
def Injection := Σ cutoff : ℕ, Σ parameter : ℕ, Σ H : PLift (Ready cutoff parameter), Σ i : WidePacket cutoff,
  Cell H.down i × AstraPivot.Slot (Mod (parameter := parameter) i) (k parameter i) (m (Jb H.down i)) ×
    AstraPivot.Axis (Mod (parameter := parameter) i) (k parameter i) × ZMod (2 ^ f (Jb H.down i))

namespace Injection
variable (u : Injection)
abbrev parameter := u.2.1
abbrev H := u.2.2.1.down
abbrev i := u.2.2.2.1
abbrev x := u.2.2.2.2.1
abbrev src := u.2.2.2.2.2.1
abbrev ax := u.2.2.2.2.2.2.1
abbrev c := u.2.2.2.2.2.2.2
abbrev j := Jb u.H u.i
abbrev R := 2 * NativeAstraChart.mintWidth (m u.j) + 1
abbrev rows := segmentAt u.H u.i u.x
abbrev op : Atom u.H u.i := inject u.src u.ax u.c

theorem width (q : Fin (P u.j)) (z : Fin (T u.j)) : size (u.rows q z) ≤ u.R := by
  rw [size_word]; unfold rows segmentAt R
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (u.x.width _)) _

def dose : Dose Word where
  p := Mod (parameter := u.parameter) u.i
  k := k u.parameter u.i
  m := m u.j
  f := f u.j
  G := G u.j
  S := S u.j
  N := T u.j
  h := blockCap u.H u.i
  live := (blocks_pos u.j).2
  R := u.R
  source := u.src
  axis := u.ax
  coeff := -u.c
  x := u.rows ⟨0,(blocks_pos u.j).1⟩
  size_le := u.width _

theorem undo : u.dose.gate = u.op.undo := by
  change inject u.src u.ax (-u.c) = (inject u.src u.ax u.c).undo
  cases u.src <;> rfl

theorem result : (List.ofFn fun q => List.ofFn (u.rows q ∘ pullback u.dose.h u.dose.gate)).flatten =
    List.ofFn (advance u.H u.i u.x u.op).x := by
  have h : u.op.calls = [] := by unfold op inject; split <;> rfl
  have h₁ : advance u.H u.i u.x u.op = free u.H u.i u.op u.x := by rw [advance,h]
  rw [h₁]
  refine Eq.trans ?_ (flatten_segments u.H u.i (free u.H u.i u.op u.x))
  apply congrArg List.flatten; apply congrArg List.ofFn; funext q
  rw [segment_free,u.undo]; rfl

def input := (tally (P u.j),tally (T u.j),fields u.dose,u.x.code)

theorem execute : Fast R (fun u => P u.j * T u.j) input
    (fun u => (advance u.H u.i u.x u.op).code) :=
  bankRun (P := fun u : Injection => P u.j) (fun u => (blocks_pos u.j).1) dose
    (fun u => physicalArity u.H u.i) (fun u => u.x.x)
    (fun u => (advance u.H u.i u.x u.op).x) rows width
    (fun u => flatten_segments u.H u.i u.x) result

#print axioms result
#print axioms execute
end Injection
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

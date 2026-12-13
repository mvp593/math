/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeStrokeFleet
import AdaptiveNativeAstraTriPerm

namespace AdaptiveTape.NativeSite.AstraMint.StrokeNegate
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
set_option genSizeOf false
set_option genInjectivity false

/-- All physical parameters, both sign sides and the axis vary. -/
structure Negate where
  cutoff : ℕ
  parameter : ℕ
  H : Ready cutoff parameter
  i : WidePacket cutoff
  x : Cell H i
  right : Bool
  ax : AstraPivot.Axis (Mod (parameter := parameter) i) (k parameter i)

namespace Negate
variable (u : Negate)
abbrev j := Jb u.H u.i
abbrev R := 2 * NativeAstraChart.mintWidth (m u.j) + 1
abbrev rows := segmentAt u.H u.i u.x
abbrev op : Atom u.H u.i := signGate u.right u.ax
abbrev before := AdaptiveTape.NativeSite.AstraTri.pre u.right u.ax (f u.j) (m u.j) (G u.j)
abbrev afterCount := AdaptiveTape.NativeSite.AstraTri.post u.right u.ax (f u.j) (m u.j) (G u.j) (S u.j)

theorem width (q : Fin (P u.j)) (z : Fin (T u.j)) : size (u.rows q z) ≤ u.R := by
  rw [size_word]; unfold rows segmentAt R
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (u.x.width _)) _

private def bareOf (z : (Tally × Tally × Tally) × List Word) : Raw Word :=
  (z.1.1, z.1.2.1, z.1.2.2, z.2)
private def fieldsOf (z : Raw Word) : (Tally × Tally × Tally) × List Word :=
  ((z.1, z.2.1, z.2.2.1), z.2.2.2)

/-- The Tri sign job on one physical segment row. -/
def job (q : Fin (P u.j)) : AdaptiveTape.NativeSite.AstraTri.Job Word where
  p := Mod (parameter := u.parameter) u.i
  k := k u.parameter u.i
  f := f u.j
  m := m u.j
  G := G u.j
  S := S u.j
  N := T u.j
  R := u.R
  h := blockCap u.H u.i
  live := (blocks_pos u.j).2
  right := u.right
  axis := u.ax
  x := u.rows q
  size_le := u.width q

theorem undo : u.op.undo = u.op := by
  show (signGate u.right u.ax).undo = signGate u.right u.ax
  cases u.right <;> rfl

theorem result : (List.ofFn fun q => List.ofFn (u.rows q ∘ pullback (blockCap u.H u.i) u.op)).flatten =
    List.ofFn (advance u.H u.i u.x u.op).x := by
  have h : u.op.calls = [] := by unfold op signGate; split <;> rfl
  have h₁ : advance u.H u.i u.x u.op = free u.H u.i u.op u.x := by rw [advance, h]
  rw [h₁]
  refine Eq.trans ?_ (flatten_segments u.H u.i (free u.H u.i u.op u.x))
  apply congrArg List.flatten; apply congrArg List.ofFn; funext q
  rw [segment_free, u.undo]

/-- Only unary dimensions are additional tape fields. -/
def fields : Tally × Tally × Tally :=
  (tally u.before, tally (2 ^ f u.j), tally u.afterCount)

def input := (tally (P u.j), tally (T u.j), u.fields, u.x.code)

theorem execute : Fast (fun u : Negate => u.R) (fun u => P u.j * T u.j) input
    (fun u => (advance u.H u.i u.x u.op).code) := by
  have step : Fast (fun j : Across (fun u : Negate => P u.j) => j.1.R)
      (fun j : Across (fun u : Negate => P u.j) => T j.1.j)
      (fun j => (j.1.fields, List.ofFn (j.1.rows j.2)))
      (fun j => List.ofFn (j.1.rows j.2 ∘ pullback (blockCap j.1.H j.1.i) j.1.op)) := by
    have h := AdaptiveTape.NativeSite.AstraTri.Job.whole.on
      (fun j : Across (fun u : Negate => P u.j) => j.1.job j.2)
    have hf : Fits (fun j : Across (fun u : Negate => P u.j) => (j.1.job j.2).R)
        (fun j : Across (fun u : Negate => P u.j) => (j.1.job j.2).N)
        (fun j => (j.1.fields, List.ofFn (j.1.rows j.2))) :=
      h.start.easy (show Easy fieldsOf by unfold fieldsOf; fun_prop)
    exact ((Fast.easy hf (show Easy bareOf by unfold bareOf; fun_prop)).thenDo h).eq
      (fun j => rfl)
  exact StrokeFleet.applyBlocks (R := fun u : Negate => u.R)
    (fun u => (blocks_pos u.j).1) (fun u => (blocks_pos u.j).2) (fun u => u.fields)
    (fun u => u.x.x) (fun u => (advance u.H u.i u.x u.op).x)
    (fun u => u.rows) (fun u q => u.rows q ∘ pullback (blockCap u.H u.i) u.op)
    (fun u => flatten_segments u.H u.i u.x) (fun u => u.result) step

#print axioms result
#print axioms execute
end Negate
end
end AdaptiveTape.NativeSite.AstraMint.StrokeNegate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

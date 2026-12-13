/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeStrokeRightBank
import AdaptiveNativeAstraFourierPlan

namespace AdaptiveTape.NativeSite.AstraMint.StrokeAdvanceRight
open OAI.Computability.IntegerMultiplication Code Bits Strip
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512

/-- Right analogue of `StrokeFeed.Injection`: all cutoff, parameter, Ready
clock, packet, cell, digit index, axis and coefficient vary.  The right
scalar post gate is `StrokePostRight.gateRight`, inverse by negating the
coefficient. -/
def InjectionR := Σ cutoff : ℕ, Σ parameter : ℕ, Σ H : PLift (Ready cutoff parameter),
  Σ i : WidePacket cutoff,
  Cell H.down i × Fin (m (Jb H.down i)) ×
    AstraPivot.Axis (Mod (parameter := parameter) i) (k parameter i) ×
    ZMod (2 ^ f (Jb H.down i))

namespace InjectionR
open AdaptiveTape.NativeSite.AstraMint.StrokePostRight
open AdaptiveTape.NativeSite.AstraMint.StrokePostRun
variable (u : InjectionR)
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
def op : Atom u.H u.i := gateRight (f := f u.j) u.src u.ax u.c

theorem width (q : Fin (P u.j)) (z : Fin (T u.j)) : size (u.rows q z) ≤ u.R := by
  rw [size_word]; unfold rows segmentAt R
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (u.x.width _)) _

/-- The right-post record for this injection, with negated coefficient. -/
def rec : PostRight Word where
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
  src := u.src
  axis := u.ax
  coeff := -u.c
  x := u.rows ⟨0, (blocks_pos u.j).1⟩
  size_le := u.width _

/-- Inverse of the right post gate is coefficient negation:
`(gateRight j a c).undo = gateRight j a (-c)`. -/
private theorem undo_generic {p k m f : ℕ} (s : Fin m) (a : AstraPivot.Axis p k)
    (b : ZMod (2^f)) : gateRight (f := f) s a (-b) = (gateRight (f := f) s a b).undo := by
  apply congrArg (AstraPivot.Gate.post s)
  apply AddMonoidHom.ext
  intro z
  change (-b * z.2) • AstraPivot.spike (R := ZMod (2^f)) a =
    -((b * z.2) • AstraPivot.spike (R := ZMod (2^f)) a)
  rw [neg_mul, neg_smul]

theorem undo : u.rec.gate = u.op.undo := undo_generic (f := f u.j) u.src u.ax u.c

theorem result : (List.ofFn fun q => List.ofFn (u.rows q ∘ pullback u.rec.h u.rec.gate)).flatten =
    List.ofFn (advance u.H u.i u.x u.op).x := by
  have h : u.op.calls = [] := rfl
  have h₁ : advance u.H u.i u.x u.op = free u.H u.i u.op u.x := by rw [advance, h]
  rw [h₁]
  refine Eq.trans ?_ (flatten_segments u.H u.i (free u.H u.i u.op u.x))
  apply congrArg List.flatten; apply congrArg List.ofFn; funext q
  rw [segment_free, u.undo]; rfl

def input := (tally (P u.j), tally (T u.j),
  AdaptiveTape.NativeSite.AstraMint.StrokePostRightBank.fields u.rec, u.x.code)

/-- Consume `StrokeRightBank.bankRun` on the actual `Slice.advance`:
Fast execution of the right scalar post on the physical cell. -/
theorem execute : Fast R (fun u => P u.j * T u.j) input
    (fun u => (advance u.H u.i u.x u.op).code) :=
  AdaptiveTape.NativeSite.AstraMint.StrokePostRightBank.bankRun
    (P := fun u : InjectionR => P u.j) (fun u => (blocks_pos u.j).1) rec
    (fun u => physicalArity u.H u.i) (fun u => u.x.x)
    (fun u => (advance u.H u.i u.x u.op).x) rows width
    (fun u => flatten_segments u.H u.i u.x) result

#print axioms undo
#print axioms result
#print axioms execute
end InjectionR
end
end AdaptiveTape.NativeSite.AstraMint.StrokeAdvanceRight
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

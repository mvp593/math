/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI
import AdaptiveNativeLabelNormalize
import AdaptiveNativeTermZero
import OAI.Computability.NearSquareRoot.BoundedProductRight

set_option autoImplicit false

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeFieldScan NativeLiveFieldStep NativeFieldZmod
open NativePairLoop.Path (zeroLike)

noncomputable section

/-- The spectator parked through both passes: `(p, half, fz, pz)`. -/
def park (a : Data) := (a.p, a.half, a.fz, a.pz)

/-- Rearrangement of the wire tuple `w = (p, half, px, cube, pz, fz)` into
`(park, first)`. -/
def prepFun (w : Word × Word × Buffer × Buffer × Buffer × Buffer) :=
  ((w.1, w.2.1, w.2.2.2.2.2, w.2.2.2.2.1),
    (w.1, [true, true], zeroLike w.2.2.1, w.2.2.1, w.2.2.2.1))

theorem prepFun_easy : Easy prepFun := by
  have hpx : Easy (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
      w.2.2.1) := Easy.snd.sndCompose.fstCompose
  have hcube : Easy (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
      w.2.2.2.1) := Easy.snd.sndCompose.sndCompose.fstCompose
  have hpz : Easy (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
      w.2.2.2.2.1) := Easy.snd.sndCompose.sndCompose.sndCompose.fstCompose
  have hfz : Easy (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
      w.2.2.2.2.2) := Easy.snd.sndCompose.sndCompose.sndCompose.sndCompose
  have hzero : Easy (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
      zeroLike w.2.2.1) :=
    hpx.compose AdaptiveTape.NativePairLoop.Path.zeroLike_easy
  exact (Easy.fst.pair (Easy.snd.fstCompose.pair (hfz.pair hpz))).pair
    (Easy.fst.pair ((Easy.const [true, true]).pair (hzero.pair (hpx.pair hcube))))

/-- Reassembly of the second pass input from `(park, middle)`. -/
def reasmFun (q : (Word × Word × Buffer × Buffer) × Buffer) :=
  (q.1, (q.1.1, q.1.2.1, q.1.2.2.1, q.2, q.1.2.2.2))

theorem reasmFun_easy : Easy reasmFun := by
  have h1 : Easy (fun q : (Word × Word × Buffer × Buffer) × Buffer => q.1.1) :=
    Easy.fst.fstCompose
  have h2 : Easy (fun q : (Word × Word × Buffer × Buffer) × Buffer => q.1.2.1) :=
    Easy.fst.sndCompose.fstCompose
  have h3 : Easy (fun q : (Word × Word × Buffer × Buffer) × Buffer => q.1.2.2.1) :=
    Easy.fst.sndCompose.sndCompose.fstCompose
  have h5 : Easy (fun q : (Word × Word × Buffer × Buffer) × Buffer => q.1.2.2.2) :=
    Easy.fst.sndCompose.sndCompose.sndCompose
  exact Easy.fst.pair (h1.pair (h2.pair (h3.pair (Easy.snd.pair h5))))

/-- Drop the parked spectator and normalize the result buffer. -/
def normFun (q : (Word × Word × Buffer × Buffer) × Buffer) : Buffer :=
  normalize q.2

theorem normFun_easy : Easy normFun :=
  Easy.snd.compose AdaptiveTape.NativeLabelWire.normalize_easy

/-- **Route from the two passes.** Given uniform priced tasks for the first
pass (`first → middle`) and the second pass (`second → result`) on all
`Data`, both at clock `cost d` (time and space), and the size bounds
`size wire`, `size (p,half,fz,pz,middle)`, `size result ≤ 500 * cost d`
(for `2 ≤ d`), the normalization of the result is a bounded task from the
wire, again at clock `cost d`.  The spectator `(p, half, fz, pz)` is parked
through both passes via `BoundedTask.right`; the rearrangements and the
final normalization are `Easy` (linear), and all linear charges are absorbed
by `BoundedTask.bound` at the size bounds. -/
theorem run_of_passes {d : ℕ} (hd : 2 ≤ d)
    (h1 : BoundedTask (fun a : Data => a.cost d) (fun a : Data => a.cost d)
      (fun a => send a.first) (fun a => send a.middle))
    (h2 : BoundedTask (fun a : Data => a.cost d) (fun a : Data => a.cost d)
      (fun a => send a.second) (fun a => send a.result))
    (hsizes : ∀ a : Data, size a.wire ≤ 500 * a.cost d ∧
      size (a.p, a.half, a.fz, a.pz, a.middle) ≤ 500 * a.cost d ∧
      size a.result ≤ 500 * a.cost d) :
    BoundedTask (fun a : Data => a.cost d) (fun a : Data => a.cost d)
      (fun a => send a.wire) (fun a => send (normalize a.result)) := by
  -- Step 0: rearrange the wire into `(park, first)` (Easy, on the wire).
  have hprep0 : BoundedTask (fun w : Word × Word × Buffer × Buffer × Buffer × Buffer =>
        size w)
      (fun w => (send w).count + size w) send (fun w => send (prepFun w)) :=
    BoundedTask.of_time prepFun_easy
  have hprep := (hprep0.on (fun a : Data => a.wire)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 1: first pass with the spectator parked on the left via `right`.
  have hpass1 := h1.right (fun a : Data => send a.park)
  have stage1 := hprep.compose hpass1
  -- Step 2: reassemble `(park, second)` from `(park, middle)` (Easy).
  have hreasm0 : BoundedTask
      (fun q : (Word × Word × Buffer × Buffer) × Buffer => size q)
      (fun q => (send q).count + size q) send (fun q => send (reasmFun q)) :=
    BoundedTask.of_time reasmFun_easy
  have hreasm := ((hreasm0.on (fun a : Data => (a.park, a.middle))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  have stage2 := stage1.compose hreasm
  -- Step 3: second pass with the spectator parked again via `right`.
  have hpass2 := h2.right (fun a : Data => send a.park)
  have stage3 := stage2.compose hpass2
  -- Step 4: drop the spectator and normalize (Easy).
  have hnorm0 : BoundedTask
      (fun q : (Word × Word × Buffer × Buffer) × Buffer => size q)
      (fun q => (send q).count + size q) send (fun q => send (normFun q)) :=
    BoundedTask.of_time normFun_easy
  have hnorm := ((hnorm0.on (fun a : Data => (a.park, a.result))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  have hall := stage3.compose hnorm
  -- Reprice every linear charge into the common clock `cost d`.
  refine hall.bound 10000 10000 ?_ ?_
  · intro a
    have hw := (hsizes a).1
    have hm := (hsizes a).2.1
    have hr := (hsizes a).2.2
    have hpark : size a.park ≤ 500 * a.cost d := by
      simp only [park, wire, size_prod] at hw ⊢
      omega
    have hmid : size (a.park, a.middle) ≤ 500 * a.cost d := by
      simp only [park, size_prod] at hm ⊢
      omega
    have hpres : size (a.park, a.result) ≤ 1000 * a.cost d := by
      have hw' := (hsizes a).1
      simp only [park, wire, size_prod] at hw' ⊢
      omega
    have e1 : (send a.wire).count = size a.wire := rfl
    have e2 : (send (a.park, a.middle)).count = size (a.park, a.middle) := rfl
    have e3 : (send (a.park, a.result)).count = size (a.park, a.result) := rfl
    have e4 : (send a.park).count = size a.park := rfl
    rw [e4]
    omega
  · intro a
    have hw := (hsizes a).1
    have hm := (hsizes a).2.1
    have hr := (hsizes a).2.2
    have hpark : size a.park ≤ 500 * a.cost d := by
      simp only [park, wire, size_prod] at hw ⊢
      omega
    have hmid : size (a.park, a.middle) ≤ 500 * a.cost d := by
      simp only [park, size_prod] at hm ⊢
      omega
    have hpres : size (a.park, a.result) ≤ 1000 * a.cost d := by
      have hw' := (hsizes a).1
      simp only [park, wire, size_prod] at hw' ⊢
      omega
    have e1 : (send a.wire).count = size a.wire := rfl
    have e2 : (send (a.park, a.middle)).count = size (a.park, a.middle) := rfl
    have e3 : (send (a.park, a.result)).count = size (a.park, a.result) := rfl
    have e4 : (send a.park).count = size a.park := rfl
    rw [e4]
    omega

#print axioms run_of_passes

end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

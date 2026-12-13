/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeClockDrive
import AdaptiveNativeStrokeSeriesChain
import AdaptiveNativeStrokeBankJob
import AdaptiveNativeStrokeFunctionOrder

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits Filter
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab NativeAstraChart.Slab.Wing
open NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice
open ReadyMint StrokeSchedule StrokeLocalKeys StrokeMinor.FunctionOrder
noncomputable section
set_option maxHeartbeats 770000
set_option synthInstance.maxSize 512
attribute [local instance] AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice.prime

abbrev driveJob {c t : ℕ} (h : Ready c t) (i : WidePacket c) : BankJob := ⟨c,t,⟨h⟩,i⟩
local notation "atPacket" => driveJob

variable {A D : BankJob → Type} [∀ u, Fintype (A u)] [∀ u, Fintype (D u)]

abbrev signal (u : BankJob) (a : Type) := Fin (B u.H u.i).R → a → Cell u.H u.i

def readRows (u : BankJob) {a : Type} (l : List a) (x : u.signal a) :=
  l.map fun d => (diagonal u.H u.i x d).code

def routed (u : BankJob) {a d : Type} (s : d → a) (f : d → u.op) (x : u.signal a) : u.signal d :=
  fun r y => walk u.H u.i (x r (s y)) (u.script (f y))

def routeCount (u : BankJob) {a d : Type} [Fintype a] [Fintype d] (s : d → a) (f : d → u.op) :=
  (scheduleBy u.script (instrRoute u.H u.i s f)).length

def canOrder (ys : ∀ u, List (D u)) (tag : ∀ u, D u → Tally) (f : ∀ u, D u → u.op) :=
  ∃ q, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
    NativeAstraChart.Pass (budget t q) h.clock.radices.context (fun i =>
      let u := atPacket h i
      (ys u).map fun d => (tag u d,(u.script (f u d)).map (issue h (key h) i)))

/-- One rank-directed drive after any previous series. The live row order is
both the source of the ranks and the physical order read by the selector. -/
theorem orderDrive (xs : ∀ u, List (A u)) (hx : ∀ u, (xs u).Perm Finset.univ.toList)
    (ys : ∀ u, List (D u)) (hy : ∀ u, (ys u).Perm Finset.univ.toList)
    (len : Dom R (fun u => (ys u).length)) (s : ∀ u, D u → A u) (f : ∀ u, D u → u.op)
    (pass : canOrder ys (fun u d => tally ((posEquiv (hx u)).symm (s u d)).val) f) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (b : ∀ j, BatchIx H (i j)) (v : ∀ j, Lab t (i j))
    (X : ∀ j, (atPacket H (i j)).signal (A (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (readRows (atPacket H (i j)) (xs (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => let u := atPacket H (i j)
      (u.readRows (ys u) (u.routed (s u) (f u) (X j)),H.clock.radices.context (i j),carry j))
      (fun j => let u : BankJob := atPacket H (i j); n j + routeCount u (s u) (f u)) := by
  obtain ⟨q,hq⟩ := pass
  obtain ⟨d,K,hK⟩ := len
  obtain ⟨e,he⟩ := clockDrive
  refine ⟨d+q+e,?_⟩
  filter_upwards [hq] with t ht
  filter_upwards [ht] with c hc
  intro H J C V _ _ i b v X input carry n g prev
  let w := fun j => atPacket H (i j)
  refine (prev.promote (Nat.le_add_right g _)).seq ?_
  refine Series.promote (e := d+(q+g)+e) ?_ (by omega)
  refine he H i (A := fun j => A (w j)) (D := fun j => D (w j)) b v
    (fun j => ys (w j)) (fun j => hy (w j)) X (fun j => s (w j)) (fun j => f (w j))
    (fun j => (H.clock.radices.context (i j),carry j)) _ (K := K)
    (n := fun j => (xs (w j)).length) (fun j => (posEquiv (hx (w j))).symm)
    (fun j => hK (w j)) ?_ ?_
  · exact BoundedTask.on (hc H) i
  · refine prev.nextInput.eq ?_
    intro j
    let y := fun a => (diagonal H (i j) (X j) a).code
    have eq : (xs (w j)).map y = List.ofFn (y ∘ (xs (w j)).get) := by
      rw [← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun rows => (H.clock.radices.context (i j),rows,H.clock.radices.context (i j),carry j)) eq

#print axioms orderDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

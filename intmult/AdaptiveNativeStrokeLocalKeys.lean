/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeHeader
import AdaptiveNativeStrokeSignRequest
import AdaptiveNativeStrokeFeedRequest

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Sign := Tally × Tally × Tally × Tally × Tally
abbrev Scalar := Tally × Tally × StrokeFeed.Fields
abbrev Ax (parameter : ℕ) (i : WidePacket cutoff) :=
  AstraPivot.Axis (Mod (parameter := parameter) i) (k parameter i)
abbrev Src := AstraPivot.Slot (Mod (parameter := parameter) i) (k parameter i) (m (Jb H i))
abbrev Value := ZMod (2 ^ f (Jb H i))

def emptyCell : Cell H i := ⟨fun _ => [],fun _ => Nat.zero_le _⟩

def sign (b : Bool) (a : Ax parameter i) : Sign :=
  let u : StrokeNegate.Negate := ⟨cutoff,parameter,H,i,emptyCell H i,b,a⟩
  (tally (P (Jb H i)),tally (T (Jb H i)),u.fields)

def feed (s : Src H i) (a : Ax parameter i) (c : Value H i) : Scalar :=
  let u : StrokeFeed.Injection := ⟨cutoff,parameter,⟨H⟩,i,emptyCell H i,s,a,c⟩
  (tally (P (Jb H i)),tally (T (Jb H i)),StrokeFeed.fields u.dose)

/-- The empty cell in each header can be erased definitionally: the
controls contain just dimension tallies, a locator and a coefficient. -/
theorem signPass :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j)) (b : J → Bool)
      (a : ∀ j, Ax parameter (w j)),
      Pass (fun j => budget parameter d (w j))
        (fun j => (sign H (w j) (b j) (a j),(x j).code))
        (fun j => (Slice.free H (w j) (signGate (b j) (a j)) (x j)).code) := by
  obtain ⟨d,hd⟩ := StrokeSignRequest.signRequest
  refine ⟨d,?_⟩
  intro cutoff parameter H J w x b a
  have run := hd H w x b a
  unfold StrokeNegate.Negate.input at run
  refine run.header.eq ?_
  intro j
  cases h : b j <;> rfl

theorem feedPass :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j))
      (s : ∀ j, Src H (w j)) (a : ∀ j, Ax parameter (w j)) (c : ∀ j, Value H (w j)),
      Pass (fun j => budget parameter d (w j))
        (fun j => (feed H (w j) (s j) (a j) (c j),(x j).code))
        (fun j => (Slice.free H (w j) (inject (s j) (a j) (c j)) (x j)).code) := by
  obtain ⟨d,hd⟩ := StrokeFeed.feedRequest
  refine ⟨d,?_⟩
  intro cutoff parameter H J w x s a c
  have run := hd H w x s a c
  unfold StrokeFeed.Injection.input at run
  refine run.header.eq ?_
  intro j
  cases h : s j <;> rfl

#print axioms signPass
#print axioms feedPass
end
end AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

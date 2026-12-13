/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideGather
import AdaptiveNativePowPrice
import AdaptiveNativeLinearMulJoin

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeStrideAssemblyPrice

open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_tally
  linearTallyMul_bounded_ex linearTallyMul_length linearTallyMul_eq_tallyMul
  linearTallyMulTime linearTallyMulTime_le)
open AdaptiveTape.NativePowPrice (pow2TallyOf pow2TallyOf_task pow2TallyOf_eq_tallyPow
  pow2TallyOf_size pow2TallyOf_length pow2Time_le pow2Time)
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot

/-! Explicit clocks for the power, multiplication and room leaves of the stride assembly. -/
/-!## §1. Tracked pairing (explicit clocks) -/

theorem boundedTask_pair_explicit {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
    {f : X → Y} {g : X → Z} {tf rf tg rg : X → ℕ}
    (hf : BoundedTask tf rf send (fun x => send (f x)))
    (hg : BoundedTask tg rg send (fun x => send (g x))) :
    BoundedTask
      (fun x => size x + tf x + (size (f x) + size x) + tg x + (size (g x) + size (f x)))
      (fun x => max (max (max (max (2 * size x) (rf x + size x)) (size (f x) + size x))
        (rg x + size (f x))) (size (g x) + size (f x)))
      send (fun x => send ((f x, g x))) := by
  have hclone : BoundedTask (fun x : X => size x) (fun x : X => 2 * size x)
      send (fun x => send ((x, x))) := by
    have h := BoundedTask.of_time (Easy.clone (X := X))
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => rfl)
    have hsz : size x = (send x).count := rfl
    omega
  have hleft : BoundedTask (fun x : X => tf x) (fun x : X => rf x + size x)
      (fun x => send ((x, x))) (fun x => send ((f x, x))) := by
    have h := hf.left (fun x : X => send x)
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => ?_)
    · have hsz : size x = (send x).count := rfl
      omega
    · simp only [send_prod]
  have hswap1 : BoundedTask (fun x : X => size (f x) + size x)
      (fun x : X => size (f x) + size x)
      (fun x => send ((f x, x))) (fun x => send ((x, f x))) := by
    have h := BoundedTask.swap (fun x : X => send (f x)) (fun x : X => send x)
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (fun x => ?_)
    · simp [send_prod]
    · simp [send_prod]
  have hcomp2 : BoundedTask (fun x : X => tg x) (fun x : X => rg x + size (f x))
      (fun x => send ((x, f x))) (fun x => send ((g x, f x))) := by
    have h := hg.left (fun x : X => send (f x))
    refine h.conform (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun _ => ?_)
    · have hsz : size (f x) = (send (f x)).count := rfl
      omega
    · simp only [send_prod]
  have hswap2 : BoundedTask (fun x : X => size (g x) + size (f x))
      (fun x : X => size (g x) + size (f x))
      (fun x => send ((g x, f x))) (fun x => send ((f x, g x))) := by
    have h := BoundedTask.swap (fun x : X => send (g x)) (fun x : X => send (f x))
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (fun x => ?_)
    · simp [send_prod]
    · simp [send_prod]
  have hcomp := ((hclone.compose hleft).compose hswap1).compose hcomp2
  have hcomp2' := hcomp.compose hswap2
  refine hcomp2'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_)
  simp [send_prod]

/-- Pairing mono'd to the sum form used in §4. -/
theorem boundedTask_pair_bounded {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
    {f : X → Y} {g : X → Z} {tf rf tg rg : X → ℕ}
    (hf : BoundedTask tf rf send (fun x => send (f x)))
    (hg : BoundedTask tg rg send (fun x => send (g x))) :
    BoundedTask
      (fun x => 8 * (size x + size (f x) + size (g x) + 1) +
        2 * tf x + 2 * tg x + 2 * rf x + 2 * rg x)
      (fun x => 8 * (size x + size (f x) + size (g x) + 1) +
        2 * tf x + 2 * tg x + 2 * rf x + 2 * rg x)
      send (fun x => send ((f x, g x))) := by
  refine (boundedTask_pair_explicit hf hg).mono (fun x => ?_) (fun x => ?_) <;> beta_reduce <;> omega

/-!## §2. Named leaf clocks -/

theorem powLeaf_bounded :
    BoundedTask pow2Time (fun s => (send s).count + pow2Time s) send
        (fun k : Tally => send (tallyPow k)) :=
  (BoundedTask.of_time pow2TallyOf_task).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun k => by rw [pow2TallyOf_eq_tallyPow])

theorem powLeaf_time_le (k : Tally) :
    pow2Time k ≤ 24 * (size (tallyPow k) + size k + 1) := by
  rw [← pow2TallyOf_eq_tallyPow]; exact pow2Time_le k

theorem powLeaf_space_le (k : Tally) :
    (send k).count + pow2Time k ≤ 25 * (size (tallyPow k) + size k + 1) := by
  rw [← pow2TallyOf_eq_tallyPow]
  exact AdaptiveTape.NativePowPrice.pow2TallyOf_linear_bounded.2.2 k

theorem mulLeaf_bounded_ex :
    ∃ t r, BoundedTask t r send
        (fun p : Tally × Tally => send (linearTallyMul p)) ∧
      (∀ p, t p ≤ 20 * (size p + size (linearTallyMul p) + 1)) ∧
      (∀ p, r p ≤ 20 * (size p + size (linearTallyMul p) + 1)) :=
  AdaptiveTape.NativeLinearMulJoin.linearTallyMul_bounded_ex

theorem linearMulLeaf_bounded :
    BoundedTask AdaptiveTape.NativeLinearMul.linearMulTime
      (fun p => (send p).count + AdaptiveTape.NativeLinearMul.linearMulTime p)
      send (fun p => send (AdaptiveTape.NativeLinearMul.linearMulTally p)) :=
  AdaptiveTape.NativeLinearMul.linearMulTally_bounded

theorem linearMulLeaf_time_le (p : Tally × Tally) :
    AdaptiveTape.NativeLinearMul.linearMulTime p ≤
      16 * (size p + size (AdaptiveTape.NativeLinearMul.linearMulTally p) + 1) :=
  AdaptiveTape.NativeLinearMul.linearMulTime_le p

/-!## §3. `roomTally` re-run with the linear step (explicit fold bound) -/

def roomStepTime (p : Tally × Tally) : ℕ := size p + linearTallyMulTime p

theorem roomStep_time_le (p : Tally × Tally) :
    roomStepTime p ≤ 17 * (size p + size (linearTallyMul p) + 1) := by
  have h := linearTallyMulTime_le p
  unfold roomStepTime
  omega

theorem roomTally_cons_length (t : Tally) (ts : List Tally) :
    (roomTally (t :: ts)).length = t.length * (roomTally ts).length := by
  rw [roomTally_length, roomTally_length]
  simp

theorem roomTally_linear_task :
    Task (fun s : List Tally =>
        Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) s +
          (size s + (send (tally 1)).count))
      send (fun s => send (roomTally s)) := by
  have hstepTask : Computes roomStepTime (fun p : Tally × Tally => tallyMul p) := by
    have hswap : Computes size (fun p : Tally × Tally => (p.2, p.1)) :=
      Easy.exchange
    have hcomp := AdaptiveTape.NativeLinearMul.linearMulTally_computes.comp hswap
    refine hcomp.conform (fun p => rfl) (fun p => rfl) (fun p => ?_)
    show send ((AdaptiveTape.NativeLinearMul.linearMulTally ∘ (fun p : Tally × Tally => (p.2, p.1))) p) =
      send (tallyMul p)
    exact congrArg send (linearTallyMul_eq_tallyMul p).symm
  let ans (l : List Tally) (_ : Unit) := send (roomTally l)
  let side (_ : Unit) := send (tally 1)
  let D (_ : List Tally) (_ : Unit) := True
  have hstep : Task (fun i : {s : Tally × List Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
        roomStepTime (i.val.1, roomTally i.val.2.1))
      (fun i => .fork (send i.val.1) (ans i.val.2.1 i.val.2.2))
      (fun i => ans (i.val.1 :: i.val.2.1) i.val.2.2) := by
    have h := hstepTask.on (fun i : {s : Tally × List Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
      (i.val.1, roomTally i.val.2.1))
    refine h.conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
    obtain ⟨⟨t, ts, _⟩, _⟩ := i
    simp [ans, roomTally]
  have hfold := Task.foldRight (p := fun _ : Unit => (send : Tally → Tree)) (f := ans)
    (seed := side) (b := fun _ : Unit => 0)
    (a := fun t ts _ => roomStepTime (t, roomTally ts)) (D := D)
    (fun _ _ _ _ => trivial) Task.self hstep
  have h := hfold.on (fun s : List Tally => (⟨(s, ()), trivial⟩ : {s : List Tally × Unit // D s.1 s.2}))
  have h' : Task (fun s : List Tally => 0 +
      Task.foldCost (fun x l => roomStepTime (x, roomTally l) + (send x).count) s)
      (fun s => .fork (send s) (send (tally 1)))
      (fun s => send (roomTally s)) := by
    refine h.conform (fun _ => rfl) (fun s => ?_) (fun _ => rfl)
    simp [Task.forest_send, side]
  have hsupply := Task.supply (send (tally 1)) (fun s : List Tally => send s)
  have hexch := Task.exchange (fun _ : List Tally => send (tally 1)) (fun s : List Tally => send s)
  have hcomp := (hsupply.compose hexch).compose h'
  refine hcomp.mono (fun s => ?_)
  have hsz : (send s).count = size s := rfl
  have hseed : (send (tally 1)).count = 3 := by decide
  simp only [hsz, hseed]
  omega

/-- **Fold bound for the linearised room step**, under `2 ≤ t.length`
for every factor (the admissible-shape hypothesis).  Induction:
`size (roomTally (t::ts)) = 2·t.len·(roomTally ts).len + 1 ≥
2·size (roomTally ts) − 1` since `t.len ≥ 2`, absorbing the IH. -/
theorem roomTally_length_pos (l : List Tally) (hl : ∀ t ∈ l, 2 ≤ t.length) :
    1 ≤ (roomTally l).length := by
  induction l with
  | nil => simp [roomTally]
  | cons x xs ih2 =>
    have hx : 2 ≤ x.length := hl x (by simp)
    have hxs : ∀ t ∈ xs, 2 ≤ t.length := fun t ht => hl t (by simp [ht])
    have hpos := ih2 hxs
    rw [roomTally_cons_length]
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (Nat.ne_of_gt hpos))

theorem roomFoldCost_le (s : List Tally) (hs : ∀ t ∈ s, 2 ≤ t.length) :
    Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) s ≤
      400 * (size s + size (roomTally s) + 1) := by
  induction s with
  | nil =>
    have h1 : size (tally 1 : Tally) = 3 := by rw [size_tally]; simp
    show Task.foldCost _ ([] : List Tally) ≤ _
    simp only [Task.foldCost, roomTally, h1]
    simp
  | cons t ts ih =>
    have ht : 2 ≤ t.length := hs t (by simp)
    have hts : ∀ x ∈ ts, 2 ≤ x.length := fun x hx => hs x (by simp [hx])
    specialize ih hts
    have hstep : Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count)
        (t :: ts) =
        roomStepTime (t, roomTally ts) + (send t).count + 1 +
          Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) ts := rfl
    have hlen := roomTally_cons_length t ts
    have hszcons : size (roomTally (t :: ts)) = 2 * (t.length * (roomTally ts).length) + 1 := by
      rw [size_tally, hlen]
    have hszts : size (roomTally ts) = 2 * (roomTally ts).length + 1 := size_tally _
    have haccpos : 1 ≤ (roomTally ts).length := roomTally_length_pos ts hts
    have hstepb := roomStep_time_le (t, roomTally ts)
    have hmulsz : size (linearTallyMul (t, roomTally ts)) =
        size (roomTally (t :: ts)) := by
      have e : linearTallyMul (t, roomTally ts) = roomTally (t :: ts) :=
        linearTallyMul_eq_tallyMul _
      rw [e]
    rw [hmulsz] at hstepb
    have hpair : size (t, roomTally ts) = size t + size (roomTally ts) + 1 := size_prod _
    have hcount : (send t).count = size t := rfl
    have hcons : size (t :: ts) = size t + size ts + 1 := size_cons t ts
    have ht2 : size t = 2 * t.length + 1 := size_tally t
    have hge : 2 * (roomTally ts).length ≤ t.length * (roomTally ts).length :=
      Nat.mul_le_mul_right _ ht
    have htsize : size ts ≤ size (t :: ts) := by rw [hcons]; omega
    have hroomts : size (roomTally ts) ≤ size (roomTally (t :: ts)) := by
      rw [hszcons, hszts]; omega
    have hpairle : size (t, roomTally ts) ≤ size (t :: ts) + size (roomTally (t :: ts)) := by
      rw [hpair, hcons]; omega
    have hstepb2 : roomStepTime (t, roomTally ts) ≤
        17 * (size (t :: ts) + 2 * size (roomTally (t :: ts)) + 1) := by
      have hh := roomStep_time_le (t, roomTally ts)
      rw [hmulsz] at hh
      omega
    have hroom2 : 2 * size (roomTally ts) ≤ size (roomTally (t :: ts)) + 1 := by
      rw [hszcons, hszts]; omega
    rw [hstep]
    omega

/-- **Room leaf with explicit clock** (≤ 435·(in+out+1)), under the
shape hypothesis. -/
theorem roomTally_linear_bounded :
    ∃ t r, BoundedTask t r send (fun s : List Tally => send (roomTally s)) ∧
      (∀ s, (∀ t ∈ s, 2 ≤ t.length) → t s ≤ 430 * (size s + size (roomTally s) + 1)) ∧
      (∀ s, (∀ t ∈ s, 2 ≤ t.length) → r s ≤ 435 * (size s + size (roomTally s) + 1)) := by
  refine ⟨fun s => Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) s +
        (size s + (send (tally 1)).count),
    fun s => size s + (Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) s +
        (size s + (send (tally 1)).count)),
    BoundedTask.of_time roomTally_linear_task, fun s hs => ?_, fun s hs => ?_⟩
  · have h := roomFoldCost_le s hs
    have hseed : (send (tally 1)).count = 3 := by decide
    rw [hseed]
    have hpos : 0 < size s := size_pos s
    have hpos2 : 0 < size (roomTally s) := size_pos _
    dsimp only
    omega
  · have h := roomFoldCost_le s hs
    have hseed : (send (tally 1)).count = 3 := by decide
    rw [hseed]
    have hpos : 0 < size s := size_pos s
    have hpos2 : 0 < size (roomTally s) := size_pos _
    dsimp only
    omega

/-- Space form of the room leaf bound. -/
theorem roomTally_linear_space_le (s : List Tally) (hs : ∀ t ∈ s, 2 ≤ t.length) :
    size s + (Task.foldCost (fun t ts => roomStepTime (t, roomTally ts) + (send t).count) s +
      (size s + 3)) ≤ 435 * (size s + size (roomTally s) + 1) := by
  have h := roomFoldCost_le s hs
  have hpos : 0 < size s := size_pos s
  omega

/-!## §4. Stage A assembled with explicit clocks -/

/-- Materialised size of stage A on input `w`: input size (rows +
compact controls) plus every intermediate and output size. -/
def assemblyMatSize (w : StrideAssemblyInput) : ℕ :=
  size w
  + size (tallySub (w.1.2.2.1, w.1.2.1))
  + size (tallyPow (tallySub (w.1.2.2.1, w.1.2.1)))
  + size (tallyPow w.1.2.2.1)
  + size (roomTally w.1.2.2.2.2.1)
  + size (roomTally w.1.2.2.2.2.2)
  + size (linearTallyMul (tallyPow w.1.2.2.1, roomTally w.1.2.2.2.2.2))
  + size (linearTallyMul (roomTally w.1.2.2.2.2.1,
      linearTallyMul (tallyPow w.1.2.2.1, roomTally w.1.2.2.2.2.2)))
  + size (tailTallyOf w.1)
  + size (AdaptiveTape.NativeLinearMul.linearMulTally w.1.1.1)
  + size (AdaptiveTape.NativeLinearMul.linearMulTally w.1.1.2)
  + size (AdaptiveTape.NativeLinearMul.linearMulTally
      (AdaptiveTape.NativeLinearMul.linearMulTally w.1.1.2, tailTallyOf w.1))
  + size (liveControlsOf w.1)
  + size (strideAssemblyValue w)

theorem assemblyMatSize_ge_input (w : StrideAssemblyInput) :
    size w ≤ assemblyMatSize w := by unfold assemblyMatSize; omega
#print axioms roomTally_linear_bounded
#print axioms boundedTask_pair_bounded
#print axioms powLeaf_bounded
end AdaptiveTape.NativeStrideAssemblyPrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

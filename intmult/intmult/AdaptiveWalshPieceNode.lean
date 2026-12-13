/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshEmittedSweep
import AdaptiveWalshEmittedPrecision
import AdaptiveWalshEmittedRates
import AdaptiveWalshPhysicalSign
import AdaptiveFamilyBudget
import AdaptiveLivePacket

set_option maxHeartbeats 1500000

/-! # Piece-level adaptive Walsh node and end-to-end sweep/precision/rate wiring

This file constructs the shared piece-level adaptive Walsh node command `step : Cmd`
(parametrized cleanly by a wire-stream producer `BoundedTask` for Part B1a and an inner
recursive/permutation stage using `InterchangeProgram`), proves it inhabits
`WalshPieceStepContract`, connects its emitted `WalshEmittedTrajectory` to
`WalshArraySchedule` / `emittedWalshGrouped_error_eventual` (and `Odd.complete_error`
for arbitrary parity), and bounds the resulting `emittedWalshGroupedRunTask` `tick`/`room`
by `walshGroupedRates_of_le`. -/

namespace AdaptiveTape

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open private packedPieceVolume from AdaptiveWalshPieceArithmetic
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve

/-! ## Section 1: Trajectory segment concatenation and `WalshArraySchedule` lifting
    (definitions now in `AdaptiveWalshTrajectory`, reached via `AdaptiveWalshEmittedSweep`) -/

/-- A plain `Fin m` multiply-add stage `walshArrayMulAddPlan q id id` has operator
norm bounded by `2 ^ (b + 1)` whenever every coefficient is valid with numerator
width at most `b`. -/
theorem walshArrayMulAddPlan_opNorm_of_width {m : ℕ}
    (q : Fin m → HermiteFraction) (b : ℕ)
    (valid : ∀ j, hermiteFractionValid (q j))
    (width : ∀ j, (q j).1.2.length ≤ b) :
    ‖walshArrayOperator (walshArrayMulAddPlan q id id)‖ ≤ (2 : ℝ) ^ (b + 1) := by
  let e : Unit × Fin m ≃ Fin m := Equiv.punitProd (Fin m)
  let op := walshArrayOperator (walshArrayMulAddPlan q id id)
  let rop := walshArrayOperator (walshRoleMultiplyAdd (Role := Unit) q () ())
  have hrop : ‖rop‖ ≤ (2 : ℝ) ^ (b + 1) :=
    walshRoleMultiplyAdd_opNorm_of_width q () () b valid width
  apply ContinuousLinearMap.opNorm_le_bound op (by positivity)
  intro v
  let v' : EuclideanSpace ℂ (Unit × Fin m) := WithLp.toLp 2 (fun p => v p.2)
  have hv : ‖v'‖ = ‖v‖ := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (norm_nonneg v)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact le_of_eq (Equiv.sum_comp e (fun x => ‖v x‖ ^ 2))
    · apply le_of_sq_le_sq _ (norm_nonneg v')
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact le_of_eq (Equiv.sum_comp e (fun x => ‖v x‖ ^ 2)).symm
  have hopv : ‖op v‖ = ‖rop v'‖ := by
    have hcoord (j : Fin m) : (op v) j = (rop v') ((), j) := by
      rw [walshArrayOperator_apply, walshArrayOperator_apply]
      rfl
    apply le_antisymm
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hcoord]
      exact le_of_eq (Equiv.sum_comp e.symm (fun p => ‖(rop v') p‖ ^ 2))
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hcoord]
      exact le_of_eq (Equiv.sum_comp e.symm (fun p => ‖(rop v') p‖ ^ 2)).symm
  rw [hopv, ← hv]
  exact (rop.le_opNorm v').trans (mul_le_mul_of_nonneg_right hrop (norm_nonneg v'))

/-! ## Section 2: Piece-level adaptive Walsh node `Cmd` and `WalshPieceStepContract` -/

/-- Index of a piece executed during the adaptive grouped Walsh agenda sweep. -/
abbrev WalshPieceIdx {I : Type} (k s : I → ℕ) :=
  (i : I) × Fin (schedule (walshArity (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length

/-- The compact piece header wire for piece `z`. -/
def walshPieceWire {I : Type} {k s : I → ℕ} (z : WalshPieceIdx k s) : Header.Wire :=
  let L := schedule (walshArity (k z.1)) (walshBatchWidth (k z.1))
    (walshBatchWidth_pos (k z.1)) (k z.1) (s z.1) (componentBits (k z.1))
  Header.wire (walshArity (k z.1)) (L.get z.2)

/-- Clean seam connecting Part B1a's wire-stream producer and inner recursive
permutation/child-call stage to the shared piece-level adaptive Walsh node. -/
structure WalshPieceNodeInput {I : Type} (k s : I → ℕ)
    (x : (i : I) → ℕ → Record (k i)) where
  /-- Spectral check & repair input at the addressed sign word for each piece. -/
  repairInput : WalshPieceIdx k s → GeneratedWalshCorrectionFromChecksInput
  /-- Uniform per-instance upper bound on the spectral repair scale and input size. -/
  repairScaleBound : I → ℕ
  repairScale_le : ∀ z : WalshPieceIdx k s,
    walshRepairRowsScale (repairInput z).1 + size (repairInput z).2 ≤ repairScaleBound z.1
  repairHeader_le : ∀ z : WalshPieceIdx k s,
    size (generatedWalshRepairHeader (repairInput z).1, (repairInput z).2) ≤ repairScaleBound z.1
  /-- Packed rational multiply-add coefficient word for each coordinate of the
  final piece multiply-add scan. -/
  coeff : (z : WalshPieceIdx k s) →
    Fin (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) →
    HermiteFraction
  coeffValid : ∀ z j, hermiteFractionValid (coeff z j)
  coeffWidth : ∀ z j,
    (coeff z j).1.2.length + (coeff z j).2.length + 1 ≤
      2 * walshRectangleWordWidth (walshHalfLabels (k z.1)) + 1
  coeffFits : ∀ i, 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1 ≤ k i + 1
  /-- Piece-level record state trajectory and intermediate routed state. -/
  state : (i : I) → ℕ → ℕ → Record (k i)
  hstart : ∀ i, state i 0 = zeroAfter (2 ^ k i) (x i)
  midState : (z : WalshPieceIdx k s) → ℕ → Record (k z.1)
  hstep : ∀ (i : I)
    (j : Fin (schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length),
    state i (j.val + 1) =
      walshPieceMultiplyAdd (coeff ⟨i, j⟩) (midState ⟨i, j⟩) (midState ⟨i, j⟩)
  /-- The prepass computes the repair input and coefficients from the live packet.
  Its charge includes retaining the original record stream for the inner stage.
  The schedule wire by itself cannot distinguish data sharing the same shape. -/
  wireTime : I → ℕ → ℕ
  wireSpace : I → ℕ
  wireProducer :
    let m i := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
    let L i := schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
    BoundedTask
      (fun z : WalshPieceIdx k s => wireTime z.1 ((L z.1).get z.2).level)
      (fun z => wireSpace z.1)
      (fun z => send (walshPieceWire z, words (m z.1) (state z.1 z.2)))
      (fun z => send ((walshPieceWire z,
        ((generatedWalshRepairHeader (repairInput z).1, (repairInput z).2),
          List.ofFn (coeff z))), words (m z.1) (state z.1 z.2)))
  /-- Inner recursive child Walsh calls and `InterchangeProgram` packed permutations,
  consuming the repair correction vectors and piece stream and emitting the
  routed `(source, accum)` streams for the final packed multiply-add scan. -/
  innerTime : I → ℕ → ℕ
  innerSpace : I → ℕ
  innerTask :
    let m i := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
    let L i := schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
    BoundedTask
      (fun z : WalshPieceIdx k s => innerTime z.1 ((L z.1).get z.2).level)
      (fun z => innerSpace z.1)
      (fun z => send (generatedWalshCorrectionFromChecks (repairInput z),
        (walshPieceWire z, words (m z.1) (state z.1 z.2))))
      (fun z => send (walshPieceWire z,
        (words (m z.1) (midState z), words (m z.1) (midState z))))
  /-- Exact `WalshArrayEntry` segment realized by `innerTask` on each piece. -/
  innerSeg : (z : WalshPieceIdx k s) →
    WalshTrajectorySegment (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1))
  innerSeg_valid : ∀ z t, t < (innerSeg z).1 → ∀ r, ((innerSeg z).2 t r).Valid
  innerSeg_records : ∀ (i : I)
    (j : Fin (schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length)
    (r : Fin (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i))),
    midState ⟨i, j⟩ r =
      walshArrayRecords (innerSeg ⟨i, j⟩).2 (fun r' => state i j.val r') (innerSeg ⟨i, j⟩).1 r

/-- Assemble the live wire pass from a spectral scan and a seed emitter.
The emitter processes only the seed. The record bank is parked during that
command and is charged once in its workspace. -/
theorem walshPieceWire_liveTask {I : Type} {k s : I → ℕ}
    (state : (i : I) → ℕ → ℕ → Record (k i))
    {seed result : WalshPieceIdx k s → Tree}
    {scanTime scanRoom emitTime emitRoom : WalshPieceIdx k s → ℕ}
    (scan : BoundedTask scanTime scanRoom
      (fun z => Tree.fork (send (walshPieceWire z))
        (send (words (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1))
          (state z.1 z.2))))
      (fun z => Tree.fork (seed z)
        (send (words (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1))
          (state z.1 z.2)))))
    (emit : BoundedTask emitTime emitRoom seed result) :
    let bank (z : WalshPieceIdx k s) :=
      words (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) (state z.1 z.2)
    BoundedTask (fun z => scanTime z + emitTime z)
      (fun z => max (scanRoom z) (emitRoom z + size (bank z)))
      (fun z => send (walshPieceWire z, bank z))
      (fun z => Tree.fork (result z) (send (bank z))) := by
  intro bank
  exact livePacket_compose (records := fun z => send (bank z)) scan emit

private theorem walshPieceWire_size_le {k s : ℕ} (sel : s ≤ k)
    (occ : PaddingHeader.extra (walshArity k) (walshBatchWidth k) k s ≤ 2 ^ k)
    (p : Shape)
    (hp : p ∈ schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k) k s (componentBits k)) :
    size (Header.wire (walshArity k) p) ≤ 250 * (k + 1) := by
  have hA : 1 < walshArity k := by have := walshArity_ge_two k; omega
  have hw := walshBatchWidth_pos k
  obtain ⟨j, t, rfl⟩ := (Pieces.mem_schedule hw k s (componentBits k) p).mp hp
  have hj_lt : (walshArity k) ^ j.val ≤ s / 2 :=
    (Nat.lt_digits_length_iff hA (s / 2)).mp j.isLt
  have h2j : 2 ^ j.val ≤ (walshArity k) ^ j.val :=
    Nat.pow_le_pow_left (walshArity_ge_two k) j.val
  have hlevel : j.val ≤ k := by
    have hlt : j.val < 2 ^ j.val := Nat.lt_two_pow_self
    omega
  have hgrow : grow (walshArity k) j.val ≤ k := by
    unfold grow
    omega
  have hcnt : count (walshArity k) (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t) =
      extent (walshArity k) (walshBatchWidth k) k s :=
    Pieces.count_shape hw k s (componentBits k) j t t.isLt
  have hm : extent (walshArity k) (walshBatchWidth k) k s ≤ 2 * 2 ^ k := by
    have htot := Padding.total (walshArity k) hw sel
    simp only [extent] at htot ⊢
    omega
  have hpref_le : (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).pref ≤ 2 * 2 ^ k := by
    have hinner : 1 ≤ PhysicalWalshNode.inner (walshArity k)
        (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t) := by
      unfold PhysicalWalshNode.inner
      exact Nat.mul_pos (Nat.two_pow_pos _) (Pieces.shape _ _ _ _ _ _ _ _).suff_pos
    calc
      _ ≤ (Pieces.shape _ _ _ _ _ _ _ _).pref * PhysicalWalshNode.inner (walshArity k)
          (Pieces.shape _ _ _ _ _ _ _ _) :=
        Nat.le_mul_of_pos_right _ hinner
      _ = extent (walshArity k) (walshBatchWidth k) k s := hcnt
      _ ≤ 2 * 2 ^ k := hm
  have hsuff_le : (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).suff ≤ 2 * 2 ^ k := by
    have h1 : 1 ≤ (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).pref *
        2 ^ grow (walshArity k) j.val :=
      Nat.mul_pos (Pieces.shape _ _ _ _ _ _ _ _).pref_pos (Nat.two_pow_pos _)
    calc
      _ ≤ ((Pieces.shape _ _ _ _ _ _ _ _).pref * 2 ^ grow (walshArity k) j.val) *
          (Pieces.shape _ _ _ _ _ _ _ _).suff := Nat.le_mul_of_pos_left _ h1
      _ = count (walshArity k) (Pieces.shape _ _ _ _ _ _ _ _) := by
          unfold count PhysicalWalshNode.inner
          rw [show (Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).level
            = j.val from rfl]
          ring
      _ = extent (walshArity k) (walshBatchWidth k) k s := hcnt
      _ ≤ 2 * 2 ^ k := hm
  have hclog_bound (n : ℕ) (hn : n ≤ 2 * 2 ^ k) : Nat.clog 2 (n + 1) ≤ k + 2 := by
    apply Nat.clog_le_of_le_pow
    have hpow : 2 * 2 ^ k + 1 ≤ 2 ^ (k + 2) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_add]
      omega
    omega
  have hcp := hclog_bound _ hpref_le
  have hcs := hclog_bound _ hsuff_le
  change Header.scale (walshArity k) _ ≤ _
  rw [Header.scale_exact]
  change 2 * (j.val + grow (walshArity k) j.val + (componentBits k + 1) +
    Nat.clog 2 ((Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).pref + 1) +
    Nat.clog 2 ((Pieces.shape (walshArity k) (walshBatchWidth k) hw k s (componentBits k) j t).suff + 1)) + 9 ≤
    250 * (k + 1)
  have hcb : componentBits k = 96 * k + 4 := rfl
  omega

private theorem list_hermiteFraction_size_le {m k : ℕ} (q : Fin m → HermiteFraction)
    (hfit : ∀ j, (q j).1.2.length + (q j).2.length + 1 ≤ k + 1) :
    size (List.ofFn q) ≤ m * (384 * k + 24) + 1 := by
  have haux : ∀ (l : List HermiteFraction), (∀ c ∈ l, size c ≤ 384 * k + 23) →
      size l ≤ l.length * (384 * k + 24) + 1 := by
    intro l hl
    induction l with
    | nil =>
      change 1 ≤ 0 * (384 * k + 24) + 1
      omega
    | cons x xs ih =>
      have hx := hl x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      rw [size_cons, List.length_cons, Nat.succ_mul]
      omega
  have h := haux (List.ofFn q) (fun c hc => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    rw [hermiteFraction_size]
    have hj := hfit j
    omega)
  simpa only [List.length_ofFn] using h

/-- The combined per-piece trajectory segment (inner segment followed by the
final packed multiply-add stage). -/
def WalshPieceNodeInput.pieceSegment {I : Type} {k s : I → ℕ}
    {x : (i : I) → ℕ → Record (k i)} (inp : WalshPieceNodeInput k s x)
    (z : WalshPieceIdx k s) :
    WalshTrajectorySegment (extent (walshArity (k z.1)) (walshBatchWidth (k z.1)) (k z.1) (s z.1)) :=
  ⟨(inp.innerSeg z).1 + 1,
    concatPlan (inp.innerSeg z).2 (inp.innerSeg z).1
      (fun _ => walshArrayMulAddPlan (inp.coeff z) id id)⟩

/-- The full emitted `WalshEmittedTrajectory` obtained by concatenating all
piece segments across the schedule `L i`. -/
def WalshPieceNodeInput.trajectory {I : Type} {k s : I → ℕ}
    {x : (i : I) → ℕ → Record (k i)} (inp : WalshPieceNodeInput k s x) (i : I) :
    WalshEmittedTrajectory (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)) (k i) :=
  let L := schedule (walshArity (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
  let segs : List (WalshTrajectorySegment (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i))) :=
    List.ofFn (fun j : Fin L.length => inp.pieceSegment ⟨i, j⟩)
  { steps := concatSegmentsLen segs
    plan := concatSegmentsPlan segs
    initial := fun r => zeroAfter (2 ^ k i) (x i) r.val
    valid := concatSegments_valid segs (fun seg hseg => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hseg
      exact concatPlan_valid
        (p₂ := fun _ => walshArrayMulAddPlan (inp.coeff ⟨i, j⟩) id id) (n₂ := 1)
        (inp.innerSeg_valid ⟨i, j⟩) (fun _ _ r => by
          simpa [walshArrayMulAddPlan, WalshArrayEntry.Valid] using inp.coeffValid ⟨i, j⟩ r)) }

theorem WalshPieceNodeInput.trajectory_final {I : Type} {k s : I → ℕ}
    {x : (i : I) → ℕ → Record (k i)} (inp : WalshPieceNodeInput k s x) (i : I)
    (r : Fin (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i))) :
    let L := schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
    inp.state i L.length r.val = (inp.trajectory i).final r := by
  intro L
  let segs : List (WalshTrajectorySegment (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i))) :=
    List.ofFn (fun j : Fin L.length => inp.pieceSegment ⟨i, j⟩)
  change inp.state i L.length r.val =
    walshArrayRecords (concatSegmentsPlan segs) (fun r' => zeroAfter (2 ^ k i) (x i) r'.val)
      (concatSegmentsLen segs) r
  rw [walshArrayRecords_concatSegments]
  have hfold : ∀ (n : ℕ) (hn : n ≤ L.length),
      (segs.take n).foldl (fun st seg => walshArrayRecords seg.2 st seg.1)
        (fun r' => zeroAfter (2 ^ k i) (x i) r'.val) =
      fun r' => inp.state i n r'.val := by
    intro n
    induction n with
    | zero =>
      intro _
      funext r'
      simp [inp.hstart i]
    | succ n ih =>
      intro hn
      have hlt : n < segs.length := by simpa [segs] using hn
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, ih (Nat.le_of_succ_le hn)]
      simp only [List.foldl_cons, List.foldl_nil, segs, List.getElem_ofFn]
      funext r'
      change walshArrayRecords (inp.pieceSegment ⟨i, ⟨n, hn⟩⟩).2
        (fun r'' => inp.state i n r''.val) (inp.pieceSegment ⟨i, ⟨n, hn⟩⟩).1 r' =
        inp.state i (n + 1) r'.val
      unfold WalshPieceNodeInput.pieceSegment
      rw [walshArrayRecords_concatPlan]
      change walshGrainMulAdd (inp.coeff ⟨i, ⟨n, hn⟩⟩ r')
        (walshArrayRecords (inp.innerSeg ⟨i, ⟨n, hn⟩⟩).2 (fun r'' => inp.state i n r''.val)
          (inp.innerSeg ⟨i, ⟨n, hn⟩⟩).1 r')
        (walshArrayRecords (inp.innerSeg ⟨i, ⟨n, hn⟩⟩).2 (fun r'' => inp.state i n r''.val)
          (inp.innerSeg ⟨i, ⟨n, hn⟩⟩).1 r') = inp.state i (n + 1) r'.val
      rw [← inp.innerSeg_records i ⟨n, hn⟩ r', inp.hstep i ⟨n, hn⟩]
      simp [walshPieceMultiplyAdd, r'.isLt]
  have hfull := hfold L.length le_rfl
  have htake : segs.take L.length = segs := by
    apply List.take_of_length_le
    simp [segs]
  rw [htake] at hfull
  exact (congrFun hfull r).symm

/-- Build the shared piece-level adaptive Walsh node `Cmd` inhabiting
`WalshPieceStepContract`, with explicit `clockAt` and `arena` bounds combining
the wire producer, `generatedWalshCorrectionFromChecks_bounded`, the inner
recursive/permutation stage, and `walshPieceMultiplyAdd_bounded`. -/
theorem walshPieceNode_stepContract :
    ∃ (repairC repairDeg repairOutJ : ℕ),
      ∀ {I : Type} (k s : I → ℕ) (x : (i : I) → ℕ → Record (k i))
        (_sel : ∀ i, s i ≤ k i)
        (_occ : ∀ i, PaddingHeader.extra (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) ≤ 2 ^ k i)
        (inp : WalshPieceNodeInput k s x),
        let m i := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
        let vol i := m i * (384 * k i + 24) + 1
        let wireSz i := 250 * (k i + 1)
        let repBud i := repairC * (inp.repairScaleBound i + 1) ^ repairDeg
        let repOut i := repairOutJ * (inp.repairScaleBound i + repBud i + 1)
        let b i := 2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1
        let width i := 770 * k i + 54
        let scanTime i := 16 * vol i + m i * (16384 * (width i * b i))
        let scanSpace i := 11 * vol i + 16384 * width i
        let nodeClock (i : I) (lvl : ℕ) :=
          inp.wireTime i lvl + inp.innerTime i lvl + repBud i + scanTime i +
            16 * (wireSz i + inp.repairScaleBound i + repOut i + vol i + 1)
        let nodeArena (i : I) :=
          inp.wireSpace i + inp.innerSpace i + repBud i + scanSpace i +
            16 * (wireSz i + inp.repairScaleBound i + repOut i + vol i + 1)
        ∃ c : WalshPieceStepContract k s x,
          c.state = inp.state ∧
          c.clockAt = nodeClock ∧
          c.arena = nodeArena ∧
          c.trajectory = inp.trajectory := by
  obtain ⟨repairC, repairDeg, repairTask⟩ := generatedWalshCorrectionFromChecks_bounded
  obtain ⟨repairOutJ, repairOutBound⟩ := repairTask.endpointSize
  refine ⟨repairC, repairDeg, repairOutJ, ?_⟩
  intro I k s x sel occ inp m vol wireSz repBud repOut b width scanTime scanSpace nodeClock nodeArena
  let L i := schedule (walshArity (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
  let Z := WalshPieceIdx k s
  let W_wire (z : Z) := walshPieceWire z
  let R_in (z : Z) := (generatedWalshRepairHeader (inp.repairInput z).1, (inp.repairInput z).2)
  let R_out (z : Z) := generatedWalshCorrectionFromChecks (inp.repairInput z)
  let Q (z : Z) := List.ofFn (inp.coeff z)
  let S_cur (z : Z) := words (m z.1) (inp.state z.1 z.2)
  let S_mid (z : Z) := words (m z.1) (inp.midState z)
  let S_nxt (z : Z) := words (m z.1) (inp.state z.1 (z.2.val + 1))

  -- Stage 1: compute the seed and coefficients from the live packet.
  let stage1 := inp.wireProducer

  -- Easy reassociation 1:
  -- ((W, (R_in, Q)), S_cur) ↦ (R_in, (Q, (W, S_cur)))
  have e1 : Easy (fun p : (Header.Wire × (PackedRepairHeader × PackedWalshRepairChecks) ×
      List HermiteFraction) × List Dusk.Pair =>
      (p.1.2.1, (p.1.2.2, (p.1.1, p.2)))) := by fun_prop
  let r1 := BoundedTask.of_time (e1.on (fun z : Z => ((W_wire z, (R_in z, Q z)), S_cur z)))

  -- Stage 2: spectral repair correction via generatedWalshCorrectionFromChecks_bounded
  let stage2 := (repairTask.on inp.repairInput).left (fun z : Z => send (Q z, (W_wire z, S_cur z)))

  -- Easy reassociation 2:
  -- (R_out, (Q, (W, S_cur))) ↦ (Q, (R_out, (W, S_cur)))
  have e2 : Easy (fun p : (List HermiteFraction × List HermiteFraction) ×
      (List HermiteFraction × (Header.Wire × List Dusk.Pair)) =>
      (p.2.1, (p.1, p.2.2))) := by fun_prop
  let r2 := BoundedTask.of_time (e2.on (fun z : Z => (R_out z, (Q z, (W_wire z, S_cur z)))))

  -- Stage 3: inner recursive child Walsh / InterchangeProgram packed permutations
  let stage3 := inp.innerTask.right (fun z : Z => send (Q z))

  -- Easy reassociation 3:
  -- (Q, (W, (S_mid, S_mid))) ↦ (W, (Q, (S_mid, S_mid)))
  have e3 : Easy (fun p : List HermiteFraction × (Header.Wire × (List Dusk.Pair × List Dusk.Pair)) =>
      (p.2.1, (p.1, p.2.2))) := by fun_prop
  let r3 := BoundedTask.of_time (e3.on (fun z : Z => (Q z, (W_wire z, (S_mid z, S_mid z)))))

  -- Stage 4: packed multiply-add scan in words m format
  have mulAddBase := walshPieceMultiplyAdd_bounded
    (fun z : Z => k z.1) (fun z : Z => m z.1) (fun z : Z => b z.1)
    inp.coeff inp.midState inp.midState inp.coeffWidth (fun z => inp.coeffFits z.1)
  let stage4 := mulAddBase.right (fun z : Z => send (W_wire z))

  -- Compose all 4 stages + 3 easy reassociations
  have s12 := (stage1.compose (r1.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl))).compose
    (stage2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  have s34 := ((r2.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).compose
    (stage3.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))).compose
    ((r3.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).compose
      (stage4.conform (output' := fun z => send (W_wire z, S_nxt z))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun z => by
          obtain ⟨i, j⟩ := z
          simp only [send_prod, S_nxt, inp.hstep i j])))
  have full := s12.compose s34

  -- Pointwise size bounds (all independent of piece index z.2)
  have hWire (z : Z) : size (W_wire z) ≤ wireSz z.1 :=
    walshPieceWire_size_le (sel z.1) (occ z.1) ((L z.1).get z.2) (List.get_mem _ _)
  have hScur (z : Z) : size (S_cur z) = vol z.1 := packedPieceVolume (m z.1) _
  have hSmid (z : Z) : size (S_mid z) = vol z.1 := packedPieceVolume (m z.1) _
  have hQ (z : Z) : size (Q z) ≤ vol z.1 :=
    list_hermiteFraction_size_le (inp.coeff z)
      (fun j => (inp.coeffWidth z j).trans (inp.coeffFits z.1))
  have hRin (z : Z) : size (R_in z) ≤ inp.repairScaleBound z.1 := inp.repairHeader_le z
  have hRepBud (z : Z) :
      repairC * (walshRepairRowsScale (inp.repairInput z).1 + size (inp.repairInput z).2 + 1) ^ repairDeg ≤
        repBud z.1 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (inp.repairScale_le z)) _)
  have hRout (z : Z) : size (R_out z) ≤ repOut z.1 := by
    have h1 := (le_max_right _ _).trans (repairOutBound (inp.repairInput z))
    have h2 : size (R_in z) +
        repairC * (walshRepairRowsScale (inp.repairInput z).1 + size (inp.repairInput z).2 + 1) ^ repairDeg ≤
        inp.repairScaleBound z.1 + repBud z.1 := Nat.add_le_add (hRin z) (hRepBud z)
    exact h1.trans (Nat.mul_le_mul_left repairOutJ (Nat.succ_le_succ h2))

  have bounded : BoundedTask
      (fun z : Z => nodeClock z.1 ((L z.1).get z.2).level)
      (fun z : Z => nodeArena z.1)
      (fun z : Z => send (W_wire z, S_cur z))
      (fun z : Z => send (W_wire z, S_nxt z)) := by
    apply full.mono
    · intro z
      have hw := hWire z; have hsc := hScur z; have hsm := hSmid z
      have hq := hQ z; have hri := hRin z; have hrb := hRepBud z; have hro := hRout z
      have hsend {X : Type} [Codec X] (v : X) : (send v).count = size v := rfl
      simp only [hsend, size_prod, nodeClock, scanTime, width, b, vol, L] at *
      omega
    · intro z
      have hw := hWire z; have hsc := hScur z; have hsm := hSmid z
      have hq := hQ z; have hri := hRin z; have hrb := hRepBud z; have hro := hRout z
      have hsend {X : Type} [Codec X] (v : X) : (send v).count = size v := rfl
      simp only [hsend, size_prod, nodeArena, scanSpace, width, vol, R_in, max_le_iff] at *
      repeat' apply And.intro
      all_goals omega
  obtain ⟨stepCmd, stepRuns⟩ := bounded
  have hvol (i : I) :
      extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) *
        (4 * (componentBits (k i) + 1) + 4) + 1 ≤ nodeArena i := by
    have hvolEq : extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) *
        (4 * (componentBits (k i) + 1) + 4) + 1 = vol i := by
      unfold vol m componentBits
      ring
    rw [hvolEq]
    dsimp only [nodeArena]
    omega
  refine ⟨⟨stepCmd, inp.state, inp.hstart, nodeClock, nodeArena, hvol, stepRuns,
    inp.trajectory, fun _ _ => rfl, inp.trajectory_final⟩, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Trajectory precision via `WalshArraySchedule` and `emittedWalshGrouped_error_eventual` -/

/-- Zero-padding a `Fin (2^k)` record array to `Unit × Fin m` (for `2^k ≤ m`)
preserves its L2 norm. -/
theorem norm_recordArray_zeroAfter {k m : ℕ} (hm : 2 ^ k ≤ m)
    (y : Fin (2 ^ k) → Record k) :
    ‖recordArray (ι := Unit × Fin m) (fun p => zeroAfter (2 ^ k) (lift y) p.2.val)‖ ≤
      ‖recordArray (ι := Fin (2 ^ k)) y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hval : ∀ j : Fin m,
      (recordArray (ι := Unit × Fin m) (fun p => zeroAfter (2 ^ k) (lift y) p.2.val)).ofLp
        (default, j) = value k (zeroAfter (2 ^ k) (lift y) j.val) := fun j => rfl
  have hval' : ∀ j : Fin (2 ^ k),
      (recordArray (ι := Fin (2 ^ k)) y).ofLp j = value k (y j) := fun j => rfl
  have hterm (j : Fin m) :
      ‖value k (zeroAfter (2 ^ k) (lift y) j.val)‖ ^ 2 =
        if hj : j.val < 2 ^ k then ‖value k (y ⟨j.val, hj⟩)‖ ^ 2 else 0 := by
    by_cases hj : j.val < 2 ^ k
    · simp [zeroAfter, lift, hj]
    · simp only [zeroAfter, hj, ↓reduceIte]
      change ‖Grid.meaning (fractionBits k) (componentBits k) 0‖ ^ 2 = 0
      rw [Padding.meaning_zero, norm_zero, zero_pow (by decide)]
  simp only [hval, hval']
  simp_rw [hterm]
  let f : Fin (2 ^ k) ↪ Fin m := ⟨fun j => ⟨j.val, j.isLt.trans_le hm⟩, by
    intro a b h
    have h' := congrArg (fun x : Fin m => x.val) h
    exact Fin.ext h'⟩
  have hsum : (∑ j : Fin m, if hj : j.val < 2 ^ k then ‖value k (y ⟨j.val, hj⟩)‖ ^ 2 else 0) =
      ∑ j ∈ Finset.univ.map f, (if hj : j.val < 2 ^ k then ‖value k (y ⟨j.val, hj⟩)‖ ^ 2 else 0) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hge : ¬ j.val < 2 ^ k := by
      intro hlt
      apply hj
      exact Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    simp [hge]
  rw [hsum, Finset.sum_map]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  change (if hj : j.val < 2 ^ k then ‖value k (y ⟨j.val, hj⟩)‖ ^ 2 else 0) = ‖value k (y j)‖ ^ 2
  simp only [j.isLt, ↓reduceDIte]

/-- Lift a `Fin m` plan to `Unit × Fin m` via the canonical equivalence. -/
def liftUnitPlan {m : ℕ} (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) :
    ℕ → Unit × Fin m → WalshArrayEntry (Unit × Fin m) :=
  fun t p => match plan t p.2 with
    | .copy src => .copy ((), src)
    | .mulAdd q src acc => .mulAdd q ((), src) ((), acc)

theorem liftUnitPlan_valid {m : ℕ} {plan : ℕ → Fin m → WalshArrayEntry (Fin m)} {t : ℕ}
    (h : ∀ r, (plan t r).Valid) : ∀ p : Unit × Fin m, (liftUnitPlan plan t p).Valid := by
  intro ⟨_, r⟩
  have hr := h r
  unfold liftUnitPlan
  cases hp : plan t r <;> simp_all [WalshArrayEntry.Valid]

theorem walshArrayRecords_liftUnit {m k : ℕ}
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
    (initial : Fin m → Record k) (t : ℕ) (r : Fin m) :
    walshArrayRecords (liftUnitPlan plan) (fun p => initial p.2) t ((), r) =
      walshArrayRecords plan initial t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    simp only [walshArrayRecords, liftUnitPlan]
    cases hp : plan t r with
    | copy src =>
      simp only [WalshArrayEntry.rounded]
      exact ih src
    | mulAdd q src acc =>
      simp only [WalshArrayEntry.rounded]
      rw [ih src, ih acc]

private theorem walshArrayOperator_liftUnit_apply {m : ℕ}
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (t : ℕ)
    (v : EuclideanSpace ℂ (Unit × Fin m)) (r : Fin m) :
    walshArrayOperator (liftUnitPlan plan t) v ((), r) =
    walshArrayOperator (plan t) (WithLp.toLp 2 (fun j => v ((), j))) r := by
  rw [walshArrayOperator_apply, walshArrayOperator_apply]
  unfold liftUnitPlan
  cases plan t r <;> rfl

private theorem norm_unitProd_eq {m : ℕ} (v : EuclideanSpace ℂ (Unit × Fin m)) :
    ‖WithLp.toLp 2 (fun j : Fin m => v ((), j))‖ = ‖v‖ := by
  let e : Unit × Fin m ≃ Fin m := Equiv.punitProd (Fin m)
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact le_of_eq (Equiv.sum_comp e.symm (fun p => ‖v p‖ ^ 2))
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact le_of_eq (Equiv.sum_comp e.symm (fun p => ‖v p‖ ^ 2)).symm

private theorem opNorm_eq_of_unitProd_conj {m : ℕ}
    (T : EuclideanSpace ℂ (Unit × Fin m) →L[ℝ] EuclideanSpace ℂ (Unit × Fin m))
    (S : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (hconj : ∀ (v : EuclideanSpace ℂ (Unit × Fin m)) (r : Fin m),
      T v ((), r) = S (WithLp.toLp 2 (fun j => v ((), j))) r) :
    ‖T‖ = ‖S‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S)
    intro v
    have hv : ‖T v‖ = ‖S (WithLp.toLp 2 (fun j => v ((), j)))‖ := by
      have eq : WithLp.toLp 2 (fun r : Fin m => T v ((), r)) =
          S (WithLp.toLp 2 (fun j => v ((), j))) := by
        ext r; exact hconj v r
      rw [← norm_unitProd_eq (T v), eq]
    rw [hv, ← norm_unitProd_eq v]
    exact S.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T)
    intro u
    let v : EuclideanSpace ℂ (Unit × Fin m) := WithLp.toLp 2 (fun p => u p.2)
    have hvu : WithLp.toLp 2 (fun j : Fin m => v ((), j)) = u := by ext j; rfl
    have hnormv : ‖v‖ = ‖u‖ := by rw [← norm_unitProd_eq v, hvu]
    have hTv : ‖S u‖ = ‖T v‖ := by
      have eq : WithLp.toLp 2 (fun r : Fin m => T v ((), r)) = S u := by
        ext r; rw [hconj v r, hvu]
      rw [← norm_unitProd_eq (T v), eq]
    rw [hTv, ← hnormv]
    exact T.le_opNorm v

theorem exactInterval_liftUnit_apply {m : ℕ}
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (s len : ℕ)
    (v : EuclideanSpace ℂ (Unit × Fin m)) (r : Fin m) :
    exactInterval (fun t => walshArrayOperator (liftUnitPlan plan t)) s len v ((), r) =
      exactInterval (fun t => walshArrayOperator (plan t)) s len
        (WithLp.toLp 2 (fun j => v ((), j))) r := by
  induction len generalizing r with
  | zero => rfl
  | succ len ih =>
    simp only [exactInterval, ContinuousLinearMap.comp_apply]
    rw [walshArrayOperator_liftUnit_apply]
    have hvec : WithLp.toLp 2 (fun j : Fin m =>
        exactInterval (fun t => walshArrayOperator (liftUnitPlan plan t)) s len v ((), j)) =
        exactInterval (fun t => walshArrayOperator (plan t)) s len
          (WithLp.toLp 2 (fun j => v ((), j))) := by
      ext j
      exact ih j
    rw [hvec]

theorem walshArrayOperator_liftUnit_opNorm {m : ℕ}
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (t : ℕ) :
    ‖walshArrayOperator (liftUnitPlan plan t)‖ =
    ‖walshArrayOperator (plan t)‖ :=
  opNorm_eq_of_unitProd_conj _ _ (walshArrayOperator_liftUnit_apply plan t)

theorem exactInterval_liftUnit_opNorm {m : ℕ}
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (s len : ℕ) :
    ‖exactInterval (fun t => walshArrayOperator (liftUnitPlan plan t)) s len‖ =
      ‖exactInterval (fun t => walshArrayOperator (plan t)) s len‖ :=
  opNorm_eq_of_unitProd_conj _ _ (exactInterval_liftUnit_apply plan s len)

theorem walshArraySchedule_liftUnit {m : ℕ}
    {plan : ℕ → Fin m → WalshArrayEntry (Fin m)} {A : ℝ} {B d s len : ℕ}
    (h : WalshArraySchedule plan A B d s len) :
    WalshArraySchedule (liftUnitPlan plan) A B d s len := by
  induction d generalizing s len with
  | zero =>
    obtain ⟨fits, hnorm⟩ := h
    refine ⟨fits, fun t ht => ?_⟩
    rw [walshArrayOperator_liftUnit_opNorm]
    exact hnorm t ht
  | succ d ih =>
    obtain ⟨ls, rfl, fits, items⟩ := h
    refine ⟨ls, rfl, fits, fun i => ?_⟩
    rcases items i with ⟨hl, hn⟩ | ⟨hchild, hcontr⟩
    · left
      refine ⟨hl, ?_⟩
      rw [walshArrayOperator_liftUnit_opNorm]
      exact hn
    · right
      refine ⟨ih hchild, ?_⟩
      rw [exactInterval_liftUnit_opNorm]
      exact hcontr

/-- Lift piece-level `WalshArraySchedule` certificates (one per piece in
`schedule (walshArity (k i)) (walshBatchWidth (k i)) ...`) to a global
`WalshArraySchedule` for `(inp.trajectory i).plan`. -/
theorem walshPieceNode_trajectory_schedule {I : Type} {k s : I → ℕ}
    {x : (i : I) → ℕ → Record (k i)} (inp : WalshPieceNodeInput k s x)
    (i : I) (B d : ℕ)
    (hfit : (schedule (walshArity (k i)) (walshBatchWidth (k i))
      (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length ≤ B)
    (hpieces : ∀ j : Fin (schedule (walshArity (k i)) (walshBatchWidth (k i))
        (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))).length,
      let seg := inp.pieceSegment ⟨i, j⟩
      let A : ℝ := (2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1)
      (seg.1 = 1 ∧ ‖walshArrayOperator (seg.2 0)‖ ≤ A) ∨
      (WalshArraySchedule seg.2 A B d 0 seg.1 ∧
        ‖exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1‖ ≤ 1)) :
    WalshArraySchedule (inp.trajectory i).plan
      ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels (k i)) + 1)) B (d + 1) 0
      (inp.trajectory i).steps := by
  let L := schedule (walshArity (k i)) (walshBatchWidth (k i))
    (walshBatchWidth_pos (k i)) (k i) (s i) (componentBits (k i))
  let segs : List (WalshTrajectorySegment (extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i))) :=
    List.ofFn (fun j : Fin L.length => inp.pieceSegment ⟨i, j⟩)
  apply concatSegments_schedule segs _ B d (by simpa [segs] using hfit)
  intro idx
  let j : Fin L.length := ⟨idx.val, by simpa [segs] using idx.isLt⟩
  simpa [segs, j] using hpieces j

/-- Direct connection of a `WalshPieceStepContract`'s emitted trajectory to
`emittedWalshGrouped_error_eventual` (from `AdaptiveWalshEmittedPrecision.lean`),
yielding the exact `1 / 2^(50*k)` L2 error bound. -/
theorem walshPieceNode_trajectory_error_eventual (mPow : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (bits : Finset (Fin k))
      (payload : Fin (2 ^ k) → Record k)
      (occ : PaddingHeader.extra (walshArity k) (walshBatchWidth k) k bits.card ≤ 2 ^ k)
      (traj : WalshEmittedTrajectory
        (extent (walshArity k) (walshBatchWidth k) k bits.card) k)
      (B d : ℕ),
      1 ≤ B →
      B ≤ walshBatchWidth k ^ mPow →
      d ≤ Nat.log 2 k →
      WalshArraySchedule traj.plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)) B d 0 traj.steps →
      ‖exactInterval (fun t => walshArrayOperator (traj.plan t)) 0 traj.steps‖ ≤ 1 →
      (∀ j, traj.initial j = zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) j.val) →
      (∀ j : Fin (2 ^ k),
        exactInterval (fun t => walshArrayOperator (traj.plan t)) 0 traj.steps
          (recordArray traj.initial)
          ⟨j.val, j.isLt.trans_le ((Nat.le_add_right _ _).trans_eq
            (Padding.total (walshArity k) (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)))⟩ =
          (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
            simpa using bits.card_le_univ)) *ᵥ
            (fun j => value k (gatherInput (gatherPerm bits) payload j))) j) →
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let result : Fin (2 ^ k) → Record k := fun j =>
        traj.final ⟨j.val, j.isLt.trans_le ((Nat.le_add_right _ _).trans_eq
          (Padding.total (walshArity k) (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)))⟩
      ‖recordArray (ι := Fin (2 ^ k)) result - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  filter_upwards [emittedWalshGrouped_error_eventual mPow 0] with k hprec bits payload occ traj
    B d hB1 hB hd hsched _ hinit hexact hnorm
  let m := extent (walshArity k) (walshBatchWidth k) k bits.card
  have hsel : bits.card ≤ k := by simpa using bits.card_le_univ
  have htot : 2 ^ k + PaddingHeader.extra (walshArity k) (walshBatchWidth k) k bits.card = m :=
    Padding.total (walshArity k) (walshBatchWidth_pos k) hsel
  have hle : 2 ^ k ≤ m := (Nat.le_add_right _ _).trans_eq htot
  have hm : Fintype.card (Fin m) ≤ 2 ^ (k + 1) := by
    rw [Fintype.card_fin, pow_succ]
    omega
  let outEmbed : Fin (2 ^ k) ↪ Unit × Fin m :=
    ⟨fun j => ((), ⟨j.val, j.isLt.trans_le hle⟩), fun a b h => by
      ext; exact congrArg (fun p : Unit × Fin m => p.2.val) h⟩
  have hRole : Fintype.card Unit ≤ walshBatchWidth k ^ 0 := by simp
  have hInitNorm :
      ‖recordArray (ι := Unit × Fin m) (fun p => traj.initial p.2)‖ ≤
        ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖ := by
    have eq : (fun p : Unit × Fin m => traj.initial p.2) =
        fun p => zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) p.2.val := by
      funext p; exact hinit p.2
    rw [eq]
    exact norm_recordArray_zeroAfter hle (gatherInput (gatherPerm bits) payload)
  have hExactLift : ∀ j : Fin (2 ^ k),
      exactInterval (fun t => walshArrayOperator (liftUnitPlan traj.plan t)) 0 traj.steps
        (recordArray (ι := Unit × Fin m) (fun p => traj.initial p.2)) (outEmbed j) =
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j))) j := by
    intro j
    change exactInterval (fun t => walshArrayOperator (liftUnitPlan traj.plan t)) 0 traj.steps
      (recordArray (ι := Unit × Fin m) (fun p => traj.initial p.2))
      ((), ⟨j.val, j.isLt.trans_le hle⟩) = _
    rw [exactInterval_liftUnit_apply]
    exact hexact j
  have hres := hprec (Role := Unit) (Addr := Fin m) bits payload (liftUnitPlan traj.plan)
    (fun p => traj.initial p.2) outEmbed traj.steps B d hB1 hB hd hRole hm
    (walshArraySchedule_liftUnit hsched) hInitNorm
    (fun i hi => liftUnitPlan_valid (traj.valid i hi)) hExactLift hnorm
  have hresEq : (fun j : Fin (2 ^ k) =>
      walshArrayRecords (liftUnitPlan traj.plan) (fun p => traj.initial p.2) traj.steps (outEmbed j)) =
      fun j => traj.final ⟨j.val, j.isLt.trans_le ((Nat.le_add_right _ _).trans_eq
        (Padding.total (walshArity k) (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)))⟩ := by
    funext j
    exact walshArrayRecords_liftUnit traj.plan traj.initial traj.steps ⟨j.val, j.isLt.trans_le hle⟩
  exact hresEq ▸ hres

/-- End-to-end `WalshGroupedRun.error` certificate for `c.result i = Odd.finish ...`
(covering BOTH even and odd `bits.card`), combining `Odd.complete_error` with
`guardedInterval_fault_bound` on the emitted `WalshEmittedTrajectory`. -/
theorem walshPieceNode_oddFinish_error_eventual (mPow : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (bits : Finset (Fin k))
      (payload : Fin (2 ^ k) → Record k)
      (occ : PaddingHeader.extra (walshArity k) (walshBatchWidth k) k bits.card ≤ 2 ^ k)
      (traj : WalshEmittedTrajectory
        (extent (walshArity k) (walshBatchWidth k) k bits.card) k)
      (B d : ℕ),
      1 ≤ B →
      B ≤ walshBatchWidth k ^ mPow →
      d ≤ Nat.log 2 k →
      WalshArraySchedule traj.plan
        ((2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)) B d 0 traj.steps →
      ‖exactInterval (fun t => walshArrayOperator (traj.plan t)) 0 traj.steps‖ ≤ 1 →
      (∀ j, traj.initial j = zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) j.val) →
      (∀ j : Fin (2 ^ k),
        exactInterval (fun t => walshArrayOperator (traj.plan t)) 0 traj.steps
          (recordArray traj.initial)
          ⟨j.val, j.isLt.trans_le ((Nat.le_add_right _ _).trans_eq
            (Padding.total (walshArity k) (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)))⟩ =
          ((schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card
              (componentBits k)).foldl
            (fun y p => FlatWalshNode.idealRow (walshArity k) p y)
            (fun n => value k (zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) n))) j.val) →
      ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) →
      let z : Fin (2 ^ k) → Record k := fun j =>
        traj.final ⟨j.val, j.isLt.trans_le ((Nat.le_add_right _ _).trans_eq
          (Padding.total (walshArity k) (walshBatchWidth_pos k) (by simpa using bits.card_le_univ)))⟩
      ‖recordArray (ι := Fin (2 ^ k)) (Odd.finish bits.card z) - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) payload j)))‖ ≤
        1 / (2 : ℝ) ^ (50 * k) := by
  obtain ⟨K, hK1, hregime⟩ := walshEmitted_parameterRegime 1 mPow 0
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk bits payload occ traj B d
    hB1 hB hd hsched hcontr hinit hexact hnorm
  have hkK : K ≤ k := (le_max_left ..).trans hk
  have hk1 : 1 ≤ k := (le_max_right ..).trans hk
  obtain ⟨hcount, hgain, hvol⟩ := hregime k hkK
  let m := extent (walshArity k) (walshBatchWidth k) k bits.card
  have hsel : bits.card ≤ k := by simpa using bits.card_le_univ
  have hA : 1 < walshArity k := by have := walshArity_ge_two k; omega
  have htot : 2 ^ k + PaddingHeader.extra (walshArity k) (walshBatchWidth k) k bits.card = m :=
    Padding.total (walshArity k) (walshBatchWidth_pos k) hsel
  have hle : 2 ^ k ≤ m := (Nat.le_add_right _ _).trans_eq htot
  have hm : m ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hcard : (Fintype.card (Fin m) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    have := hvol 1 m (by simp) hm
    simpa [Fintype.card_fin] using this
  let op := fun t => walshArrayOperator (traj.plan t)
  let seq := fun j => recordArray (walshArrayRecords traj.plan traj.initial j)
  have hInit : ‖seq 0‖ ≤ (2 : ℝ) ^ (13 * k) := by
    have h1 : ‖recordArray (ι := Unit × Fin m) (fun p => traj.initial p.2)‖ = ‖seq 0‖ := by
      have eq : WithLp.toLp 2 (fun j : Fin m =>
          recordArray (ι := Unit × Fin m) (fun p => traj.initial p.2) ((), j)) = seq 0 := by
        ext j; rfl
      rw [← norm_unitProd_eq _, eq]
    rw [← h1]
    have heq : (fun p : Unit × Fin m => traj.initial p.2) =
        fun p => zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) p.2.val := by
      funext p; exact hinit p.2
    rw [heq]
    calc
      _ ≤ ‖recordArray (ι := Fin (2 ^ k)) (gatherInput (gatherPerm bits) payload)‖ :=
        norm_recordArray_zeroAfter hle _
      _ = ‖recordArray (ι := Fin (2 ^ k)) payload‖ := norm_recordArray_gatherInput bits payload
      _ ≤ (2 : ℝ) ^ (13 * k) := hnorm
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) :=
    one_le_pow₀ (by norm_num)
  have hnb := nestedInterval_bounds op hA1 hB1 hsched.nestedInterval
  have hNle : (traj.steps : ℝ) ≤ (2 : ℝ) ^ k :=
    (Nat.cast_le.mpr hnb.1).trans (hcount B d hB hd)
  have hgainB := hgain (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) B d
    (by simpa [pow_one] using walshRectangleWordWidth_succ_le_batch k) hB hd
  have hgainAll : ∀ j ≤ traj.steps, ∀ i ≤ j, ‖exactInterval op i (j - i)‖ ≤ (2 : ℝ) ^ k := by
    intro j hj i hij
    have g := (hnb.2.2.2 i j hij hj).trans hgainB
    simpa [Nat.zero_add] using g
  have hfault : ∀ i < traj.steps, ‖seq i‖ ≤ (2 : ℝ) ^ (16 * k) →
      ‖seq (i + 1) - op i (seq i)‖ ≤ 1 / (2 : ℝ) ^ (69 * k) := by
    intro i hi hg
    have oneOp : ‖op i‖ ≤ (2 : ℝ) ^ k := by
      have b := hgainAll (i + 1) hi i (Nat.le_succ i)
      simpa [exactInterval, show i + 1 - i = 1 by omega] using b
    have hcoord : ∀ r : Fin m, ‖(seq (i + 1) - op i (seq i)) r‖ ≤ 1 / (2 : ℝ) ^ (70 * k) := by
      intro r
      have fits : ‖(op i (seq i)) r‖ ≤ (2 : ℝ) ^ (24 * k) := calc
        _ ≤ ‖op i (seq i)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖op i‖ * ‖seq i‖ := (op i).le_opNorm _
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (16 * k) := mul_le_mul oneOp hg (norm_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ (24 * k) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      let before := walshArrayRecords traj.plan traj.initial i
      change ‖value k ((traj.plan i r).rounded before) - (op i (seq i)) r‖ ≤ _
      have row : (op i (seq i)) r = (traj.plan i r).eval (seq i) := walshArrayOperator_apply _ _ _
      have hq := traj.valid i hi r
      generalize traj.plan i r = entry at row hq ⊢
      cases entry with
      | copy src =>
        rw [row]
        change ‖value k (before src) - value k (before src)‖ ≤ _
        rw [sub_self, norm_zero]
        positivity
      | mulAdd q src acc =>
        rw [row] at fits ⊢
        exact walshFixedPointMulAdd_accuracy q (before src) (before acc) hq
          (walshFixedPoint_headroom _ fits)
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ r : Fin m, ‖(seq (i + 1) - op i (seq i)) r‖ ^ 2
        ≤ ∑ _r : Fin m, (1 / (2 : ℝ) ^ (70 * k)) ^ 2 :=
          Finset.sum_le_sum (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord r) 2)
      _ = (Fintype.card (Fin m) : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ (2 * k) * (1 / (2 : ℝ) ^ (70 * k)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / (2 : ℝ) ^ (69 * k)) ^ 2 := by
          rw [div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul]
          have hpow : 70 * k * 2 = 2 * k + 69 * k * 2 := by omega
          rw [hpow, pow_add]
          field_simp
  have hmargin : (2 : ℝ) ^ (14 * k) + (traj.steps : ℝ) * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (69 * k))) ≤
      (2 : ℝ) ^ (16 * k) := by
    have h1 : (traj.steps : ℝ) * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (69 * k))) ≤ 1 / (2 : ℝ) ^ (67 * k) := by
      calc
        _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (69 * k))) :=
          mul_le_mul_of_nonneg_right hNle (by positivity)
        _ = 1 / (2 : ℝ) ^ (67 * k) := by
          rw [← mul_assoc, ← pow_add, show 69 * k = (k + k) + 67 * k by omega, pow_add]
          field_simp
          rw [pow_two, ← pow_add, ← pow_add]
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (67 * k) ≤ (2 : ℝ) ^ (14 * k) := by
      calc
        (1 : ℝ) / (2 : ℝ) ^ (67 * k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
        _ ≤ (2 : ℝ) ^ (14 * k) := one_le_pow₀ (by norm_num)
    have h3 : (2 : ℝ) ^ (14 * k) + (2 : ℝ) ^ (14 * k) ≤ (2 : ℝ) ^ (16 * k) := by
      rw [← two_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hexactBound : ∀ j ≤ traj.steps, ‖exactInterval op 0 j (seq 0)‖ ≤ (2 : ℝ) ^ (14 * k) := by
    intro j hj
    calc
      ‖exactInterval op 0 j (seq 0)‖ ≤ ‖exactInterval op 0 j‖ * ‖seq 0‖ := (exactInterval op 0 j).le_opNorm _
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (13 * k) :=
        mul_le_mul (by simpa using hgainAll j hj 0 (Nat.zero_le j)) hInit (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (14 * k) := by rw [← pow_add]; congr 1; omega
  have hgf := guardedInterval_fault_bound op seq traj.steps (K := (2 : ℝ) ^ k)
    (δ := 1 / (2 : ℝ) ^ (69 * k)) (M := (2 : ℝ) ^ (14 * k)) (R := (2 : ℝ) ^ (16 * k))
    (by positivity) (by positivity) hmargin hexactBound
    (fun j hj i hi => hgainAll j hj (i + 1) hi) hfault traj.steps le_rfl
  have herr67 : ‖seq traj.steps - exactInterval op 0 traj.steps (seq 0)‖ ≤ 1 / (2 : ℝ) ^ (67 * k) := by
    refine hgf.2.trans ?_
    calc
      (traj.steps : ℝ) * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (69 * k)))
        ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (69 * k))) :=
          mul_le_mul_of_nonneg_right hNle (by positivity)
      _ = 1 / (2 : ℝ) ^ (67 * k) := by
          rw [← mul_assoc, ← pow_add, show 69 * k = (k + k) + 67 * k by omega, pow_add]
          field_simp
          rw [pow_two, ← pow_add, ← pow_add]
  let z : Fin (2 ^ k) → Record k := fun j => traj.final ⟨j.val, j.isLt.trans_le hle⟩
  let u : ℕ → ℂ := fun n => value k (zeroAfter (2 ^ k) (lift (gatherInput (gatherPerm bits) payload)) n)
  let emb : Fin (2 ^ k) ↪ Fin m :=
    ⟨fun j => ⟨j.val, j.isLt.trans_le hle⟩, by
      intro a b h
      have h' := congrArg (fun x : Fin m => x.val) h
      exact Fin.ext h'⟩
  have hprior : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2 ^ k) =>
      ((schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card
        (componentBits k)).foldl (fun y p => FlatWalshNode.idealRow (walshArity k) p y) u) j.val)‖ ≤
      1 / (2 : ℝ) ^ (67 * k) := by
    have hproj : recordArray z - WithLp.toLp 2 (fun j : Fin (2 ^ k) =>
        ((schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k) k bits.card
          (componentBits k)).foldl (fun y p => FlatWalshNode.idealRow (walshArity k) p y) u) j.val) =
        WithLp.toLp 2 (fun j : Fin (2 ^ k) =>
          (seq traj.steps - exactInterval op 0 traj.steps (seq 0)) (emb j)) := by
      ext j
      change value k (traj.final (emb j)) - _ =
        value k (traj.final (emb j)) - exactInterval op 0 traj.steps (seq 0) (emb j)
      exact congrArg (fun v => value k (traj.final (emb j)) - v) (hexact j).symm
    rw [hproj]
    exact (norm_comp_embedding_le emb _).trans herr67
  have hguard : ‖recordArray z‖ ≤ (2 : ℝ) ^ (14 * k) := by
    have hunit : (1 : ℝ) / (2 : ℝ) ^ (67 * k) ≤ 1 :=
      (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have hex : ‖exactInterval op 0 traj.steps (seq 0)‖ ≤ (2 : ℝ) ^ (13 * k) := calc
      ‖exactInterval op 0 traj.steps (seq 0)‖
        ≤ ‖exactInterval op 0 traj.steps‖ * ‖seq 0‖ := (exactInterval op 0 traj.steps).le_opNorm _
      _ ≤ 1 * (2 : ℝ) ^ (13 * k) := mul_le_mul hcontr hInit (norm_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ (13 * k) := one_mul _
    have hseqN : ‖seq traj.steps‖ ≤ (2 : ℝ) ^ (14 * k) := calc
      ‖seq traj.steps‖
        ≤ ‖seq traj.steps - exactInterval op 0 traj.steps (seq 0)‖ +
            ‖exactInterval op 0 traj.steps (seq 0)‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + (2 : ℝ) ^ (13 * k) := add_le_add (herr67.trans hunit) hex
      _ ≤ (2 : ℝ) ^ (13 * k + 1) := by
          rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 13 * k)]
      _ ≤ (2 : ℝ) ^ (14 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hz_eq : recordArray z = WithLp.toLp 2 (fun j : Fin (2 ^ k) => seq traj.steps (emb j)) := by
      ext j; rfl
    rw [hz_eq]
    exact (norm_comp_embedding_le emb (seq traj.steps)).trans hseqN
  have hcomp := Odd.complete_error (walshArity k) (walshBatchWidth k) hA (walshBatchWidth_pos k)
    hsel (componentBits k) u z hguard hprior
  have huPrefix : (fun i : Fin (2 ^ k) => u i.val) =
      fun j => value k (gatherInput (gatherPerm bits) payload j) := by
    funext j; simp [u, zeroAfter, lift, j.isLt]
  rw [huPrefix] at hcomp
  have hbud : 1 / (2 : ℝ) ^ (55 * k) + 1 / (2 : ℝ) ^ (67 * k) ≤ 1 / (2 : ℝ) ^ (50 * k) := by
    have d (q : ℕ) (hq : 50 * k + 1 ≤ q) : 1 / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ (50 * k + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
    refine (add_le_add (d _ (by omega)) (d _ (by omega))).trans_eq ?_
    rw [pow_succ]; field_simp; ring
  exact hcomp.trans hbud

end AdaptiveTape

/-! ## Section 4: Asymptotic `tick` and `room` rates via `walshGroupedRates_of_le` -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter Asymptotics
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedCandidate
open OAI.Computability.NearSquareRoot.DigitPacking
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram

/-- The sum of base-`walshArity k` digits of `s / 2` is bounded by
`(Nat.log 2 k + 1) * (4 * walshBatchWidth k)` whenever `s ≤ k`. -/
theorem walshPieceDigits_sum_le {k s : ℕ} (hs : s ≤ k) :
    (∑ j : Fin (walshPieceDigits (walshArity k) s).length,
      (walshPieceDigits (walshArity k) s).get j) ≤
      (Nat.log 2 k + 1) * (4 * walshBatchWidth k) := by
  have hA2 : 2 ≤ walshArity k := walshArity_ge_two k
  have hA1 : 1 < walshArity k := by omega
  have hlen : (walshPieceDigits (walshArity k) s).length ≤ Nat.log 2 k + 1 := by
    by_cases h0 : s / 2 = 0
    · simp [walshPieceDigits, h0]
    · have hkpos : 0 < k := by omega
      have hlen_lt : (walshPieceDigits (walshArity k) s).length - 1 ≤ Nat.log 2 k := by
        have hlt := (Nat.lt_digits_length_iff hA1 (s / 2)).mp
          (show (walshPieceDigits (walshArity k) s).length - 1 <
            (walshPieceDigits (walshArity k) s).length by
              have hpos : 0 < (walshPieceDigits (walshArity k) s).length := by
                unfold walshPieceDigits
                rw [Nat.digits_len _ _ hA1 h0]
                exact Nat.succ_pos _
              omega)
        have h2pow : 2 ^ ((walshPieceDigits (walshArity k) s).length - 1) ≤ k := by
          calc
            2 ^ ((walshPieceDigits (walshArity k) s).length - 1)
              ≤ (walshArity k) ^ ((walshPieceDigits (walshArity k) s).length - 1) :=
                Nat.pow_le_pow_left hA2 _
            _ ≤ s / 2 := hlt
            _ ≤ k := by omega
        exact Nat.le_log_of_pow_le (by decide) h2pow
      omega
  have hterm : ∀ j : Fin (walshPieceDigits (walshArity k) s).length,
      (walshPieceDigits (walshArity k) s).get j ≤ 4 * walshBatchWidth k := by
    intro j
    have hlt : (walshPieceDigits (walshArity k) s).get j < walshArity k :=
      Nat.digits_lt_base hA1 (List.get_mem _ _)
    exact hlt.le.trans (walshArity_le_four_mul_batch k)
  calc
    ∑ j : Fin (walshPieceDigits (walshArity k) s).length,
        (walshPieceDigits (walshArity k) s).get j
      ≤ ∑ _j : Fin (walshPieceDigits (walshArity k) s).length, (4 * walshBatchWidth k) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (walshPieceDigits (walshArity k) s).length * (4 * walshBatchWidth k) := by simp
    _ ≤ (Nat.log 2 k + 1) * (4 * walshBatchWidth k) :=
        Nat.mul_le_mul_right _ hlen

private theorem walshRectangleSchedule_length_pos (k : ℕ) :
    1 ≤ (walshRectangleSchedule k).length := by
  let R : OAI.LinearAlgebra.FiniteFourier.ChargedRectangle
      (2 * walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k) :=
    ⟨⟨0, Nat.succ_pos _⟩, ⟨∅, by simp⟩, fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  have hmem : Sum.inl R ∈ walshRectangleSchedule k := by
    unfold walshRectangleSchedule
    exact List.mem_append_left _ (List.mem_map_of_mem (walshChargedRectangles_mem R))
  exact List.length_pos_of_mem hmem

/-- Every term of `walshGroupedRoom` is bounded by `walshGroupedTick` (with
`padC ≥ 2` and `padDeg ≥ 2`), so the workspace bound `G` inside `evenTime`
never exceeds a constant multiple of `walshGroupedTick`. -/
theorem walshGroupedRoom_le_tick (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow n : ℕ)
    (hC : 2 ≤ padC) (hD : 2 ≤ padDeg) :
    walshGroupedRoom p padC padDeg repairC repairDeg stackPow n ≤
      2 * walshGroupedTick p padC padDeg repairC repairDeg stackPow n := by
  let k := addressBits n
  unfold walshGroupedRoom walshGroupedTick
  have h1 : permutationArena p n ≤ fourierRowClock (fourierBatchClock p) (permutationArena p) n := by
    unfold fourierRowClock rawArena
    omega
  have h2 : walshScheduleScanSpace k ≤
      walshScheduleScanTime k + padC * (walshBatchWidth k + k + 1) ^ padDeg := by
    unfold walshScheduleScanSpace walshScheduleScanTime
    have hlenPos : 1 ≤ (walshRectangleSchedule k).length := walshRectangleSchedule_length_pos k
    have hscan : walshPackedScanSpace k ≤ (walshRectangleSchedule k).length * walshPackedScanTime k := by
      calc
        walshPackedScanSpace k ≤ walshPackedScanTime k := by unfold walshPackedScanTime; omega
        _ = 1 * walshPackedScanTime k := (Nat.one_mul _).symm
        _ ≤ (walshRectangleSchedule k).length * walshPackedScanTime k := Nat.mul_le_mul_right _ hlenPos
    have hdesc : walshRectangleDescriptorCoefficientBits k ≤
        padC * (walshBatchWidth k + k + 1) ^ padDeg := by
      rw [walshRectangleDescriptorCoefficientBits_eq]
      have ha := walshRectangleSchedule_length_le_twiceBatch k
      have hb := walshCoeffWidth_le_batch k
      have hbase : 1 ≤ walshBatchWidth k + k + 1 := by omega
      have h3 : walshBatchWidth k ≤ walshBatchWidth k + k + 1 := by omega
      calc
        (walshRectangleSchedule k).length * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)
          ≤ (2 * walshBatchWidth k) * walshBatchWidth k := Nat.mul_le_mul ha hb
        _ = 2 * walshBatchWidth k ^ 2 := by ring
        _ ≤ 2 * (walshBatchWidth k + k + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h3 2)
        _ ≤ padC * (walshBatchWidth k + k + 1) ^ padDeg :=
          Nat.mul_le_mul hC (Nat.pow_le_pow_right hbase hD)
    omega
  have h3 : Odd.volume k ≤ Odd.time k :=
    Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
  have hbase : permutationArena p n + walshScheduleScanSpace k +
      walshSpectralRepairCost repairC repairDeg k +
      padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.volume k ≤
      2 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
        walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
        padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.time k) := by
    omega
  calc
    ((Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow) *
        (permutationArena p n + walshScheduleScanSpace k +
          walshSpectralRepairCost repairC repairDeg k +
          padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.volume k)
      ≤ ((Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow) *
          (2 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.time k)) :=
        Nat.mul_le_mul_left _ hbase
    _ = 2 * (((Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow) *
          (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.time k)) := by ring

/-- Monotonicity of `walshGroupedTick` in `padC`, `padDeg`, `stackPow`. -/
theorem walshGroupedTick_mono (p : InterchangeProgram)
    {padC padC' padDeg padDeg' repairC repairDeg stackPow stackPow' : ℕ}
    (hC : padC ≤ padC') (hD : padDeg ≤ padDeg') (hS : stackPow ≤ stackPow') (n : ℕ) :
    walshGroupedTick p padC padDeg repairC repairDeg stackPow n ≤
      walshGroupedTick p padC' padDeg' repairC repairDeg stackPow' n := by
  unfold walshGroupedTick
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (walshBatchWidth_pos _) hS
  · have hpoly : padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg ≤
        padC' * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg' :=
      Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hD)
    omega

/-- Monotonicity of `walshGroupedRoom` in `padC`, `padDeg`, `stackPow`. -/
theorem walshGroupedRoom_mono (p : InterchangeProgram)
    {padC padC' padDeg padDeg' repairC repairDeg stackPow stackPow' : ℕ}
    (hC : padC ≤ padC') (hD : padDeg ≤ padDeg') (hS : stackPow ≤ stackPow') (n : ℕ) :
    walshGroupedRoom p padC padDeg repairC repairDeg stackPow n ≤
      walshGroupedRoom p padC' padDeg' repairC repairDeg stackPow' n := by
  unfold walshGroupedRoom
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (walshBatchWidth_pos _) hS
  · have hpoly : padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg ≤
        padC' * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ padDeg' :=
      Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hD)
    omega

/-- Clock of the grouped Walsh wrapper, before taking the maximum over
selector counts. The piece clock is indexed by the level in the agenda. -/
def walshWrapperTick (geomDeg geomConst d C J padDeg padConst : ℕ)
    (k s : ℕ) (clockAt : ℕ → ℕ) (arena : ℕ) : ℕ :=
  let A := walshArity k
  let W := walshBatchWidth k
  let w := componentBits k
  let filmSz := 2 ^ k * (4 * (w + 1) + 4) + 1
  let geomBudget := geomConst * (k + s + W + 1) ^ geomDeg
  let packetSize := (2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s + 1) + 1) + 1) + filmSz + 1
  let agendaPrice := C * (A + W + k + s + w + 1) ^ d
  let G := max agendaPrice (J * (agendaPrice + 1)) + arena
  let evenTime := 2 * (G + 1) + ∑ j : Fin (walshPieceDigits A s).length,
    (walshPieceDigits A s).get j * (clockAt j + G + 1)
  let padPrice := padConst * (A + W + k + s + 1) ^ padDeg + 2 * (A + W) + 8
  geomBudget + packetSize + (padPrice + evenTime + Odd.time k)

/-- Workspace of the grouped Walsh wrapper at one selector count. -/
def walshWrapperRoom (geomDeg geomConst d C J padDeg padConst : ℕ)
    (k s arena : ℕ) : ℕ :=
  let A := walshArity k
  let W := walshBatchWidth k
  let w := componentBits k
  let filmSz := 2 ^ k * (4 * (w + 1) + 4) + 1
  let geomBudget := geomConst * (k + s + W + 1) ^ geomDeg
  let packetSize := (2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s + 1) + 1) + 1) + filmSz + 1
  let agendaPrice := C * (A + W + k + s + w + 1) ^ d
  let G := max agendaPrice (J * (agendaPrice + 1)) + arena
  let padPrice := padConst * (A + W + k + s + 1) ^ padDeg + 2 * (A + W) + 8
  max (max (geomBudget + filmSz) (packetSize + packetSize)) (padPrice + G + Odd.volume k)

/-- Connect the exact clock and room expressions of `emittedWalshGroupedRunTask`
to `walshGroupedRates_of_le` whenever the piece-level `clockAt` and `arena` are
bounded by `walshGroupedTick` and `walshGroupedRoom`. -/
theorem emittedWalshGroupedRunTask_rates (p : InterchangeProgram)
    (geomDeg geomConst d C J padDeg padConst : ℕ)
    (padC₀ padDeg₀ repairC repairDeg stackPow₀ K_c K_a : ℕ)
    (s : ℕ → ℕ) (hs : ∀ n, s n ≤ addressBits n)
    (clockAt : ℕ → ℕ → ℕ) (arena : ℕ → ℕ)
    (hclock : ∀ᶠ n : ℕ in atTop, ∀ j,
      clockAt n j ≤ K_c * walshGroupedTick p padC₀ padDeg₀ repairC repairDeg stackPow₀ n)
    (harena : ∀ᶠ n : ℕ in atTop,
      arena n ≤ K_a * walshGroupedRoom p padC₀ padDeg₀ repairC repairDeg stackPow₀ n) :
    let tick (n : ℕ) := walshWrapperTick geomDeg geomConst d C J padDeg padConst
      (addressBits n) (s n) (clockAt n) (arena n)
    let room (n : ℕ) := walshWrapperRoom geomDeg geomConst d C J padDeg padConst
      (addressBits n) (s n) (arena n)
    (∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n : ℕ in atTop, (tick n : ℝ) ≤ sharpTime C' n) ∧
    (∃ S' : ℝ, 0 ≤ S' ∧ ∀ᶠ n : ℕ in atTop,
      (room n : ℝ) ≤ S' * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)) := by
  intro tick room
  let D := max (max padDeg₀ 2) (max (max geomDeg d) (max padDeg 1))
  let P_geom := geomConst * 2 ^ geomDeg
  let P_agenda := (J + 1) * (C * 105 ^ d + 1)
  let P_pad := padConst * 6 ^ padDeg + 20
  let padC := max padC₀ (max 2 (P_geom + P_agenda + P_pad + 30))
  let stackPow := stackPow₀ + 1
  -- We also need a factor for (Nat.log 2 k + 1) * (4 * W) multiplying walshGroupedTick,
  -- which increases the exponent of (Nat.log 2 k + 1) from 1 to 2;
  -- observe that Nat.log 2 k + 1 ≤ k + 1, or better: use walshSharpTime_of_multiplier directly
  -- on top of walshGroupedRates!
  -- Actually, even simpler: in `walshGroupedTick`, `stack` has `(Nat.log 2 k + 1) * W^stackPow`.
  -- For `room`, we compare directly to `walshGroupedRoom` (same `Nat.log 2 k + 1` factor!).
  -- For `tick`, `evenTime` has `(Nat.log 2 k + 1) * (4 * W) * walshGroupedTick`.
  -- And `Nat.log 2 k + 1` is absorbed by `walshSharpTime_of_multiplier`!
  -- Wait: `walshGroupedRates_of_le` gives `walshGroupedTick ≤ sharpTime C_0 n` and `walshGroupedRoom ≤ S_0 * n * X^(1/6)`.
  -- Even better: for large `k`, `Nat.log 2 k + 1`? Wait: `walshBatchWidth k` is NOT ≥ `Nat.log 2 k + 1`?
  -- Actually, `walshShiftCount k = 2^(6*(e+1)^2)` and `e = 2^(2/5 * log log k)`, which grows faster than `log k`!
  -- Even simpler: let's prove `walshGroupedRoom` directly via `walshGroupedRates_of_le`, AND
  -- for `tick` we can bound `Nat.log 2 k + 1` by `walshBatchWidth k`? Wait: let's check if
  -- `Nat.log 2 k + 1 ≤ walshBatchWidth k` eventually!
  -- Actually `e = 2^(2/5 * clog(clog(2+k)))`, so `6*(e+1)^2 ≥ clog(clog(2+k))` is NOT obviously ≥ `log_2(log_2 k)` without a lemma;
  -- whereas `walshSharpTime_of_multiplier` ALREADY absorbs `((Nat.log 2 k + 1) : ℝ) ^ 1` in 3 lines!
  -- AND we can STILL use `walshGroupedRates_of_le` for `room` and for the per-piece `clockAt` + `G`!
  obtain ⟨⟨C_g, hC_g, htick_g⟩, ⟨S_g, hS_g, hroom_g⟩⟩ :=
    walshGroupedRates p padC D repairC repairDeg stackPow
  have hpadC_ge : padC₀ ≤ padC := le_max_left ..
  have hpadC_2 : 2 ≤ padC := (le_max_left ..).trans (le_max_right ..)
  have hD_ge : padDeg₀ ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hD_2 : 2 ≤ D := (le_max_right ..).trans (le_max_left ..)
  have hstack_le : stackPow₀ ≤ stackPow := Nat.le_succ _
  have hcommon : ∀ᶠ n : ℕ in atTop,
      let k := addressBits n
      let A := walshArity k
      let W := walshBatchWidth k
      let w := componentBits k
      let filmSz := 2 ^ k * (4 * (w + 1) + 4) + 1
      let geomBudget := geomConst * (k + s n + W + 1) ^ geomDeg
      let packetSize := (2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1) + filmSz + 1
      let agendaPrice := C * (A + W + k + s n + w + 1) ^ d
      let G := max agendaPrice (J * (agendaPrice + 1)) + arena n
      let padPrice := padConst * (A + W + k + s n + 1) ^ padDeg + 2 * (A + W) + 8
      geomBudget ≤ walshGroupedRoom p padC D repairC repairDeg stackPow n ∧
      filmSz ≤ 385 * walshGroupedRoom p padC D repairC repairDeg stackPow n ∧
      packetSize ≤ 400 * walshGroupedRoom p padC D repairC repairDeg stackPow n ∧
      padPrice ≤ walshGroupedRoom p padC D repairC repairDeg stackPow n ∧
      G ≤ (K_a + 2) * walshGroupedRoom p padC D repairC repairDeg stackPow n := by
    filter_upwards [harena] with n ha
    let k := addressBits n
    let A := walshArity k
    let W := walshBatchWidth k
    let w := componentBits k
    let basePoly := W + k + 1
    have hbasePos : 1 ≤ basePoly := by dsimp [basePoly]; omega
    have hA_le : A ≤ 4 * W := walshArity_le_four_mul_batch k
    have hs_le : s n ≤ k := hs n
    have hw_eq : w = 96 * k + 4 := rfl
    have hstack1 : 1 ≤ (Nat.log 2 k + 1) * W ^ stackPow :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
    have hpoly_le_room : padC * basePoly ^ D ≤ walshGroupedRoom p padC D repairC repairDeg stackPow n := by
      unfold walshGroupedRoom
      calc
        padC * basePoly ^ D
          ≤ 1 * (permutationArena p n + walshScheduleScanSpace k +
              walshSpectralRepairCost repairC repairDeg k +
              padC * basePoly ^ D + Odd.volume k) := by dsimp [basePoly]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hstack1
    have hodd_le_room : Odd.volume k ≤ walshGroupedRoom p padC D repairC repairDeg stackPow n := by
      unfold walshGroupedRoom
      calc
        Odd.volume k
          ≤ 1 * (permutationArena p n + walshScheduleScanSpace k +
              walshSpectralRepairCost repairC repairDeg k +
              padC * basePoly ^ D + Odd.volume k) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hstack1
    have hodd_pos : 1 ≤ Odd.volume k := by
      unfold Odd.volume; exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
    have hgeom : geomConst * (k + s n + W + 1) ^ geomDeg ≤ padC * basePoly ^ D := by
      have h1 : k + s n + W + 1 ≤ 2 * basePoly := by dsimp [basePoly]; omega
      have h2 : (k + s n + W + 1) ^ geomDeg ≤ 2 ^ geomDeg * basePoly ^ geomDeg := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h1 _
      have h3 : geomDeg ≤ D := (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
      have h4 : P_geom ≤ padC := by dsimp [padC]; omega
      calc
        geomConst * (k + s n + W + 1) ^ geomDeg
          ≤ geomConst * (2 ^ geomDeg * basePoly ^ geomDeg) := Nat.mul_le_mul_left _ h2
        _ = P_geom * basePoly ^ geomDeg := by dsimp [P_geom]; ring
        _ ≤ padC * basePoly ^ D := Nat.mul_le_mul h4 (Nat.pow_le_pow_right hbasePos h3)
    have hfilm : 2 ^ k * (4 * (w + 1) + 4) + 1 ≤ 385 * Odd.volume k := by
      have hmul : 2 ^ k * (4 * (w + 1) + 4) ≤ 384 * Odd.volume k := by
        unfold Odd.volume
        have : 4 * (w + 1) + 4 ≤ 384 * (k + 1) := by omega
        calc
          2 ^ k * (4 * (w + 1) + 4) ≤ 2 ^ k * (384 * (k + 1)) := Nat.mul_le_mul_left _ this
          _ = 384 * (2 ^ k * (k + 1)) := by ring
      omega
    have hhdr : 2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1 + 1 ≤
        15 * basePoly ^ D := by
      have h1 : 2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1 + 1 ≤ 15 * basePoly := by
        dsimp [basePoly]; omega
      have h2 : basePoly ≤ basePoly ^ D := by
        simpa only [pow_one] using Nat.pow_le_pow_right hbasePos (show 1 ≤ D by omega)
      exact h1.trans (Nat.mul_le_mul_left 15 h2)
    have hpacket :
        (2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1) +
          (2 ^ k * (4 * (w + 1) + 4) + 1) + 1 ≤
          400 * walshGroupedRoom p padC D repairC repairDeg stackPow n := by
      have h15 : 15 * basePoly ^ D ≤ 15 * walshGroupedRoom p padC D repairC repairDeg stackPow n := by
        have : basePoly ^ D ≤ padC * basePoly ^ D := Nat.le_mul_of_pos_left _ (by omega)
        exact Nat.mul_le_mul_left 15 (this.trans hpoly_le_room)
      have h385 : 385 * Odd.volume k ≤ 385 * walshGroupedRoom p padC D repairC repairDeg stackPow n :=
        Nat.mul_le_mul_left 385 hodd_le_room
      omega
    have hpad : padConst * (A + W + k + s n + 1) ^ padDeg + 2 * (A + W) + 8 ≤ padC * basePoly ^ D := by
      have h1 : A + W + k + s n + 1 ≤ 6 * basePoly := by dsimp [basePoly]; omega
      have h2 : (A + W + k + s n + 1) ^ padDeg ≤ 6 ^ padDeg * basePoly ^ padDeg := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h1 _
      have h3 : padDeg ≤ D := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
      have h4 : 2 * (A + W) + 8 ≤ 20 * basePoly ^ D := by
        have hlin : 2 * (A + W) + 8 ≤ 20 * basePoly := by dsimp [basePoly]; omega
        have hpow : basePoly ≤ basePoly ^ D := by
          simpa only [pow_one] using Nat.pow_le_pow_right hbasePos (show 1 ≤ D by omega)
        exact hlin.trans (Nat.mul_le_mul_left 20 hpow)
      have h5 : P_pad ≤ padC := by dsimp [padC]; omega
      calc
        padConst * (A + W + k + s n + 1) ^ padDeg + 2 * (A + W) + 8
          ≤ padConst * (6 ^ padDeg * basePoly ^ padDeg) + 20 * basePoly ^ D := by
            have h2' := Nat.mul_le_mul_left padConst h2
            omega
        _ ≤ (padConst * 6 ^ padDeg) * basePoly ^ D + 20 * basePoly ^ D := by
            rw [← mul_assoc]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbasePos h3)) _
        _ = P_pad * basePoly ^ D := by dsimp [P_pad]; ring
        _ ≤ padC * basePoly ^ D := Nat.mul_le_mul_right _ h5
    have hagenda : max (C * (A + W + k + s n + w + 1) ^ d)
        (J * (C * (A + W + k + s n + w + 1) ^ d + 1)) ≤ padC * basePoly ^ D := by
      have h1 : A + W + k + s n + w + 1 ≤ 105 * basePoly := by dsimp [basePoly]; omega
      have h2 : (A + W + k + s n + w + 1) ^ d ≤ 105 ^ d * basePoly ^ d := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h1 _
      have h3 : d ≤ D := (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
      have h4 : C * (A + W + k + s n + w + 1) ^ d + 1 ≤ (C * 105 ^ d + 1) * basePoly ^ D := by
        have hbp : 1 ≤ basePoly ^ D := Nat.pow_pos hbasePos
        calc
          C * (A + W + k + s n + w + 1) ^ d + 1
            ≤ C * (105 ^ d * basePoly ^ d) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) 1
          _ ≤ (C * 105 ^ d) * basePoly ^ D + 1 * basePoly ^ D := by
              rw [← mul_assoc, Nat.one_mul]
              exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbasePos h3)) hbp
          _ = (C * 105 ^ d + 1) * basePoly ^ D := by ring
      have h5 : P_agenda ≤ padC := by dsimp [padC]; omega
      have h6 : (J + 1) * (C * (A + W + k + s n + w + 1) ^ d + 1) ≤ padC * basePoly ^ D := calc
        (J + 1) * (C * (A + W + k + s n + w + 1) ^ d + 1)
          ≤ (J + 1) * ((C * 105 ^ d + 1) * basePoly ^ D) := Nat.mul_le_mul_left _ h4
        _ = P_agenda * basePoly ^ D := by dsimp [P_agenda]; ring
        _ ≤ padC * basePoly ^ D := Nat.mul_le_mul_right _ h5
      apply max_le
      · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos J)).trans h6)
      · exact (Nat.mul_le_mul_right _ (Nat.le_succ J)).trans h6
    have ha' : arena n ≤ K_a * walshGroupedRoom p padC D repairC repairDeg stackPow n :=
      ha.trans (Nat.mul_le_mul_left K_a (walshGroupedRoom_mono p hpadC_ge hD_ge hstack_le n))
    refine ⟨hgeom.trans hpoly_le_room,
      hfilm.trans (Nat.mul_le_mul_left 385 hodd_le_room),
      hpacket, hpad.trans hpoly_le_room, ?_⟩
    have hag := hagenda.trans hpoly_le_room
    show max (C * (A + W + k + s n + w + 1) ^ d)
        (J * (C * (A + W + k + s n + w + 1) ^ d + 1)) + arena n ≤
        (K_a + 2) * walshGroupedRoom p padC D repairC repairDeg stackPow n
    refine (Nat.add_le_add hag ha').trans ?_
    rw [show (K_a + 2) * walshGroupedRoom p padC D repairC repairDeg stackPow n =
        (walshGroupedRoom p padC D repairC repairDeg stackPow n +
          K_a * walshGroupedRoom p padC D repairC repairDeg stackPow n) +
          walshGroupedRoom p padC D repairC repairDeg stackPow n from by ring]
    exact Nat.le_add_right _ _
  constructor
  · -- Time bound: apply `walshSharpTime_of_multiplier` with 1 copy of `(Nat.log 2 k + 1)`
    -- and 1 copy of `walshBatchWidth k` on top of `walshGroupedTick ≤ sharpTime C_g n`!
    let K_M : ℕ := 4 * (K_c + 2 * (K_a + 2) + 2) + 820 + 4 * (K_a + 2)
    apply walshSharpTime_of_multiplier tick (Nat.cast_nonneg K_M) hC_g 1 1 0
    filter_upwards [hcommon, hclock, htick_g] with n hc hclk htg
    obtain ⟨hgeom, _, hpack, hpad, hG⟩ := hc
    let k := addressBits n
    let A := walshArity k
    let W := walshBatchWidth k
    let T := walshGroupedTick p padC D repairC repairDeg stackPow n
    let R := walshGroupedRoom p padC D repairC repairDeg stackPow n
    have hRT : R ≤ 2 * T := walshGroupedRoom_le_tick p padC D repairC repairDeg stackPow n hpadC_2 hD_2
    have hTpos : 1 ≤ T := by
      unfold T walshGroupedTick
      have h1 : 1 ≤ (Nat.log 2 k + 1) * W ^ stackPow :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
      have h2 : 1 ≤ Odd.time k := by
        have hv : 1 ≤ Odd.volume k := by
          unfold Odd.volume; exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
        exact hv.trans (Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _))
      have hbase : 1 ≤ p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
          walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
          padC * (W + k + 1) ^ D + Odd.time k :=
        h2.trans (Nat.le_add_left _ _)
      simpa using Nat.mul_le_mul h1 hbase
    have hoddT : Odd.time k ≤ T := by
      unfold T walshGroupedTick
      have h1 : 1 ≤ (Nat.log 2 k + 1) * W ^ stackPow :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
      have h2 : Odd.time k ≤
          1 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ D + Odd.time k) := by omega
      exact h2.trans (Nat.mul_le_mul_right _ h1)
    have hGT : max (C * (A + W + k + s n + componentBits k + 1) ^ d)
        (J * (C * (A + W + k + s n + componentBits k + 1) ^ d + 1)) + arena n ≤
        (2 * (K_a + 2)) * T := by
      calc
        _ ≤ (K_a + 2) * R := hG
        _ ≤ (K_a + 2) * (2 * T) := Nat.mul_le_mul_left _ hRT
        _ = (2 * (K_a + 2)) * T := by ring
    have hsumDigits := walshPieceDigits_sum_le (hs n)
    have hclkT : ∀ j, clockAt n j ≤ K_c * T := fun j =>
      (hclk j).trans (Nat.mul_le_mul_left K_c (walshGroupedTick_mono p hpadC_ge hD_ge hstack_le n))
    have heven : ∑ j : Fin (walshPieceDigits A (s n)).length,
        (walshPieceDigits A (s n)).get j *
          (clockAt n j + (max (C * (A + W + k + s n + componentBits k + 1) ^ d)
            (J * (C * (A + W + k + s n + componentBits k + 1) ^ d + 1)) + arena n) + 1) ≤
        ((Nat.log 2 k + 1) * (4 * W)) * ((K_c + 2 * (K_a + 2) + 2) * T) := by
      calc
        _ ≤ ∑ j : Fin (walshPieceDigits A (s n)).length,
            (walshPieceDigits A (s n)).get j * ((K_c + 2 * (K_a + 2) + 2) * T) := by
              apply Finset.sum_le_sum
              intro j _
              apply Nat.mul_le_mul_left
              have h1 := hclkT j
              have h2 := hGT
              have hadd : (K_c + 2 * (K_a + 2) + 2) * T = K_c * T + 2 * (K_a + 2) * T + 2 * T := by ring
              omega
        _ = (∑ j : Fin (walshPieceDigits A (s n)).length, (walshPieceDigits A (s n)).get j) *
            ((K_c + 2 * (K_a + 2) + 2) * T) := (Finset.sum_mul ..).symm
        _ ≤ ((Nat.log 2 k + 1) * (4 * W)) * ((K_c + 2 * (K_a + 2) + 2) * T) :=
            Nat.mul_le_mul_right _ hsumDigits
    have hlogW : 1 ≤ (Nat.log 2 k + 1) * W :=
      Nat.mul_pos (Nat.succ_pos _) (walshBatchWidth_pos k)
    have hgeomT : geomConst * (k + s n + W + 1) ^ geomDeg ≤ 2 * T := hgeom.trans hRT
    have hpackT : (2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1) +
        (2 ^ k * (4 * (componentBits k + 1) + 4) + 1) + 1 ≤ 800 * T := by
      calc
        _ ≤ 400 * R := hpack
        _ ≤ 400 * (2 * T) := Nat.mul_le_mul_left _ hRT
        _ = 800 * T := by ring
    have hpadT : padConst * (A + W + k + s n + 1) ^ padDeg + 2 * (A + W) + 8 ≤ 2 * T :=
      hpad.trans hRT
    have htick_nat : tick n ≤ K_M * ((Nat.log 2 k + 1) * W) * T := by
      have hY : T ≤ ((Nat.log 2 k + 1) * W) * T := Nat.le_mul_of_pos_left T hlogW
      have hmain : 807 * T + 4 * (K_a + 2) * T ≤
          (820 + 4 * (K_a + 2)) * (((Nat.log 2 k + 1) * W) * T) := by
        rw [← Nat.add_mul]
        refine (Nat.mul_le_mul_right T (by omega :
          807 + 4 * (K_a + 2) ≤ 820 + 4 * (K_a + 2))).trans ?_
        exact Nat.mul_le_mul_left _ hY
      have hstep : (2 * T + 800 * T) +
          ((2 * T + ((4 * (K_a + 2) * T + 2 * T) +
            ((Nat.log 2 k + 1) * (4 * W)) * ((K_c + 2 * (K_a + 2) + 2) * T))) + T) ≤
          807 * T + 4 * (K_a + 2) * T +
            4 * (K_c + 2 * (K_a + 2) + 2) * (((Nat.log 2 k + 1) * W) * T) := by
        rw [show ((Nat.log 2 k + 1) * (4 * W)) * ((K_c + 2 * (K_a + 2) + 2) * T) =
          4 * (K_c + 2 * (K_a + 2) + 2) * (((Nat.log 2 k + 1) * W) * T) from by ring]
        omega
      have hfin : 807 * T + 4 * (K_a + 2) * T +
          4 * (K_c + 2 * (K_a + 2) + 2) * (((Nat.log 2 k + 1) * W) * T) ≤
          K_M * ((Nat.log 2 k + 1) * W) * T := by
        refine (Nat.add_le_add_right hmain _).trans (le_of_eq ?_)
        dsimp only [K_M]
        ring
      have h2G : 2 * ((max (C * (A + W + k + s n + componentBits k + 1) ^ d)
          (J * (C * (A + W + k + s n + componentBits k + 1) ^ d + 1)) + arena n) + 1) ≤
          4 * (K_a + 2) * T + 2 * T := by
        have : 2 * (2 * (K_a + 2) * T) = 4 * (K_a + 2) * T := by ring
        omega
      dsimp only [tick]
      change geomConst * (k + s n + W + 1) ^ geomDeg +
        ((2 * A + 1 + (2 * W + 1) + 1 + (2 * k + 1 + (2 * s n + 1) + 1) + 1) +
          (2 ^ k * (4 * (componentBits k + 1) + 4) + 1) + 1) +
        ((padConst * (A + W + k + s n + 1) ^ padDeg + 2 * (A + W) + 8) +
          (2 * ((max (C * (A + W + k + s n + componentBits k + 1) ^ d)
            (J * (C * (A + W + k + s n + componentBits k + 1) ^ d + 1)) + arena n) + 1) +
            ∑ j : Fin (walshPieceDigits A (s n)).length,
              (walshPieceDigits A (s n)).get j *
                (clockAt n j + (max (C * (A + W + k + s n + componentBits k + 1) ^ d)
                  (J * (C * (A + W + k + s n + componentBits k + 1) ^ d + 1)) + arena n) + 1)) +
          Odd.time k) ≤ _
      refine (Nat.add_le_add (Nat.add_le_add hgeomT hpackT)
        (Nat.add_le_add (Nat.add_le_add hpadT (Nat.add_le_add h2G heven)) hoddT)).trans ?_
      exact hstep.trans hfin
    have htickR : (tick n : ℝ) ≤ (K_M : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) * (W : ℝ) * (T : ℝ) := by
      have hcast : ((K_M * ((Nat.log 2 k + 1) * W) * T : ℕ) : ℝ) =
          (K_M : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) * (W : ℝ) * (T : ℝ) := by
        push_cast; ring
      rw [← hcast]
      exact_mod_cast htick_nat
    simp only [pow_one, pow_zero, mul_one]
    exact htickR.trans (mul_le_mul_of_nonneg_left htg (by positivity))
  · -- Space bound: directly via `walshGroupedRates_of_le`!
    exact (walshGroupedRates_of_le p padC D repairC repairDeg stackPow
      (fun n => walshGroupedTick p padC D repairC repairDeg stackPow n) room 1 (804 + K_a)
      (Eventually.of_forall (fun n => by simp))
      (by
        filter_upwards [hcommon] with n hc
        obtain ⟨hgeom, hfilm, hpack, hpad, hG⟩ := hc
        let R := walshGroupedRoom p padC D repairC repairDeg stackPow n
        have hoddR : Odd.volume (addressBits n) ≤ R := by
          unfold R walshGroupedRoom
          have h1 : 1 ≤ (Nat.log 2 (addressBits n) + 1) * walshBatchWidth (addressBits n) ^ stackPow :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos _))
          calc
            Odd.volume (addressBits n)
              ≤ 1 * (permutationArena p n + walshScheduleScanSpace (addressBits n) +
                  walshSpectralRepairCost repairC repairDeg (addressBits n) +
                  padC * (walshBatchWidth (addressBits n) + addressBits n + 1) ^ D +
                  Odd.volume (addressBits n)) := by omega
            _ ≤ _ := Nat.mul_le_mul_right _ h1
        dsimp only [room, R] at hgeom hfilm hpack hpad hG hoddR ⊢
        have hRw : (804 + K_a) * walshGroupedRoom p padC D repairC repairDeg stackPow n =
            804 * walshGroupedRoom p padC D repairC repairDeg stackPow n +
              K_a * walshGroupedRoom p padC D repairC repairDeg stackPow n := by ring
        have h2 : (K_a + 2) * walshGroupedRoom p padC D repairC repairDeg stackPow n =
            K_a * walshGroupedRoom p padC D repairC repairDeg stackPow n +
              2 * walshGroupedRoom p padC D repairC repairDeg stackPow n := by ring
        rw [h2] at hG
        rw [hRw]
        refine max_le (max_le ?_ ?_) ?_ <;> omega)).2

/-- Both directions and all Walsh rows may share width-only budgets even
though the number of selected bits varies with the row. In each rate proof
use an arbitrary maximizing selector; no monotonicity of the digit-sum
agenda clock in the selector count is required. -/
theorem emittedWalshGroupedRunTask_width_rates (p : InterchangeProgram)
    (geomDeg geomConst d C J padDeg padConst : ℕ)
    (padC padDeg₀ repairC repairDeg stackPow K_c K_a : ℕ)
    (clockAt : (n : ℕ) → Fin (addressBits n + 1) → ℕ → ℕ)
    (arena : (n : ℕ) → Fin (addressBits n + 1) → ℕ)
    (hclock : ∀ᶠ n : ℕ in atTop, ∀ s j,
      clockAt n s j ≤ K_c * walshGroupedTick p padC padDeg₀ repairC repairDeg stackPow n)
    (harena : ∀ᶠ n : ℕ in atTop, ∀ s,
      arena n s ≤ K_a * walshGroupedRoom p padC padDeg₀ repairC repairDeg stackPow n) :
    let tick := widthBudget addressBits (fun n s =>
      walshWrapperTick geomDeg geomConst d C J padDeg padConst (addressBits n) s
        (clockAt n s) (arena n s))
    let room := widthBudget addressBits (fun n s =>
      walshWrapperRoom geomDeg geomConst d C J padDeg padConst (addressBits n) s (arena n s))
    (∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n : ℕ in atTop, (tick n : ℝ) ≤ sharpTime C' n) ∧
    (∃ S' : ℝ, 0 ≤ S' ∧ ∀ᶠ n : ℕ in atTop, (room n : ℝ) ≤
      S' * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ)) := by
  have rates (s : (n : ℕ) → Fin (addressBits n + 1)) :=
    emittedWalshGroupedRunTask_rates p geomDeg geomConst d C J padDeg padConst
      padC padDeg₀ repairC repairDeg stackPow K_c K_a (fun n => (s n).val)
      (fun n => Nat.le_of_lt_succ (s n).isLt) (fun n => clockAt n (s n)) (fun n => arena n (s n))
      (hclock.mono (fun n hn => hn (s n))) (harena.mono (fun n hn => hn (s n)))
  constructor
  · exact widthBudget_property addressBits
      (fun n s => walshWrapperTick geomDeg geomConst d C J padDeg padConst (addressBits n) s
        (clockAt n s) (arena n s))
      (fun f => ∃ U : ℝ, 0 < U ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ sharpTime U n)
      (fun s => (rates s).1)
  · exact widthBudget_property addressBits
      (fun n s => walshWrapperRoom geomDeg geomConst d C J padDeg padConst (addressBits n) s (arena n s))
      (fun f => ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤
        U * (n : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ))
      (fun s => (rates s).2)

/-- Compile a shared piece command to a bounded task with width-only budgets.
All roots in the family use the same command, but can have different selector
counts and record streams at the same width. The stated bounds on the piece
clock and arena must hold uniformly for those roots. -/
theorem emittedWalshGroupedTask_widthBudget (p : InterchangeProgram)
    {I : Type} (n : I → ℕ) (s : (i : I) → Fin (addressBits (n i) + 1))
    (x : (i : I) → ℕ → Record (addressBits (n i)))
    (occ : ∀ i, PaddingHeader.extra (walshArity (addressBits (n i)))
      (walshBatchWidth (addressBits (n i))) (addressBits (n i)) (s i).val ≤ 2 ^ addressBits (n i))
    (c : WalshPieceStepContract (fun i => addressBits (n i)) (fun i => (s i).val) x)
    (padC padDeg repairC repairDeg stackPow K_c K_a : ℕ)
    (clockAt : (v : ℕ) → Fin (addressBits v + 1) → ℕ → ℕ)
    (arena : (v : ℕ) → Fin (addressBits v + 1) → ℕ)
    (hc : ∀ i j, c.clockAt i j ≤ clockAt (n i) (s i) j)
    (ha : ∀ i, c.arena i ≤ arena (n i) (s i))
    (hclock : ∀ᶠ v : ℕ in atTop, ∀ t j,
      clockAt v t j ≤ K_c * walshGroupedTick p padC padDeg repairC repairDeg stackPow v)
    (harena : ∀ᶠ v : ℕ in atTop, ∀ t,
      arena v t ≤ K_a * walshGroupedRoom p padC padDeg repairC repairDeg stackPow v) :
    ∃ tick room : ℕ → ℕ,
      OAI.Computability.NearSquareRoot.Space.BoundedTask (tick ∘ n) (room ∘ n)
        (fun i => send ((tally (addressBits (n i)), tally (s i).val),
          Pieces.words (2 ^ addressBits (n i)) (x i)))
        (fun i => send (Odd.words (c.result i))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, (tick v : ℝ) ≤ sharpTime C v) ∧
      (∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ v : ℕ in atTop, (room v : ℝ) ≤
        S * (v : ℝ) * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨gd, gc, d, C, J, pd, pc, run⟩ := emittedWalshGroupedTask_of_pieceStep
  let k i := addressBits (n i)
  let T v (t : Fin (addressBits v + 1)) :=
    walshWrapperTick gd gc d C J pd pc (addressBits v) t (clockAt v t) (arena v t)
  let R v (t : Fin (addressBits v + 1)) :=
    walshWrapperRoom gd gc d C J pd pc (addressBits v) t (arena v t)
  have rates := emittedWalshGroupedRunTask_width_rates p gd gc d C J pd pc
    padC padDeg repairC repairDeg stackPow K_c K_a clockAt arena hclock harena
  use widthBudget addressBits T, widthBudget addressBits R
  refine ⟨?_, rates⟩
  have task := run k (fun i => (s i).val) x (fun i => Nat.le_of_lt_succ (s i).isLt) occ c
  refine task.mono (fun i => ?_) (fun i => ?_)
  · refine Nat.le_trans ?_ (le_widthBudget addressBits T (n i) (s i))
    dsimp only [T, walshWrapperTick, k]
    simp only [size_prod, size_tally, tally_length, Pieces.words_size]
    gcongr <;> first
    | exact ha i
    | exact hc i _
    | apply Finset.sum_le_sum
      intro j _
      gcongr <;> first | exact ha i | exact hc i _
  · refine Nat.le_trans ?_ (le_widthBudget addressBits R (n i) (s i))
    dsimp only [R, walshWrapperRoom, k]
    simp only [size_prod, size_tally, tally_length, Pieces.words_size]
    gcongr <;> exact ha i

/-- Bound the explicit `nodeClock` and `nodeArena` produced by
`walshPieceNode_stepContract` by constant multiples of `walshGroupedTick` and
`walshGroupedRoom`, assuming the wire producer, inner stage, and repair scale
fit within the same grouped budget. -/
theorem walshPieceNode_clockAt_arena_le_grouped (p : InterchangeProgram)
    (repairC repairDeg repairOutJ : ℕ)
    (padC₀ padDeg₀ stackPow₀ K_w K_i : ℕ)
    (s : ℕ → ℕ) (hs : ∀ n, s n ≤ addressBits n)
    (hocc : ∀ᶠ n : ℕ in atTop,
      PaddingHeader.extra (walshArity (addressBits n)) (walshBatchWidth (addressBits n))
        (addressBits n) (s n) ≤ 2 ^ addressBits n)
    (repairScaleBound : ℕ → ℕ)
    (hrepScale : ∀ᶠ n : ℕ in atTop,
      repairScaleBound n ≤
        walshRepairBankScale (addressBits n) +
          walshBatchWidth (addressBits n) * (addressBits n + 1) + addressBits n)
    (wireTime innerTime : ℕ → ℕ → ℕ) (wireSpace innerSpace : ℕ → ℕ)
    (hwt : ∀ᶠ n : ℕ in atTop, ∀ lvl,
      wireTime n lvl ≤ K_w * walshGroupedTick p padC₀ padDeg₀ repairC repairDeg stackPow₀ n)
    (hit : ∀ᶠ n : ℕ in atTop, ∀ lvl,
      innerTime n lvl ≤ K_i * walshGroupedTick p padC₀ padDeg₀ repairC repairDeg stackPow₀ n)
    (hws : ∀ᶠ n : ℕ in atTop,
      wireSpace n ≤ K_w * walshGroupedRoom p padC₀ padDeg₀ repairC repairDeg stackPow₀ n)
    (his : ∀ᶠ n : ℕ in atTop,
      innerSpace n ≤ K_i * walshGroupedRoom p padC₀ padDeg₀ repairC repairDeg stackPow₀ n) :
    let nodeClock (n : ℕ) (lvl : ℕ) :=
      let k := addressBits n
      let m := extent (walshArity k) (walshBatchWidth k) k (s n)
      let vol := m * (384 * k + 24) + 1
      let wireSz := 250 * (k + 1)
      let repBud := repairC * (repairScaleBound n + 1) ^ repairDeg
      let repOut := repairOutJ * (repairScaleBound n + repBud + 1)
      let b := 2 * walshRectangleWordWidth (walshHalfLabels k) + 1
      let width := 770 * k + 54
      let scanTime := 16 * vol + m * (16384 * (width * b))
      wireTime n lvl + innerTime n lvl + repBud + scanTime +
        16 * (wireSz + repairScaleBound n + repOut + vol + 1)
    let nodeArena (n : ℕ) :=
      let k := addressBits n
      let m := extent (walshArity k) (walshBatchWidth k) k (s n)
      let vol := m * (384 * k + 24) + 1
      let wireSz := 250 * (k + 1)
      let repBud := repairC * (repairScaleBound n + 1) ^ repairDeg
      let repOut := repairOutJ * (repairScaleBound n + repBud + 1)
      let width := 770 * k + 54
      let scanSpace := 11 * vol + 16384 * width
      wireSpace n + innerSpace n + repBud + scanSpace +
        16 * (wireSz + repairScaleBound n + repOut + vol + 1)
    ∃ (padC padDeg Kₜ Kₛ : ℕ),
      (∀ᶠ n : ℕ in atTop, ∀ lvl,
        nodeClock n lvl ≤ Kₜ * walshGroupedTick p padC padDeg repairC repairDeg stackPow₀ n) ∧
      (∀ᶠ n : ℕ in atTop,
        nodeArena n ≤ Kₛ * walshGroupedRoom p padC padDeg repairC repairDeg stackPow₀ n) := by
  intro nodeClock nodeArena
  let padC := max padC₀ 260
  let padDeg := max padDeg₀ 2
  let K_common := 32 * repairOutJ + 90
  refine ⟨padC, padDeg, K_w + K_i + K_common + 20, K_w + K_i + K_common + 20, ?_, ?_⟩
  · filter_upwards [hocc, hrepScale, hwt, hit,
      addressBits_tendsto_atTop.eventually walshRectangleCoefficientWidth_fits]
      with n ho hrep hwt_n hit_n hfit lvl
    let k := addressBits n
    let W := walshBatchWidth k
    let m := extent (walshArity k) W k (s n)
    let T := walshGroupedTick p padC padDeg repairC repairDeg stackPow₀ n
    have hstack1 : 1 ≤ (Nat.log 2 k + 1) * W ^ stackPow₀ :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
    have hpolyT : padC * (W + k + 1) ^ padDeg ≤ T := by
      unfold T walshGroupedTick
      have h0 : padC * (W + k + 1) ^ padDeg ≤
          1 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.time k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hrepT : walshSpectralRepairCost repairC repairDeg k ≤ T := by
      unfold T walshGroupedTick
      have h0 : walshSpectralRepairCost repairC repairDeg k ≤
          1 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.time k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hscanT : walshScheduleScanTime k ≤ T := by
      unfold T walshGroupedTick
      have h0 : walshScheduleScanTime k ≤
          1 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.time k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hoddT : Odd.time k ≤ T := by
      unfold T walshGroupedTick
      have h0 : Odd.time k ≤
          1 * (p.time k + fourierRowClock (fourierBatchClock p) (permutationArena p) n +
            walshScheduleScanTime k + walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.time k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hTpos : 1 ≤ T := by
      have hv : 1 ≤ Odd.volume k := by
        unfold Odd.volume; exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
      exact (hv.trans (Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _))).trans hoddT
    have hm : m ≤ 2 * 2 ^ k := by
      have htot := Padding.total (walshArity k) (walshBatchWidth_pos k) (hs n)
      dsimp only [m, W, k] at htot ho ⊢
      simp only [extent] at htot ⊢
      omega
    have hvol : m * (384 * k + 24) + 1 ≤ walshPackedScanVolume k := by
      unfold walshPackedScanVolume
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
    have hvol_le_scan : walshPackedScanVolume k ≤ walshPackedScanTime k := by
      unfold walshPackedScanTime walshPackedScanSpace
      omega
    have hlenPos : 1 ≤ (walshRectangleSchedule k).length := walshRectangleSchedule_length_pos k
    have hps_le_T : walshPackedScanTime k ≤ T := by
      have h1 : walshPackedScanTime k ≤ walshScheduleScanTime k := by
        unfold walshScheduleScanTime
        exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hlenPos)
      exact h1.trans hscanT
    have hvolT : m * (384 * k + 24) + 1 ≤ T := (hvol.trans hvol_le_scan).trans hps_le_T
    have hwireT : 250 * (k + 1) ≤ T := by
      have hbase : 1 ≤ W + k + 1 := by omega
      have h1 : 250 * (k + 1) ≤ padC * (W + k + 1) ^ padDeg := by
        have hp : W + k + 1 ≤ (W + k + 1) ^ padDeg := by
          simpa only [pow_one] using Nat.pow_le_pow_right hbase (show 1 ≤ padDeg by dsimp [padDeg]; omega)
        calc
          250 * (k + 1) ≤ 250 * (W + k + 1) := by omega
          _ ≤ padC * (W + k + 1) := Nat.mul_le_mul_right _ (by dsimp [padC]; omega)
          _ ≤ padC * (W + k + 1) ^ padDeg := Nat.mul_le_mul_left _ hp
      exact h1.trans hpolyT
    have hrsT : repairScaleBound n + 1 ≤ T := by
      have h1 : walshRepairBankScale k ≤ 2 * W := walshRepairBankScale_le_twiceBatch k
      have h2 : repairScaleBound n + 1 ≤ 3 * (W + k + 1) ^ 2 := by
        have hmul : W * (k + 1) ≤ (W + k + 1) ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        have hlin : 2 * W + k + 1 ≤ 2 * (W + k + 1) ^ 2 := by
          have : W + k + 1 ≤ (W + k + 1) ^ 2 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ W + k + 1) (by decide : 1 ≤ 2)
          omega
        change repairScaleBound n ≤ walshRepairBankScale k + W * (k + 1) + k at hrep
        omega
      have h3 : 3 * (W + k + 1) ^ 2 ≤ padC * (W + k + 1) ^ padDeg :=
        Nat.mul_le_mul (by dsimp [padC]; omega) (Nat.pow_le_pow_right (by omega) (le_max_right ..))
      exact (h2.trans h3).trans hpolyT
    have hrepBudT : repairC * (repairScaleBound n + 1) ^ repairDeg ≤ T := by
      have h1 : repairC * (repairScaleBound n + 1) ^ repairDeg ≤ walshSpectralRepairCost repairC repairDeg k := by
        unfold walshSpectralRepairCost
        change repairC * (repairScaleBound n + 1) ^ repairDeg ≤
          repairC * (walshRepairBankScale k + W * (k + 1) + k + 1) ^ repairDeg
        change repairScaleBound n ≤ walshRepairBankScale k + W * (k + 1) + k at hrep
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      exact h1.trans hrepT
    have hrepOutT : repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) ≤
        2 * repairOutJ * T := by
      have : repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1 ≤ 2 * T := by omega
      calc
        _ ≤ repairOutJ * (2 * T) := Nat.mul_le_mul_left _ this
        _ = 2 * repairOutJ * T := by ring
    have hscanStepT : 16 * (m * (384 * k + 24) + 1) +
        m * (16384 * ((770 * k + 54) * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1))) ≤
        20 * T := by
      have hw_le : 770 * k + 54 ≤ 2 * walshPackedScanWidth k := by
        unfold walshPackedScanWidth; omega
      have hmul_le : m * (16384 * ((770 * k + 54) * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1))) ≤
          2 * (2 * 2 ^ k * (16384 * (walshPackedScanWidth k *
            (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)))) := by
        have h1 : (770 * k + 54) * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) ≤
            2 * (walshPackedScanWidth k * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ hw_le
        calc
          _ ≤ (2 * 2 ^ k) * (16384 * (2 * (walshPackedScanWidth k *
              (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)))) :=
            Nat.mul_le_mul hm (Nat.mul_le_mul_left _ h1)
          _ = _ := by ring
      have h2 : 2 * 2 ^ k * (16384 * (walshPackedScanWidth k *
          (2 * walshRectangleWordWidth (walshHalfLabels k) + 1))) ≤ walshPackedScanTime k := by
        unfold walshPackedScanTime; omega
      have h3 : m * (16384 * ((770 * k + 54) * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1))) ≤
          2 * T := hmul_le.trans (Nat.mul_le_mul_left 2 (h2.trans hps_le_T))
      omega
    have hwt' : wireTime n lvl ≤ K_w * T :=
      (hwt_n lvl).trans (Nat.mul_le_mul_left _ (walshGroupedTick_mono p (le_max_left ..) (le_max_left ..) le_rfl n))
    have hit' : innerTime n lvl ≤ K_i * T :=
      (hit_n lvl).trans (Nat.mul_le_mul_left _ (walshGroupedTick_mono p (le_max_left ..) (le_max_left ..) le_rfl n))
    have hK : (K_w + K_i + K_common + 20) * T =
        K_w * T + K_i * T + 16 * (2 * repairOutJ * T) + 90 * T + 20 * T := by
      dsimp only [K_common]; ring
    change wireTime n lvl + innerTime n lvl + repairC * (repairScaleBound n + 1) ^ repairDeg +
      (16 * (m * (384 * k + 24) + 1) +
        m * (16384 * ((770 * k + 54) * (2 * walshRectangleWordWidth (walshHalfLabels k) + 1)))) +
      16 * (250 * (k + 1) + repairScaleBound n +
        repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) +
        (m * (384 * k + 24) + 1) + 1) ≤ (K_w + K_i + K_common + 20) * T
    have h16 : 16 * (250 * (k + 1) + repairScaleBound n +
        repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) +
        (m * (384 * k + 24) + 1) + 1) ≤ 16 * (2 * repairOutJ * T) + 64 * T := by
      omega
    omega
  · filter_upwards [hocc, hrepScale, hws, his] with n ho hrep hws_n his_n
    let k := addressBits n
    let W := walshBatchWidth k
    let m := extent (walshArity k) W k (s n)
    let R := walshGroupedRoom p padC padDeg repairC repairDeg stackPow₀ n
    have hstack1 : 1 ≤ (Nat.log 2 k + 1) * W ^ stackPow₀ :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
    have hpolyR : padC * (W + k + 1) ^ padDeg ≤ R := by
      unfold R walshGroupedRoom
      have h0 : padC * (W + k + 1) ^ padDeg ≤
          1 * (permutationArena p n + walshScheduleScanSpace k +
            walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.volume k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hrepR : walshSpectralRepairCost repairC repairDeg k ≤ R := by
      unfold R walshGroupedRoom
      have h0 : walshSpectralRepairCost repairC repairDeg k ≤
          1 * (permutationArena p n + walshScheduleScanSpace k +
            walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.volume k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hscanR : walshScheduleScanSpace k ≤ R := by
      unfold R walshGroupedRoom
      have h0 : walshScheduleScanSpace k ≤
          1 * (permutationArena p n + walshScheduleScanSpace k +
            walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.volume k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hoddR : Odd.volume k ≤ R := by
      unfold R walshGroupedRoom
      have h0 : Odd.volume k ≤
          1 * (permutationArena p n + walshScheduleScanSpace k +
            walshSpectralRepairCost repairC repairDeg k +
            padC * (W + k + 1) ^ padDeg + Odd.volume k) := by omega
      exact h0.trans (Nat.mul_le_mul_right _ hstack1)
    have hRpos : 1 ≤ R := by
      have hv : 1 ≤ Odd.volume k := by
        unfold Odd.volume; exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
      exact hv.trans hoddR
    have hm : m ≤ 2 * 2 ^ k := by
      have htot := Padding.total (walshArity k) (walshBatchWidth_pos k) (hs n)
      dsimp only [m, W, k] at htot ho ⊢
      simp only [extent] at htot ⊢
      omega
    have hvol : m * (384 * k + 24) + 1 ≤ walshPackedScanVolume k := by
      unfold walshPackedScanVolume
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
    have hps_le_R : walshPackedScanSpace k ≤ R := by
      have h1 : walshPackedScanSpace k ≤ walshScheduleScanSpace k := by
        unfold walshScheduleScanSpace; omega
      exact h1.trans hscanR
    have hvolR : m * (384 * k + 24) + 1 ≤ R := by
      have h1 : walshPackedScanVolume k ≤ walshPackedScanSpace k := by
        unfold walshPackedScanSpace; omega
      exact (hvol.trans h1).trans hps_le_R
    have hwireR : 250 * (k + 1) ≤ R := by
      have hbase : 1 ≤ W + k + 1 := by omega
      have h1 : 250 * (k + 1) ≤ padC * (W + k + 1) ^ padDeg := by
        have hp : W + k + 1 ≤ (W + k + 1) ^ padDeg := by
          simpa only [pow_one] using Nat.pow_le_pow_right hbase (show 1 ≤ padDeg by dsimp [padDeg]; omega)
        calc
          250 * (k + 1) ≤ 250 * (W + k + 1) := by omega
          _ ≤ padC * (W + k + 1) := Nat.mul_le_mul_right _ (by dsimp [padC]; omega)
          _ ≤ padC * (W + k + 1) ^ padDeg := Nat.mul_le_mul_left _ hp
      exact h1.trans hpolyR
    have hrsR : repairScaleBound n + 1 ≤ R := by
      have h1 : walshRepairBankScale k ≤ 2 * W := walshRepairBankScale_le_twiceBatch k
      have h2 : repairScaleBound n + 1 ≤ 3 * (W + k + 1) ^ 2 := by
        have hmul : W * (k + 1) ≤ (W + k + 1) ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        have hlin : 2 * W + k + 1 ≤ 2 * (W + k + 1) ^ 2 := by
          have : W + k + 1 ≤ (W + k + 1) ^ 2 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ W + k + 1) (by decide : 1 ≤ 2)
          omega
        change repairScaleBound n ≤ walshRepairBankScale k + W * (k + 1) + k at hrep
        omega
      have h3 : 3 * (W + k + 1) ^ 2 ≤ padC * (W + k + 1) ^ padDeg :=
        Nat.mul_le_mul (by dsimp [padC]; omega) (Nat.pow_le_pow_right (by omega) (le_max_right ..))
      exact (h2.trans h3).trans hpolyR
    have hrepBudR : repairC * (repairScaleBound n + 1) ^ repairDeg ≤ R := by
      have h1 : repairC * (repairScaleBound n + 1) ^ repairDeg ≤ walshSpectralRepairCost repairC repairDeg k := by
        unfold walshSpectralRepairCost
        change repairC * (repairScaleBound n + 1) ^ repairDeg ≤
          repairC * (walshRepairBankScale k + W * (k + 1) + k + 1) ^ repairDeg
        change repairScaleBound n ≤ walshRepairBankScale k + W * (k + 1) + k at hrep
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      exact h1.trans hrepR
    have hrepOutR : repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) ≤
        2 * repairOutJ * R := by
      have : repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1 ≤ 2 * R := by omega
      calc
        _ ≤ repairOutJ * (2 * R) := Nat.mul_le_mul_left _ this
        _ = 2 * repairOutJ * R := by ring
    have hscanSpaceR : 11 * (m * (384 * k + 24) + 1) + 16384 * (770 * k + 54) ≤ 2 * R := by
      have hw_le : 770 * k + 54 ≤ 2 * walshPackedScanWidth k := by
        unfold walshPackedScanWidth; omega
      have h1 : 11 * (m * (384 * k + 24) + 1) ≤ 11 * walshPackedScanVolume k :=
        Nat.mul_le_mul_left 11 hvol
      have h2 : 16384 * (770 * k + 54) ≤ 2 * (16384 * walshPackedScanWidth k) := by
        calc
          16384 * (770 * k + 54) ≤ 16384 * (2 * walshPackedScanWidth k) := Nat.mul_le_mul_left _ hw_le
          _ = 2 * (16384 * walshPackedScanWidth k) := by ring
      have h3 : 11 * walshPackedScanVolume k + 2 * (16384 * walshPackedScanWidth k) ≤
          2 * walshPackedScanSpace k := by
        unfold walshPackedScanSpace
        omega
      exact (Nat.add_le_add h1 h2).trans (h3.trans (Nat.mul_le_mul_left 2 hps_le_R))
    have hws' : wireSpace n ≤ K_w * R :=
      hws_n.trans (Nat.mul_le_mul_left _ (walshGroupedRoom_mono p (le_max_left ..) (le_max_left ..) le_rfl n))
    have his' : innerSpace n ≤ K_i * R :=
      his_n.trans (Nat.mul_le_mul_left _ (walshGroupedRoom_mono p (le_max_left ..) (le_max_left ..) le_rfl n))
    have hK : (K_w + K_i + K_common + 20) * R =
        K_w * R + K_i * R + 16 * (2 * repairOutJ * R) + 90 * R + 20 * R := by
      dsimp only [K_common]; ring
    change wireSpace n + innerSpace n + repairC * (repairScaleBound n + 1) ^ repairDeg +
      (11 * (m * (384 * k + 24) + 1) + 16384 * (770 * k + 54)) +
      16 * (250 * (k + 1) + repairScaleBound n +
        repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) +
        (m * (384 * k + 24) + 1) + 1) ≤ (K_w + K_i + K_common + 20) * R
    have h16 : 16 * (250 * (k + 1) + repairScaleBound n +
        repairOutJ * (repairScaleBound n + repairC * (repairScaleBound n + 1) ^ repairDeg + 1) +
        (m * (384 * k + 24) + 1) + 1) ≤ 16 * (2 * repairOutJ * R) + 64 * R := by
      omega
    omega

end AdaptiveTape.MultiplierWorkDraft

#print axioms AdaptiveTape.concatSegments_schedule
#print axioms AdaptiveTape.walshArrayMulAddPlan_opNorm_of_width
#print axioms AdaptiveTape.walshPieceWire_liveTask
#print axioms AdaptiveTape.walshPieceNode_stepContract
#print axioms AdaptiveTape.walshPieceNode_trajectory_schedule
#print axioms AdaptiveTape.walshPieceNode_trajectory_error_eventual
#print axioms AdaptiveTape.walshPieceNode_oddFinish_error_eventual
#print axioms AdaptiveTape.MultiplierWorkDraft.walshPieceDigits_sum_le
#print axioms AdaptiveTape.MultiplierWorkDraft.walshGroupedRoom_le_tick
#print axioms AdaptiveTape.MultiplierWorkDraft.emittedWalshGroupedRunTask_rates
#print axioms AdaptiveTape.MultiplierWorkDraft.emittedWalshGroupedRunTask_width_rates
#print axioms AdaptiveTape.MultiplierWorkDraft.emittedWalshGroupedTask_widthBudget
#print axioms AdaptiveTape.MultiplierWorkDraft.walshPieceNode_clockAt_arena_le_grouped
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

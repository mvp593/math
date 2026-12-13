/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshCheckSolveStream
import AdaptiveWalshInverseMarkedActualRow

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Reference for the local solver inputs in ordinal order. The weighted and
plain packets are each shared across all ordinal specifications. -/
noncomputable def walshActualSolveKeys {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (N : ℕ) : List WalshCheckSolveInput :=
  let px := packet (WalshMomentPacket a W) s (fun l : Fin (walshRepairChecks k) =>
    Reached.applyAxes hw parent s (List.finRange (a+1))
      (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val))
  let p := packet (WalshMomentPacket a W) s (perDegreeConvertedRow hw (parent := parent) width x)
  List.ofFn fun n : Fin N =>
    walshPacketKeys ((tally k,List.ofFn (fun j => sign j == 1)),(tally n.val,(px,p)))

theorem walshActualSolveKeys_output {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (N : ℕ) :
    (walshActualSolveKeys hw parent width x sign N).map (walshCheckSolve part) =
      List.ofFn (fun n : Fin N => walshInverseSolverOutput part hw parent width x sign n.val) := by
  unfold walshActualSolveKeys
  rw [List.map_ofFn]
  rfl

structure WalshActualSolveJob where
  a : ℕ
  W : ℕ
  k : ℕ
  s : Shape
  hw : 0 < W
  parent : Plan (a+1) W W
  width : s.w = componentBits k
  x : Fin (walshShiftCount k) → Data s
  sign : Fin (walshQueryCount k) → ZMod 2
  N : ℕ
  B : ℕ
  fits : ∀ r ∈ walshActualSolveKeys hw parent width x sign N, walshCheckStreamScale r ≤ B

noncomputable def WalshActualSolveJob.input (p : WalshActualSolveJob) :=
  (walshActualSolveKeys p.hw p.parent p.width p.x p.sign p.N).map walshCheckStreamInput

noncomputable def WalshActualSolveJob.output (part : Bool) (p : WalshActualSolveJob) :=
  List.ofFn (fun n : Fin p.N => walshInverseSolverOutput part p.hw p.parent p.width p.x p.sign n.val)

/-- The streaming solver computes exactly the actual full pair at every
ordinal. Its input is prepared local data, not the source packet pair. -/
theorem walshActualSolveStream_bounded (part : Bool) :
    ∃ C e : ℕ, let b (p : WalshActualSolveJob) := C*(p.B+1)^e
    BoundedTask
      (fun p => size p.input + size (p.output part) + p.N*b p)
      (fun p => size p.input + size (p.output part) + b p)
      (fun p => send p.input) (fun p => send (p.output part)) := by
  obtain ⟨C,e,h⟩ := walshCheckSolveStream_bounded part
  let lift (p : WalshActualSolveJob) : { q : List WalshCheckSolveInput × ℕ //
      ∀ r ∈ q.1, walshCheckStreamScale r ≤ q.2 } :=
    ⟨(walshActualSolveKeys p.hw p.parent p.width p.x p.sign p.N,p.B),p.fits⟩
  refine ⟨C+1,e+1,(h.on lift).conform ?_ ?_ (fun _ => rfl) ?_⟩
  · intro p
    simp [lift, WalshActualSolveJob.input, WalshActualSolveJob.output, walshActualSolveKeys_output,
      show (walshActualSolveKeys p.hw p.parent p.width p.x p.sign p.N).length = p.N by
        simp [walshActualSolveKeys]]
  · intro p
    simp [lift, WalshActualSolveJob.input, WalshActualSolveJob.output, walshActualSolveKeys_output]
  · intro p
    simp [lift, WalshActualSolveJob.output, walshActualSolveKeys_output]

#print axioms walshActualSolveKeys_output
#print axioms walshActualSolveStream_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

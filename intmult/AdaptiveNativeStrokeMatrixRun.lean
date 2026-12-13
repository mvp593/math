/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDenseOrder
import AdaptiveNativeStrokeGridMatrix
import AdaptiveNativeStrokeBankJob
import AdaptiveNativeStrokeBlocks

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.LinearRows ReadyMint
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
local instance fieldPrime (u : BankJob) : Fact u.prime.Prime := ⟨(modulus_spec u.2.1 u.i).1⟩

abbrev Grid (u : BankJob) (A : Type) := Fin (Group.B u.H u.i).R → A → Cell u.H u.i

def bank (u : BankJob) {A : Type} (xs : List A) (x : u.Grid A) :=
  xs.map (fun a => (diagonal u.H u.i x a).code)

theorem matrixRun {A D : BankJob → Type} [∀ u, Fintype (A u)] [∀ u, Nonempty (A u)]
    [∀ u, Fintype (D u)] (xs : ∀ u, List (A u)) (perm : ∀ u, (xs u).Perm Finset.univ.toList)
    (width : Dom R (fun u => (xs u).length)) (ys : ∀ u, List (D u))
    (height : Dom R (fun u => (ys u).length))
    (op : ∀ u : BankJob, (A u → Fiber u.H u.i) → D u → Fiber u.H u.i)
    (coeff : ∀ u, D u → A u → ZMod u.prime)
    (linear : ∀ u x d k, op u x d k = ∑ a, coeff u d a * x a k) :
    Fast (fun z : Σ u : BankJob, u.Grid (A u) => z.1.R) (fun z => z.1.V)
      (fun z => (z.1.bank (xs z.1) z.2,matrixCode (xs z.1) (ys z.1) (coeff z.1)))
      (fun z => z.1.bank (ys z.1) (fun r => tableHandler z.1.H z.1.i (op z.1) (z.2 r))) := by
  have hp (u : BankJob) : u.prime.Prime := Fact.out
  have hodd (u : BankJob) : u.prime % 2 = 1 := Nat.odd_iff.mp
    ((hp u).odd_of_ne_two (ne_of_gt (modulus_spec u.2.1 u.i).2))
  have hpm (u : BankJob) : u.prime ≤ m u.j + 2 := by
    rw [Nat.add_comm]; exact (score u.H).small u.i
  let I := Σ u : BankJob, u.Grid (A u)
  let w : I → BankJob := Sigma.fst
  have run := denseOrder (I := I) (A := fun z => A (w z)) (D := fun z => D (w z))
    (p := fun z => (w z).prime) (len := fun z => M (w z).j) (N := fun z => (w z).V)
    (fun z => hp (w z)) (fun z => hodd (w z)) (fun z => hpm (w z)) (arityDom.map w)
    (fun z => (spanPT (w z).j).symm.le.trans (w z).pt) (fun z => xs (w z))
    (fun z => perm (w z)) (width.map w) (fun z => ys (w z)) (height.map w)
    (fun z => coeff (w z)) (fun z => gridValue (w z).H (w z).i z.2)
  apply run.eq
  intro z
  exact List.map_congr_left fun d _ => gridMatrix z.1.H z.1.i z.2 (op z.1) (coeff z.1) (linear z.1) d

#print axioms matrixRun
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

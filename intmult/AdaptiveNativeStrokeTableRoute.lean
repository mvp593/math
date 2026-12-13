/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrderDrive
import AdaptiveNativeStrokeMatrixChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab.Wing.Group NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 710000
set_option synthInstance.maxSize 512
variable {A B D : BankJob → Type}

def Travel (xs : ∀ u, List (A u)) (zs : ∀ u, List (D u))
    (step : ∀ u : BankJob, u.signal (A u) → u.signal (D u)) (count : BankJob → ℕ) : Prop :=
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (_b : ∀ j, BatchIx H (i j)) (_v : ∀ j, Lab t (i j))
    (X : ∀ j, (atPacket H (i j)).signal (A (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (readRows (atPacket H (i j)) (xs (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => let u := atPacket H (i j)
      (readRows u (zs u) (step u (X j)),H.clock.radices.context (i j),carry j))
      (fun j => n j + count (atPacket H (i j)))

theorem tableRoute [∀ u, Fintype (A u)] [∀ u, Fintype (B u)] [∀ u, Fintype (D u)]
    (xs : ∀ u, List (A u)) (ys : ∀ u, List (B u)) (hy : ∀ u, (ys u).Perm Finset.univ.toList)
    (zs : ∀ u, List (D u)) (hz : ∀ u, (zs u).Perm Finset.univ.toList)
    (len : Dom R (fun u => (zs u).length)) (s : ∀ u, D u → B u) (f : ∀ u, D u → u.op)
    (pass : canOrder zs (fun u d => tally ((StrokeMinor.FunctionOrder.posEquiv (hy u)).symm (s u d)).val) f)
    (op : ∀ u : BankJob, (A u → Fiber u.H u.i) → B u → Fiber u.H u.i)
    (table : ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (A (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (xs (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (ys (atPacket H (i j)))
      (fun r => tableHandler H (i j) (op (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n) :
    Travel xs zs (fun u x => u.routed (s u) (f u) (fun r => tableHandler u.H u.i (op u) (x r)))
      (fun u => u.routeCount (s u) (f u)) := by
  obtain ⟨a,h⟩ := table
  obtain ⟨b,k⟩ := orderDrive ys hy zs hz len s f pass
  refine ⟨a+b,?_⟩
  filter_upwards [h,k] with t ht kt
  filter_upwards [ht,kt] with c hc kc
  intro H J C V _ _ i batch v X input carry n g prev
  rw [← Nat.add_assoc]
  exact kc H i batch v (fun j r => tableHandler H (i j) (op (atPacket H (i j))) (X j r))
    input carry (n := n) (g := g+a) (hc H i X input carry prev)

#print axioms tableRoute
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

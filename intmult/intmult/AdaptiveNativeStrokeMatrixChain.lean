/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMatrixRun
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokeSeriesChain

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.LinearRows StrokeMinor.Control ReadyMint
noncomputable section
set_option maxHeartbeats 770000
set_option synthInstance.maxSize 512
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
attribute [local instance] fieldPrime

/-- Append a computed linear stage to the native run. It contributes no paid calls. -/
theorem matrixChain {A D : BankJob → Type} [∀ u, Fintype (A u)] [∀ u, Nonempty (A u)]
    [∀ u, Fintype (D u)] (xs : ∀ u, List (A u)) (perm : ∀ u, (xs u).Perm Finset.univ.toList)
    (width : Dom R (fun u => (xs u).length)) (ys : ∀ u, List (D u))
    (height : Dom R (fun u => (ys u).length))
    (op : ∀ u : BankJob, (A u → Fiber u.H u.i) → D u → Fiber u.H u.i)
    (coeff : ∀ u, D u → A u → ZMod u.prime)
    (linear : ∀ u x d k, op u x d k = ∑ a, coeff u d a * x a k)
    {gen : Tally × Tally × Core → List Factors} (hg : Poly gen)
    (eq : ∀ u : BankJob, gen (planHeader u.params) = matrixCode (xs u) (ys u) (coeff u)) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ H : Ready c t, ∀ {J C V : Type} [Codec C] [Codec V]
    (i : J → WidePacket c) (X : ∀ j, (atPacket H (i j)).Grid (A (atPacket H (i j))))
    (input : J → V) (carry : J → C) {n : J → ℕ} {g : ℕ},
    Series H i g input (fun j => (bank (atPacket H (i j)) (xs (atPacket H (i j))) (X j),
      H.clock.radices.context (i j),carry j)) n →
    Series H i (g+e) input (fun j => (bank (atPacket H (i j)) (ys (atPacket H (i j)))
      (fun r => tableHandler H (i j) (op (atPacket H (i j))) (X j r)),
      H.clock.radices.context (i j),carry j)) n := by
  obtain ⟨a,ha⟩ := planPass hg
  obtain ⟨b,hb⟩ := workingRequest (matrixRun xs perm width ys height op coeff linear)
  refine ⟨a+b,?_⟩
  filter_upwards [ha] with t ht
  filter_upwards [ht] with c hc
  intro H J C V _ _ i X input carry n g prev
  let w := fun j => atPacket H (i j)
  have act := hb H i (fun j => ⟨w j,X j⟩) (fun _ => le_rfl) (fun _ => le_rfl)
  have k : NativeAstraChart.Pass (fun j => budget t a (i j))
      (fun j => (w j).ctx) (fun j => gen (planHeader (w j).params)) := BoundedTask.on (hc H) i
  have p := prev.promote (Nat.le_add_right g (a+b))
  have pre := p.nextInput
  have ctrl := (pre.post Prod.fst Easy.fst).trans (NativeAstraChart.Pass.promote (w := i)
    (k.eq (fun j => eq (w j))) (show a ≤ g+(a+b) by omega))
  have data := pre.post Prod.snd Easy.snd
  have out := ((data.post Prod.fst Easy.fst).pair ctrl).trans
    (NativeAstraChart.Pass.promote (w := i) act (show b ≤ g+(a+b) by omega))
  exact p.seq (Series.localPass (out.pair (data.post Prod.snd Easy.snd)))

#print axioms matrixChain
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

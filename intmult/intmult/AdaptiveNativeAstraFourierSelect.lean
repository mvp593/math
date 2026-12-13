/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierStamp
import AdaptiveNativeAstraFourierStencil

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeAstraChart.Layout NativeStrideGather
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512
variable {I : Type} (v : I → Case) (k : (i : I) → Fin (queries (v i)))

abbrev input (i : I) := (tally (k i).val,ctx (v i))
abbrev produces := Makes (Case.R ∘ v) (Case.N ∘ v) (input v k)

theorem fits : Fits (Case.R ∘ v) (Case.N ∘ v) (input v k) := by
  have hk : Dom (Case.R ∘ v) (fun i => (k i).val) := (queries_dom.map v).mono (fun i => (k i).isLt.le)
  exact ((Cost.small _ hk).unary).pair (((arity ctx_fits).on v).start)

theorem use_control {n : Case → ℕ} (h : mk n) : produces v k (fun i => n (v i)) :=
  (Fast.easy (fits v k) Easy.snd).thenDo (h.on v)

theorem one : Fast (Case.R ∘ v) (Case.N ∘ v) (input v k)
    (fun i => bank (v i).batch (k i)) := by
  have hk : produces v k (fun i => (k i).val) := Fast.easy (fits v k) Easy.fst
  have fit (i : I) : (a (stage (v i))+(k i).val)*f (stage (v i)) ≤ (src (stage (v i))).n := by
    let j := stage (v i)
    have hi := inside j (main j (k i))
    exact (Nat.le_add_left _ (frag j)).trans ((Nat.le_add_right _ _).trans hi)
  have h := stencil (p := fun i => lead (stage (v i)) (physicalArity (v i).H (v i).i) (k i))
    (use_control v k packetWidth) (use_control v k slotWidth) (use_control v k reserve)
    (use_control v k fragment) hk (use_control v k (spaces ctx_fits).1) (use_control v k (spaces ctx_fits).2)
    (use_control v k (length ctx_fits)) (fun i => positive (v i)) fit
    (fun i => count_all (stage (v i)) (physicalArity (v i).H (v i).i) (k i))
  exact h.eq (fun i => Triangle.read (stage (v i)) (physicalArity (v i).H (v i).i) (k i))

theorem event (b : Bool) : Fast (Event.R (b := b)) Event.N
    (fun e => (tally e.edge.next.val,e.H.clock.radices.context e.edge.packet))
    (fun e => List.ofFn (fun u : Fin e.c.count =>
      let d := (finProdFinEquiv.symm u).2
      let Q := e.c.batch.swaps.Q e.edge.next
      (decide (d < Q d),decide (Q d < d)))) :=
  one (Event.c (b := b)) (fun e => e.edge.next)

#print axioms one
#print axioms event
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankJob
import AdaptiveNativeStrokeIssueBank

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open ReadyMint StrokeMicro StrokeMinor.Shape
noncomputable section
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512

abbrev regs (u : BankJob) := registers (P u.j) (T u.j) (f u.j) (G u.j) (S u.j)
abbrev fields (u : BankJob) := Scan u.prime u.exponent (f u.j) (m u.j)
abbrev readKey (u : BankJob) := decoded (p := u.prime) (k := u.exponent) (f := f u.j)
  (m := m u.j) (P u.j) (T u.j) (G u.j) (S u.j)

theorem expand {I : Type} {D : I → Type} (w : I → BankJob)
    (l : ∀ i, List (D i)) (rank : ∀ i, D i → Tally) (move : ∀ i, D i → (w i).op)
    (steps : ∀ u : BankJob, u.atom → List u.fields)
    (slots : ∀ u : BankJob, u.atom → List (Tally × Tally))
    (lens : ∀ u g, (steps u g).length = (scans g).length)
    (logs : Fits (fun z : Sigma atom => z.1.R) (fun z => z.1.V) (fun z => slots z.1 z.2))
    (len : Dom (R ∘ w) (fun i => (l i).length))
    (tags : Fits (fun z : Sigma D => (w z.1).R) (fun z => (w z.1).V) (fun z => rank z.1 z.2)) :
    Fast (R ∘ w) (V ∘ w) (fun i => (((w i).ctx,(w i).regs),
      (l i).map fun d => (rank i d,((w i).script (move i d)).map fun g =>
        (slots (w i) g,(steps (w i) g).map encode))))
      (fun i => (l i).map fun d => (rank i d,((w i).script (move i d)).map fun g =>
        (((w i).ctx,slots (w i) g),(steps (w i) g).map (w i).readKey))) := by
  let a : (Σ i, (w i).atom) → Sigma atom := fun z => ⟨w z.1,z.2⟩
  let b : Sigma D → Sigma op := fun z => ⟨w z.1,move z.1 z.2⟩
  exact issueBank (U := fun i => (w i).atom) (P := fun i => P (w i).j)
    (N := fun i => T (w i).j) (G := fun i => G (w i).j) (S := fun i => S (w i).j)
    (p := prime ∘ w) (k := exponent ∘ w) (f := fun i => f (w i).j) (m := fun i => m (w i).j)
    l rank (fun i d => (w i).script (move i d)) (fun i => steps (w i)) (fun i => slots (w i))
    (ctx ∘ w) (fun i => (blocks_pos (w i).j).1) (fun i => (blocks_pos (w i).j).2)
    (fun i => physicalArity (w i).H (w i).i) (fun i => blockCap (w i).H (w i).i)
    (fun i => (w i).pt) (widthDom.map w) (arityDom.map w) len (scriptDom.map b)
    ((spanDom.map a).mono (fun z => (lens (w z.1) z.2).le)) (contextFits.pull w) tags (logs.pull a)

#print axioms expand
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

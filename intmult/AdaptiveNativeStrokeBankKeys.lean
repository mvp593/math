/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankExpand
import AdaptiveNativeStrokeOrdinalFits
import AdaptiveNativeStrokePhysicalIssue
import AdaptiveNativeStrokeDecodeKey

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open ReadyMint StrokeMicro StrokeLocalKeys StrokeMinor
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

def logOf (u : BankJob) (g : u.atom) := g.calls.map (BasicWire.ordinal u.width)
def controlOf (u : BankJob) (g : u.atom) := (u.logOf g,((scans g).map inverseField).map Shape.encode)

theorem logFits : Fits (fun z : Sigma atom => z.1.R) (fun z => z.1.V) (fun z => z.1.logOf z.2) :=
  OrdinalFitsSlim46.ordinalList_fits_sigma (p' := prime) (k' := exponent)
    (f' := fun u => f u.j) (m' := fun u => m u.j) widthDom arityDom

theorem readIssue (u : BankJob) (g : u.atom) :
    ((u.ctx,u.logOf g),((scans g).map inverseField).map u.readKey) =
      issue u.H (key u.H) u.i g := by
  rw [Group.Slice.issue,PhysicalIssue.slotPlan_ordinal,List.map_map]
  exact Prod.ext rfl (List.map_congr_left (fun s _ => decode_key u.H u.i s))

/-- Expand the rank-drive ticket using precisely the machine key of each
actual instruction. No interpreter, price or scan input oracle is assumed. -/
theorem bankKeys {I : Type} {D : I → Type} (w : I → BankJob)
    (l : ∀ i, List (D i)) (rank : ∀ i, D i → Tally) (move : ∀ i, D i → (w i).op)
    (len : Dom (R ∘ w) (fun i => (l i).length))
    (tags : Fits (fun z : Sigma D => (w z.1).R) (fun z => (w z.1).V) (fun z => rank z.1 z.2)) :
    Fast (R ∘ w) (V ∘ w) (fun i => (((w i).ctx,(w i).regs),
      (l i).map fun d => (rank i d,((w i).script (move i d)).map (w i).controlOf)))
      (fun i => (l i).map fun d => (rank i d,((w i).script (move i d)).map
        (issue (w i).H (key (w i).H) (w i).i))) := by
  refine (expand w l rank move (fun _ g => (scans g).map inverseField) logOf
    (fun _ _ => List.length_map _) logFits len tags).eq ?_
  intro i
  apply List.map_congr_left
  intro d _
  exact Prod.ext rfl (List.map_congr_left (fun g _ => readIssue (w i) g))

#print axioms logFits
#print axioms readIssue
#print axioms bankKeys
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

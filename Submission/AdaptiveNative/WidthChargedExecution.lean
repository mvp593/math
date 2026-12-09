/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.WidthChargedCallback
import Submission.AdaptiveNative.FreeGradeKernelRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Runtime invoice of a charged fragment emitted by the width plan -/
namespace AdaptiveDFT.WidthChargedExecution
open OAI.PowerSaving OAI.PowerSaving.RAM
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open ChargedRectangleQueriesRAM (atQuery IndexFits)
open LinearMiddleWidthPlanRAM (m f d L volume)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (size)
open LinearMiddleTraversalSetupRAM (bits rankTable)
open PreparedRectangleInvoice (price pieceWidths)
open MiddleGradeInjectionRAM (Data)
open ChargedPreparedPlanRAM (geometry plan queries half)
noncomputable section

/-- Every callback charged by an actual prepared query has the native width
of the selected paired axes. -/
theorem width_eq (k src dst : ℕ) (M : Tape ℕ) (scale : ℂ) :
    let G := geometry (L k) (alpha k) (m k) (f k) (WidthRectangleCacheRAM.alpha_even k) M
    let R := rankTable (bits k) src dst
    let C := plan G (size k dst) (volume k) scale R
    ∀ w ∈ PreparedRectangleInvoice.Charged.widths (f k) C, w=f k*(2*d k) := by
  intro G R C w hw
  obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hw
  have hj' : j < m k := List.mem_range.mp hj
  have eqWidth := (List.mem_replicate.mp hq).2
  change w=RectangleCallbackLedgerRAM.Charged.width (f k) (atQuery C.2 j) at eqWidth
  rw [eqWidth,ChargedPreparedPlanRAM.query_read G R _ _ scale hj']
  unfold RectangleCallbackLedgerRAM.Charged.width
  rw [ChargedPlanSemantics.selectedCount (L:=L k) (f:=f k)
    (WidthRectangleCacheRAM.alpha_even k) M R ⟨j,hj'⟩,WidthRectangleCacheRAM.dim]

/-- The tagged physical executor pays precisely its ordinary invoice and the
listed callbacks for this charged fragment. The grade directory supplies every
rank bound, independently of the input bank. -/
theorem emitted (k src dst s i cap : ℕ) (h : Handler ChildPort) (p : ℕ → ℕ) (U : Data)
    (hf : 0 < f k)
    (hCap : FreeGradeKernelRAM.capRequired (L k) (alpha k) (colorBits k) (m k) (f k)
      (size k src) (size k dst) ≤ cap)
    (hUse : ∀ w ∈ WidthRectangleLedger.callbacks k, AtWidth h w (p w) cap) :
    let F := EmittedGradeBankRAM.chargedFragment (L k) (alpha k) (m k) (f k) (size k dst)
        (volume k) s i (WidthRectangleCacheRAM.alpha_even k) (rankTable (bits k) src dst)
    let run := PreparedGradeBoundaryRAM.rectangle.run h (F.1,U)
    run.OK run.val (WidthRectangleOrdinary.item F.1+price p (pieceWidths (f k) F.1)) cap := by
  dsimp only
  let ha := WidthRectangleCacheRAM.alpha_even k
  let M := LinearChargedDescriptorsRAM.members (alpha k+2) (L k) s i
  let G := geometry (L k) (alpha k) (m k) (f k) ha M
  let R := rankTable (bits k) src dst
  let scale := (((2:ℂ)^((L k*alpha k+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff (L k) s
  let C := plan G (size k dst) (volume k) scale R
  let Q := queries G R
  let X : PreparedGradeBoundaryRAM.Rect.T := (0,C,FreeRectangleBoundaryRAM.Plan.blank)
  have hX : ChargedGradeKernelRAM.V (L k) (alpha k) (m k) (f k)=volume k :=
    (ChargedGradeKernelRAM.volume ..).trans (WidthRectangleLedger.physical_volume k)
  have hV : 2^(f k*(2*half (L k) (alpha k) (m k)))=volume k :=
    WidthRectangleLedger.physical_volume k
  have hM : M.len≤(alpha k+2)^(L k) :=
    Nat.pow_le_pow_right (by positivity) (Nat.sub_le (L k) s)
  have hQ : Q.len=m k := rfl
  have hLabel := ChargedPreparedPlanRAM.local_labels (L k) (alpha k) (m k) (f k) ha M
    (size k dst) (volume k) scale R (WidthRectangleCacheRAM.queries_pos k)
  change C.1.1.1=M.len at hLabel
  unfold FreeGradeKernelRAM.capRequired at hCap
  rw [hX] at hCap
  dsimp only at hCap
  have hBits : m k≤bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  have hcFlags : 2*(half (L k) (alpha k) (m k))≤cap := by unfold half; omega
  have hcQuery : 2^(f k*(2*half (L k) (alpha k) (m k)))+
      (bits k).choose src+(bits k).choose dst+M.len+8≤cap := by
    rw [hV]; change volume k+size k src+size k dst+M.len+8≤cap; omega
  have hcOuter : C.1.1.1+size k dst+volume k+Q.len+4≤cap := by
    rw [hLabel,hQ]
    apply Nat.le_trans _ hCap
    clear hCap hLabel hQ hX hV hBits hcFlags hcQuery
    omega
  have hFit (j : ℕ) (hj : j < Q.len) : IndexFits (f k) (volume k) (size k src) cap (atQuery Q j) := by
    rw [←hV]
    exact ChargedPreparedPlanRAM.query_fits (L k) (alpha k) (m k) (f k) src dst (bits k) cap
      ha M scale hj hBits hcFlags hcQuery
  have hWidths (w : ℕ) (hw : w ∈ PreparedRectangleInvoice.Charged.widths (f k) C) :
      AtWidth h w (p w) cap := by
    rw [width_eq k src dst M scale w hw]
    exact hUse _ (WidthChargedCallback.mem k hf)
  have hb := PreparedRectangleInvoice.Charged.bill h (f k) C.1.1.1 (size k dst) (volume k)
    (size k src) cap scale G.2.2 Q U p hcOuter hFit hWidths
  have ht := PreparedGradeBoundaryRAM.charged_branch_ok h C FreeRectangleBoundaryRAM.Plan.blank
    U _ _ cap hb
  change (PreparedGradeBoundaryRAM.rectangle.run h (X,U)).OK
    (PreparedGradeBoundaryRAM.rectangle.run h (X,U)).val
    (WidthRectangleOrdinary.item X+price p (pieceWidths (f k) X)) cap
  rw [ht.result]
  let work := ChargedRectangleBoundaryRAM.localWork C.1.1.1 (size k dst) (volume k) Q
  let children := price p (PreparedRectangleInvoice.Charged.widths (f k) C)
  exact ht.mono (by change work+children+18≤work+18+children; omega) le_rfl

#print axioms width_eq
#print axioms emitted
end
end AdaptiveDFT.WidthChargedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

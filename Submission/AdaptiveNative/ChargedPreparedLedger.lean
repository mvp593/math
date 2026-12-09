/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.ChargedPlanSemantics
import Submission.AdaptiveNative.PreparedRectangleInvoice

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Exact charged volume of the emitted grade plans -/

namespace AdaptiveDFT.ChargedPreparedLedger
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open ChargedPreparedPlanRAM (half geometry queryAt plan query_read)
open PreparedRectangleInvoice (price)
open PreparedRectangleInvoice.Charged (widths prices)
open ChargedRectangleQueriesRAM (atQuery matched)
open SparseMiddleGradesRAM (grade)
open LinearMiddleTraversalSetupRAM (rankTable)
noncomputable section

def volume (L a m f : ℕ) := 2^(f*(2*half L a m))

def gradePlan (L a m f n r : ℕ) (up : Bool) (ha : Even a) (M : Tape ℕ) (scale : ℂ) :=
  let src := if up then r else r+1
  let dst := if up then r+1 else r
  plan (geometry L a m f ha M) (n.choose dst) (volume L a m f) scale (rankTable n src dst)

/-- Each real query visits precisely the edges in its numeric rank tape.
Every nonempty bundle covers one complete physical row across its children. -/
theorem grade_volume (L a m f n r : ℕ) (up : Bool) (ha : Even a) (M : Tape ℕ) (scale : ℂ)
    (hf : 0<f) (hm : m≤n) :
    price (fun u => 2^u) (widths f (gradePlan L a m f n r up ha M scale)) =
      m*((n-1).choose r)*volume L a m f := by
  let src := if up then r else r+1
  let dst := if up then r+1 else r
  let R := rankTable n src dst
  let G := geometry L a m f ha M
  let P := gradePlan L a m f n r up ha M scale
  have hp : P.2.len=m := rfl
  change price (fun u => 2^u) (widths f P)=_
  rw [prices,hp]
  have hq (j : ℕ) (hj : j ∈ range m) :
      price (fun u => 2^u) (PreparedRectangleInvoice.Charged.queryWidths f (atQuery P.2 j)) =
        ((n-1).choose r)*volume L a m f := by
    have hj' : j < m := mem_range.mp hj
    let J : Fin m := ⟨j,hj'⟩
    have he : atQuery P.2 j=queryAt G R j := query_read G R _ _ scale hj'
    rw [he,PreparedRectangleInvoice.Charged.query_volume _ _ (by change 0<2*half L a m; unfold half; omega)]
    have hc : RectangleCallbackLedgerRAM.Charged.width f (queryAt G R j) = f*(2*(L*a+2)) := by
      unfold RectangleCallbackLedgerRAM.Charged.width
      rw [ChargedPlanSemantics.selectedCount (L:=L) (f:=f) ha M R J]
    rw [hc,ite_eq_right (by positivity : 0<f*(2*(L*a+2))).ne']
    have hjN := hj'.trans_le hm
    have hR : (queryAt G R j).2.1=QueryGradeDirectoryRAM.ranks (2^n) (2^j) (grade n src) (grade n dst) := by
      change R.look j (Tape.empty _) = _
      simp [R,rankTable,QueryGradeDirectoryRAM.table,QueryGradeDirectoryRAM.strideTape,Tape.look_tab,hjN]
    have hlen : (QueryGradeDirectoryRAM.ranks (2^n) (2^j) (grade n src) (grade n dst)).len=(grade n dst).len := rfl
    have hcount := GradeBankLedger.rank_rows_card up (r:=r) hjN (queryAt G R j).2.1 (by
      dsimp only
      intro i hi
      rw [hR,QueryGradeDirectoryRAM.ranks,Tape.look_tab]
      exact ite_eq_left hi)
    have heq : (matched (queryAt G R j).2.1).card=(n-1).choose r := by
      unfold matched
      rw [show (queryAt G R j).2.1.len=(grade n dst).len from (congrArg Tape.len hR).trans hlen]
      exact hcount
    rw [heq]
    rfl
  rw [sum_congr rfl hq,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc]

/-- Across both actual directions the charged plans have precisely the
edge coefficient required by the square-root recurrence. -/
theorem traversal_volume (L a m f t : ℕ) (ha : Even a) (M : Tape ℕ) (scale : ℂ)
    (ht : 0<t) (hf : 0<f) (hm : m≤2*t) :
    (∑ r ∈ range t,
      (price (fun u => 2^u) (widths f (gradePlan L a m f (2*t) r false ha M scale))+
       price (fun u => 2^u) (widths f (gradePlan L a m f (2*t) r true ha M scale)))) =
      m*2^(2*t-1)*volume L a m f := by
  simp_rw [grade_volume L a m f (2*t) _ _ ha M scale hf hm]
  simp_rw [←Nat.two_mul,←Nat.mul_assoc]
  rw [←sum_mul,←mul_sum]
  have hsum := GradeBankLedger.query_traversal t ht
  rw [←hsum]
  ring

end
end AdaptiveDFT.ChargedPreparedLedger

#print axioms AdaptiveDFT.ChargedPreparedLedger.grade_volume
#print axioms AdaptiveDFT.ChargedPreparedLedger.traversal_volume
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

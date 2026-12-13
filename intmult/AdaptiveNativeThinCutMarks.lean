/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeThinPayload
import AdaptiveNativeThinPacketCost

/-! Thin cut marks (chapters 03–04): the sheet raw marks component
`List.replicate live (tally w)` is produced from `Event.input` at scale
`Event.R/Event.N`, uniformly over all edges (all `cutoff`, `parameter`,
`H`, packet, `m`, `p`, `R`, `N` vary; nothing is specialized).

Extras beyond `Fits` of the input are minimal and exact:
* `tally w` is extracted from the actual `Meta` marks in the input
  (first row tally of `rowCounts (marks (strideLabels j))`, which is
  `tally (src j).w` by `Layout.marks_counts`, and `(thin j D).w = (src j).w`);
* the cost `live * w` is computed, not assumed:
  `live * w = span * thin * S ≤ span * R * S = N`;
* the single remaining hypothesis is the tally of the thin live count
  `live = cells j (D j hm)`, whose production from the original marks
  needs the thin tally and a binary division by `R` (see report). -/
namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire NativeStrideGather NativeLiveFragment InterchangeFrameExec InterchangeStepLedger
open NativeSite.AstraMint Wire.Skinny
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace CutMarks

/-- The word-width tally peeked from an event input: first row tally of
the flattened marks in the `Meta` component of the state. -/
def cutTallyW (z : Tally × State) : Tally := (rowCounts z.2.1.2).headD (tally 0)

theorem cutTallyW_easy : Easy cutTallyW := by
  have hproj : Easy (fun z : Tally × State => z.2.1.2) := by fun_prop
  have hrc : Easy (fun z : Tally × State => rowCounts z.2.1.2) :=
    Easy.compose hproj rowCounts_easy
  exact hrc.compose (Iter.leader (tally 0))

variable {b : Bool}

/-- The peeked tally at an actual event is `tally (src j).w`, and the
thinned packet has the same width, definitionally. -/
theorem cutTallyW_input (e : Event b) :
    cutTallyW e.input = tally e.sheet.a.p.w := by
  let j := job e.H e.edge.packet
  have hlive : 0 < NativeAstraChart.Layout.live j := by
    have hb := (NativeAstraChart.Layout.fill_bounds j).1
    have hcpos : 0 < NativeAstraChart.Layout.cols j * NativeAstraChart.Layout.J j :=
      (Nat.two_pow_pos _).trans_le hb
    have hcols : 0 < NativeAstraChart.Layout.cols j := by
      rcases Nat.eq_zero_or_pos (NativeAstraChart.Layout.cols j) with h | h
      · rw [h] at hcpos; simp at hcpos
      · exact h
    have hJ : 0 < NativeAstraChart.Layout.J j :=
      Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive
    have hpre : 0 < NativeAstraChart.Layout.pre j := by
      show 0 < prefixCount (NativeAstraChart.Layout.src j)
      exact NativeGatherVolumeClosure.prefixCount_pos _
    have htail : 0 < NativeAstraChart.Layout.tail j := by
      show 0 < tailCount (NativeAstraChart.Layout.src j) (NativeAstraChart.Layout.frag j)
      exact NativeLabelControls.tailCount_pos _ _
    unfold NativeAstraChart.Layout.live
    exact Nat.mul_pos hcols (Nat.mul_pos hpre (Nat.mul_pos hJ htail))
  show (rowCounts e.input.2.1.2).headD (tally 0) = _
  have he : e.input.2.1.2 = marks (strideLabels j) := rfl
  rw [he, NativeAstraChart.Layout.marks_counts]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hlive)
  rw [hk, List.replicate_succ]
  rfl

/-- `live * w = span * thin * S` for the actual thin sheet of an event. -/
theorem live_mul_w (e : Event b) :
    e.sheet.a.live * e.sheet.a.p.w =
      (B e.H e.edge.packet).span * (B e.H e.edge.packet).thin * (B e.H e.edge.packet).S := by
  have h := Wire.Skinny.volume (job e.H e.edge.packet) (physicalArity e.H e.edge.packet)
  exact h

/-- `Event.N e = span * R * S` for the actual batch of an event. -/
theorem eventN (e : Event b) :
    Event.N e = (B e.H e.edge.packet).span * (B e.H e.edge.packet).R * (B e.H e.edge.packet).S := by
  show (B e.H e.edge.packet).N = _
  unfold Batch.N Batch.span
  ring

/-- Cost of `live * w`: it is at most `N`, hence at most the bill. -/
theorem live_mul_w_cost :
    Cost Event.R Event.N (fun e : Event b => e.sheet.a.live * e.sheet.a.p.w) := by
  refine ⟨1, 0, fun e => ?_⟩
  have hthin_le : (B e.H e.edge.packet).thin ≤ (B e.H e.edge.packet).R :=
    Nat.div_le_self _ _
  have hle : e.sheet.a.live * e.sheet.a.p.w ≤ Event.N e := by
    calc e.sheet.a.live * e.sheet.a.p.w
        = (B e.H e.edge.packet).span * (B e.H e.edge.packet).thin *
            (B e.H e.edge.packet).S := live_mul_w e
      _ ≤ (B e.H e.edge.packet).span * (B e.H e.edge.packet).R *
            (B e.H e.edge.packet).S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hthin_le)
      _ = Event.N e := (eventN e).symm
  simp only [bill, pow_zero, Nat.mul_one, one_mul]
  omega

/-- **Thin cut marks.** From a `Fits` bound on the event input and the
tally of the thin live count, the marks component
`e.sheet.raw.2.2.1 = List.replicate live (tally w)` is `Fast` at scale
`Event.R/Event.N`. The tally of `w` is extracted from the actual `Meta`
marks (no hypothesis), and the `live * w` cost is computed above. -/
theorem marks_fast
    (hfit : Fits Event.R Event.N (fun e : Event b => e.input))
    (hlive : Fast Event.R Event.N (fun e : Event b => e.input)
      (fun e => tally e.sheet.a.live)) :
    Fast Event.R Event.N (fun e : Event b => e.input)
      (fun e : Event b => e.sheet.raw.2.2.1) := by
  have hw : Fast Event.R Event.N (fun e : Event b => e.input)
      (fun e => tally e.sheet.a.p.w) :=
    (Fast.easy hfit cutTallyW_easy).eq (fun e => cutTallyW_input e)
  exact (Fast.lengths hlive hw live_mul_w_cost).eq (fun e => rfl)

#print axioms marks_fast
#print axioms cutTallyW_input
#print axioms live_mul_w_cost

end CutMarks
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

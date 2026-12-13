/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeLabelWire
open AdaptiveTape.NativeFieldScan
open AdaptiveTape.NativeFieldUniformRow
open AdaptiveTape.NativePairLoop.Path (zeroLike)

noncomputable section

variable (a : Data)

/-- The middle bank has as many records as `px`: its accumulator bank in the
first pass is `zeroLike a.px`. -/
theorem middle_length : a.middle.length = a.px.length := by
  have h := liveFieldStream_length a.first
  have hz : (zeroLike a.px).length = a.px.length :=
    AdaptiveTape.NativePairLoop.Path.zeroLike_length a.px
  exact h.trans hz

/-- The record of `zeroLike a.px` at index `z` has length one, following the
corresponding record of `px`. -/
theorem zeroLike_record_one (z : ℕ) (hz : z < (zeroLike a.px).length) :
    ((zeroLike a.px)[z]'hz).length = 1 := by
  have hmem : (zeroLike a.px)[z]'hz ∈ zeroLike a.px := List.getElem_mem _
  obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hmem
  have hs1 : s.length = 1 := a.one a.px (by simp) s hs
  rw [← hseq]
  simp [hs1]

/-- Every middle record, produced by `liveFieldStream a.first`, has length
one and all its words have length `a.p.length ≤ a.w`. -/
theorem middle_record : ∀ r ∈ a.middle, r.length = 1 ∧ ∀ x ∈ r, x.length ≤ a.w := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
  have hzpx : z < a.px.length := (middle_length a) ▸ hz
  have hzacc : z < (zeroLike a.px).length := by
    rw [AdaptiveTape.NativePairLoop.Path.zeroLike_length]; exact hzpx
  have hz' : z < (liveFieldStream a.first).length := hz
  have hget := stream_get_combine_three a.p [true, true] (zeroLike a.px) a.px a.cube
    z hzacc hz'
  have hmeq : a.middle[z]'hz = liveFieldCombine
      (a.p, [true, true], (zeroLike a.px)[z]'hzacc, a.px[z]?.getD [], a.cube[z]?.getD []) := hget
  have hlc := liveFieldCombine_length
    (a.p, [true, true], (zeroLike a.px)[z]'hzacc, a.px[z]?.getD [], a.cube[z]?.getD [])
  constructor
  · rw [hmeq, hlc.1]
    exact zeroLike_record_one a z hzacc
  · intro x hx
    rw [hmeq] at hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
    rw [← hxi, hlc.2 i hi]
    exact a.hp

/-- The second-pass input `(a.p, a.half, a.fz, a.middle, a.pz)` is a
three-field input at width `a.w`. -/
def secondInput : ThreeFieldInput a.w :=
  ⟨a.second,
    (middle_length a).trans a.len.2.2.symm,
    a.len.2.1.trans a.len.2.2.symm,
    fun s hs => a.one a.fz (by simp) s hs,
    fun s hs => (middle_record a s hs).1,
    fun s hs => a.one a.pz (by simp) s hs,
    fun s hs => a.short a.fz (by simp) s hs,
    fun s hs => (middle_record a s hs).2,
    fun s hs => a.short a.pz (by simp) s hs,
    a.hp,
    a.hh⟩

theorem secondValid :
    (∃ h : ThreeFieldInput a.w, h.val = a.second) ∧
    ∃ d, 2 ≤ d ∧
      BoundedTask (fun a : Data => a.cost d) (fun a : Data => a.cost d)
        (fun a : Data => send a.second) (fun a : Data => send a.result) := by
  obtain ⟨K, d, hd2, htask⟩ := threeBank_uniform_bounded
  refine ⟨⟨secondInput a, rfl⟩, d, hd2, ?_⟩
  have htask' := htask.on (fun a : Data => (⟨a.w, secondInput a⟩ : Σ w : ℕ, ThreeFieldInput w))
  refine htask'.conform (fun a => ?_) (fun a => ?_) (fun a => rfl) (fun a => rfl)
  · show flipMeter d (⟨a.w, secondInput a⟩ : Σ w : ℕ, ThreeFieldInput w) = a.cost d
    unfold flipMeter Data.cost
    have hlen : (secondInput a).val.2.2.1.length = a.px.length := by
      dsimp only [secondInput, second]
      exact a.len.2.2
    rw [hlen]
  · show flipMeter d (⟨a.w, secondInput a⟩ : Σ w : ℕ, ThreeFieldInput w) = a.cost d
    unfold flipMeter Data.cost
    have hlen : (secondInput a).val.2.2.1.length = a.px.length := by
      dsimp only [secondInput, second]
      exact a.len.2.2
    rw [hlen]

#print axioms secondValid

end

end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

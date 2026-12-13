/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeFieldScan
open AdaptiveTape.NativeFieldUniformRow

set_option autoImplicit false

private theorem get_eq {α : Type*} {xs ys : List α} (h : xs = ys) (i : ℕ)
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by
  have ho := congrArg (fun l => l[i]?) h
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at ho
  exact Option.some.inj ho

/-- Bounds for the repaired bank.  Each result record is the corresponding
`liveFieldCombine` record (built from the actual `liveFieldStep`
`acc + a • src` followed by rectangle subtraction) over the `fz`
accumulator; hence its length is that of the `fz` record (one) and every
coordinate word is a strict residue modulo `value p`
(`value_liveFieldCombine_lt`, via `liveFieldCombine_value` /
`liveFieldStep_value`, not a length estimate). -/
theorem result_bounds (a : Data) :
    a.result.length = a.px.length ∧ (∀ r ∈ a.result, r ≠ []) ∧
      (∀ r ∈ a.result, ∀ w ∈ r, value w < value a.p) := by
  have hp : 0 < value a.p := a.prime.pos
  have hreslen : a.result.length = a.fz.length := liveFieldStream_length a.second
  have hresc : a.result = (alignedRecords a.second).map
      (uniformKernel (a.second.1, a.second.2.1)) := liveFieldStream_eq_map a.second
  -- The `z`-th result record, as an actual `liveFieldCombine`
  -- (i.e. `liveFieldStep` plus rectangle subtraction).
  have hrec : ∀ z (hz : z < a.result.length),
      a.result[z]'hz = liveFieldCombine (a.p, a.half,
          a.fz[z]'(by rw [← hreslen]; exact hz), a.middle[z]?.getD [],
          a.pz[z]?.getD []) := by
    intro z hz
    have hzfz : z < a.fz.length := by rw [← hreslen]; exact hz
    have hzA : z < (alignedRecords a.second).length := by
      rw [alignedRecords_length]; exact hzfz
    have hzmap : z < ((alignedRecords a.second).map
        (uniformKernel (a.second.1, a.second.2.1))).length := by
      rw [List.length_map, alignedRecords_length]; exact hzfz
    have e1 : a.result[z]'hz
        = uniformKernel (a.second.1, a.second.2.1)
            ((alignedRecords a.second)[z]'hzA) := by
      rw [get_eq hresc z hz hzmap, List.getElem_map]
    rw [e1, alignedRecords_get a.second z hzA]
    rfl
  refine ⟨hreslen.trans a.len.2.2, ?_, ?_⟩
  · intro r hr
    obtain ⟨z, hz, hrz⟩ := List.mem_iff_getElem.mp hr
    have hlen1 : r.length = 1 := by
      have e : (a.result[z]'hz).length = 1 := by
        rw [hrec z hz, (liveFieldCombine_length (a.p, a.half,
          a.fz[z]'(by rw [← hreslen]; exact hz), a.middle[z]?.getD [],
          a.pz[z]?.getD [])).1]
        exact a.one a.fz (by simp) _ (List.getElem_mem _)
      rw [hrz] at e; exact e
    intro hnil
    rw [hnil] at hlen1
    simp at hlen1
  · intro r hr w hw
    obtain ⟨z, hz, hrz⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
    have hi1 : i < (a.result[z]'hz).length := (congrArg List.length hrz) ▸ hi
    have hi' : i < (liveFieldCombine (a.p, a.half,
        a.fz[z]'(by rw [← hreslen]; exact hz), a.middle[z]?.getD [],
        a.pz[z]?.getD [])).length := by
      rw [← hrec z hz]; exact hi1
    have hlt := AdaptiveTape.NativeTileInject.value_liveFieldCombine_lt hp
      (a.fz[z]'(by rw [← hreslen]; exact hz)) (a.middle[z]?.getD [])
      (a.pz[z]?.getD []) i hi'
    have hw_eq : w = (liveFieldCombine (a.p, a.half,
        a.fz[z]'(by rw [← hreslen]; exact hz), a.middle[z]?.getD [],
        a.pz[z]?.getD []))[i]'hi' := by
      have step1 : r[i]'hi = (a.result[z]'hz)[i]'hi1 := get_eq hrz.symm i hi hi1
      have step2 : (a.result[z]'hz)[i]'hi1
          = (liveFieldCombine (a.p, a.half,
              a.fz[z]'(by rw [← hreslen]; exact hz), a.middle[z]?.getD [],
              a.pz[z]?.getD []))[i]'hi' := get_eq (hrec z hz) i hi1 hi'
      rw [← hwi, step1, step2]
    rw [hw_eq]
    exact hlt

#print axioms result_bounds

end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

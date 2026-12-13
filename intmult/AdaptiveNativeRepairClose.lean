/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairFrame
import AdaptiveNativeRepairMeta
import AdaptiveNativeRepairRoute
import AdaptiveNativeRepairFirst
import AdaptiveNativeRepairSecond
import AdaptiveNativeRepairSize
import AdaptiveNativeRepairValue
import AdaptiveNativeRepairBound

namespace AdaptiveTape.NativeLabelWire.Repair.Data
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices NativeFieldZmod
noncomputable section
set_option maxHeartbeats 1200000

theorem decoded (a : Data) (bs : List Bool) (h : a.Represents bs) :
    normalize a.result = inject bs := by
  obtain ⟨hlen,hn,hb⟩ := a.result_bounds
  refine normalize_eq_inject_of_getElem a.prime.one_lt (hlen.trans h.1) hn ?_
  intro i hi w ws hw
  have hm := List.getElem_mem hi
  rw [hw] at hm
  refine ⟨hb _ hm w List.mem_cons_self,?_⟩
  have hp := hi.trans_eq hlen
  have he := (a.result_at i hp).trans (h.2 ⟨i,hp.trans_eq h.1⟩)
  simp only [atZ,List.getElem?_eq_getElem hi,hw,Option.getD_some,List.getElem?_cons_zero] at he
  exact he

theorem passes : ∃ d : ℕ, 2 ≤ d ∧ Pass d := by
  obtain ⟨e,he,h1⟩ := firstPaid
  obtain ⟨_,f,hf,h2⟩ := threeBank_uniform_bounded
  let d := max e f
  have hd : 2 ≤ d := he.trans (le_max_left _ _)
  have mono {t : ℕ} (ht : t ≤ d) (a : Data) : a.cost t ≤ a.cost d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ht)
  let g := fun a : Data => (⟨a.w,secondInput a⟩ : Σ w, ThreeFieldInput w)
  have hle (a : Data) : flipMeter f (g a) ≤ a.cost d := by
    change (a.fz.length+1)*(1+a.w+2)^f ≤ a.cost d
    rw [a.len.2.2]; exact mono (le_max_right _ _) a
  exact ⟨d,hd,run_of_passes hd (h1.mono (mono (le_max_left _ _)) (mono (le_max_left _ _)))
    ((h2.on g).mono hle hle) (fun a => a.sizes hd)⟩

noncomputable def exponent := passes.choose

#print axioms decoded
#print axioms passes
end
end AdaptiveTape.NativeLabelWire.Repair.Data

namespace AdaptiveTape.NativeLiveFrame.Radices
open NativeLabelWire InterchangeFrameExec
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

theorem finish_repair {B : WidePacket cutoff → Repair.Data}
    (h : D.Repairable Repair.Data.exponent B) (r : D.BeforeRepair B)
    (hr : FieldMeter r parameter) : ∃ s : D.FieldStage, Nonempty (FieldMeter s parameter) :=
  field_of_repair r hr (repair_task h Repair.Data.passes.choose_spec.2 Repair.Data.decoded
    (Repair.Data.marks_job_bound D))

#print axioms finish_repair
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

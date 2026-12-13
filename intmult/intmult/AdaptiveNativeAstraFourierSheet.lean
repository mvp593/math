/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierFlat
import AdaptiveNativeAstraFourierPacked
import AdaptiveNativeThinPanel

/-! Flat ABI for the actual `NativeAstraChart.Sheet`. The front end
presents all checks in a single ordinary [check][span*S] rectangular
buffer; the native reply decodes to the swapped pairs at every address. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
open OAI.Computability.IntegerMultiplication.Bits
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))

abbrev Job := Batch.ThinSlabGen.ThinData j (D j hm) (L j hm) (depth_pos j hm)
    (saved_pos j hm) (fits j hm hJ) (main j k) (main j k)

theorem job_panel (t : Job j hm hJ k) : t.sheet.a = panel j hm hJ k := rfl

variable (a : (batch j hm).Sheet) (ha : (batch j hm).Rectangular a)
    (enc : E × E → Word) (w : ℕ)

def FitsWord := ∀ r d, ∀ z ∈ Batch.thinPack (a r d), (enc z).length ≤ w

variable (hw : FitsWord j hm a enc w)

def words (x : PairBank j hm) (enc : E × E → Word) : Index j hm → Word :=
  enc ∘ x ∘ relabel j hm

include ha hw in
theorem words_bound (z : Index j hm) : (words j hm (pack j hm a) enc z).length ≤ w := by
  obtain ⟨i,r,e,h⟩ := loc_surj j hm (relabel j hm z)
  have hl := ha r e
  have hi : i.val < (Batch.thinPack (a r e)).length := by
    rw [Batch.thinPack_length (hl.1.trans hl.2.symm),hl.1]; exact i.isLt
  simp only [words,Function.comp_apply,h,pack_at,List.getElem?_eq_getElem hi,Option.getD_some]
  exact hw _ _ _ (List.getElem_mem hi)

include ha hw in
def job : Job j hm hJ k where
  d := w
  x := words j hm (pack j hm a) enc
  bound := words_bound j hm a ha enc w hw

/-- Matrix of paired records, one singleton word per position. -/
def tape (x : PairBank j hm) (enc : E × E → Word) := serialize (words j hm x enc)

theorem job_input :
    (job j hm hJ k a ha enc w hw).sheet.raw.2.2.2.2 = tape j hm (pack j hm a) enc := rfl

theorem job_output :
    (job j hm hJ k a ha enc w hw).sheet.result = tape j hm (exchangePairs j hm hJ k a) enc := by
  change serialize (words j hm (pack j hm a) enc ∘ Q j hm hJ k) = _
  apply congrArg serialize
  funext z
  simp only [words,Function.comp_apply,commutes,exchangePairs]

theorem job_unload :
    let s := (job j hm hJ k a ha enc w hw).sheet
    Sheet.unload (s.payload.reply,s.saved) = tape j hm (exchangePairs j hm hJ k a) enc :=
  (job j hm hJ k a ha enc w hw).sheet.unload_eq.trans (job_output j hm hJ k a ha enc w hw)

/-- Read the moved word at a *plain* physical address. -/
theorem tape_at (x : PairBank j hm) (i : Fin (batch j hm).thin)
    (r : Fin (batch j hm).span) (e : Fin (batch j hm).S) :
    (tape j hm x enc)[(plain j hm i r e).val]? = some [enc (x (loc j hm i r e))] := by
  simp only [tape,serialize,List.getElem?_ofFn,dif_pos (plain j hm i r e).isLt]
  change some [words j hm x enc (plain j hm i r e)] = _
  simp only [words,Function.comp_apply,relabel_at]

variable (dec : Word → E × E)

def unpackTape (dec : Word → E × E) (x : TapeBuffer) : (batch j hm).Sheet := fun r e =>
  Batch.thinUnpack (List.ofFn fun i =>
    dec ((x[(plain j hm i r e).val]?.getD []).headD []))

theorem tape_decoded (x : PairBank j hm) (hd : Function.LeftInverse dec enc) :
    unpackTape j hm dec (tape j hm x enc) = unpack j hm x := by
  funext r e
  simp only [unpackTape,tape_at,Option.getD_some,List.headD_cons,hd _,unpack]

theorem job_read (hd : Function.LeftInverse dec enc) (r : Fin (batch j hm).span) (e : Fin (batch j hm).S) :
    let s := (job j hm hJ k a ha enc w hw).sheet
    unpackTape j hm dec (Sheet.unload (s.payload.reply,s.saved)) r e = a r ((batch j hm).swaps.Q k e) := by
  dsimp only
  rw [job_unload,tape_decoded _ _ _ _ _ hd,unpack_exchange _ _ _ _ _ ha]

#print axioms job_panel
#print axioms job_unload
#print axioms job_read
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

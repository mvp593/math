/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierGraded
import AdaptiveNativeAstraFourierCompat
import AdaptiveNativeThinPath

/-! Uniform bounded front and back adapters on literal `ThinRun.records`.
The root `Batch.encodePair` is used verbatim. A fast linear-time parser
agrees with `decodePair` on every reached cell. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny.Transfer
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1000000

variable (t : Transfer)

def source := ThinRun.records t.B t.a
def moved := ThinRun.records t.B (crossed t.j t.hm t.k t.a)

theorem source_eq : t.source = t.stream false := rfl
theorem moved_eq : t.moved = t.stream true := rfl

theorem swap_read (r : Fin t.B.span) (d : Fin t.B.S) :
    t.moved[(finProdFinEquiv (r,d)).val]? = some (t.a r (t.B.swaps.Q t.k d)) :=
  bank_at t.j t.hm (crossed t.j t.hm t.k t.a) r d

theorem decoder_eq (he : t.enc = Batch.encodePair) (b : Bool) :
    readBank Pair.fastDecode (t.localTape b) = readBank Batch.decodePair (t.localTape b) := by
  unfold localTape
  rw [he,read_eq _ _ _ _ _ Pair.fastDecode_left (t.shape b),
    read_eq _ _ _ _ _ Batch.decode_encodePair (t.shape b)]

variable {I : Type} (v : I → Transfer)
    (hw : Dom (fun i => (v i).short) (fun i => (v i).w))
    (he : ∀ i, (v i).enc = Batch.encodePair)

include hw he in
theorem prepare :
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => (tally (v i).short,ThinRun.records (v i).B (v i).a))
      (fun i => (v i).panelJob.sheet.raw.2.2.2.2) :=
  expand v (front Batch.encodePair Pair.fastDecode v hw he Pair.fastDecode_left
    Batch.encodePair_easy Pair.fastDecode_easy)

include hw he in
theorem restore :
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => ((tally (v i).short,tally (v i).long),(v i).panelJob.sheet.result))
      (fun i => ThinRun.records (v i).B (crossed (v i).j (v i).hm (v i).k (v i).a)) :=
  expand v (back Batch.encodePair Pair.fastDecode v hw he Pair.fastDecode_left Pair.fastDecode_easy)

/-- One source and one returned tape for each arbitrary reached transfer.
The packed data and all other controls are produced independently. -/
theorem passes (hg : Graded v) (h : ∀ i, (v i).enc = Batch.encodePair) :
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => (tally (v i).short,(v i).source)) (fun i => (v i).panelJob.sheet.raw.2.2.2.2) ∧
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => ((tally (v i).short,tally (v i).long),(v i).panelJob.sheet.result))
      (fun i => (v i).moved) :=
  ⟨prepare v (dominated v hg) h, restore v (dominated v hg) h⟩

#print axioms swap_read
#print axioms decoder_eq
#print axioms prepare
#print axioms restore
#print axioms passes
end
end AdaptiveTape.NativeFourier.Wire.Skinny.Transfer
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

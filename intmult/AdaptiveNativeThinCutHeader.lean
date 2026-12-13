/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeThinPayload
import AdaptiveNativeThinMarks

/-! Cut-header transfer (handoff chapters 03–04): the parent header of the
thin sheet at an `Event` is `withBit` of the header minted from the
original packet header, the fragment tally (both read off the parked
stage header in `Event.input`), and the binary control tally for
`D = cols * (thin * C)` (`Batch.controlD`).  All of `m`, `p`, `cols`,
`thin`, `C` vary with the event; nothing is specialised. -/
namespace AdaptiveTape.NativeFourier.ThinRun.CutHeader
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLiveFragment InterchangeFrameExec OAI.Computability.NearSquareRoot.InterchangeROMBinary
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {b : Bool} (e : Event b)

/-- The control depth tally seen by the header mint:
`D = cols * (thin * C)` for this event's own job and batch. -/
abbrev controlTally (e : Event b) : Tally :=
  tally (Batch.controlD e.c.batch
    (NativeAstraChart.Layout.cols (job e.H e.edge.packet)))

/-- `withBit`: the panel payload parent prepends one binary dimension. -/
def whdr (h : Header) : Header :=
  (h.1, tally 2 :: h.2.1, h.2.2)

theorem whdr_easy : Easy whdr := by unfold whdr; fun_prop

/-- The header minted from an event input paired with its control tally:
the parked stage header supplies the original packet header and the
fragment tally; `Batch.mint` (Easy, `ThinMarks.mint_easy`) thins it. -/
def hdrOf (z : (Tally × State) × Tally) : Header :=
  whdr (Batch.mint (z.1.2.1.1.1.1, z.1.2.1.1.1.2.1, z.2)).1

theorem hdrOf_easy : Easy hdrOf := by
  have harg : Easy (fun z : (Tally × State) × Tally =>
      (z.1.2.1.1.1.1, z.1.2.1.1.1.2.1, z.2)) := by fun_prop
  exact (harg.compose Batch.mint_easy).compose (by
    exact Easy.fst.compose whdr_easy)

/-- Pointwise identification: the sheet's cut parent header is the
minted header of the event input.  The first step is definitional
unfolding of `sheet → panelJob → job → ThinData.sheet → nativePanel →
skinnyPanel.p = thin`, whose payload parent prepends the binary
dimension (`whdr`); the second is `Batch.mint_eq`. -/
theorem parentHeader_eq :
    e.sheet.cut.parentHeader =
      hdrOf (e.input, controlTally e) := by
  show e.sheet.cut.parentHeader =
    whdr (Batch.mint (e.input.2.1.1.1.1, e.input.2.1.1.1.2.1,
      controlTally e)).1
  have h1 : e.sheet.cut.parentHeader =
      whdr (headerVal (Batch.thinPacket
        (Batch.ThinSlabGen.src (job e.H e.edge.packet))
        (Batch.ThinSlabGen.frag (job e.H e.edge.packet) -
          Batch.small (Batch.controlD e.c.batch
            (NativeAstraChart.Layout.cols (job e.H e.edge.packet)))))) := rfl
  rw [h1]
  congr 1
  have h2 := Batch.mint_eq e.c.batch
    (Batch.ThinSlabGen.src (job e.H e.edge.packet))
    (NativeAstraChart.Layout.cols (job e.H e.edge.packet))
    (Batch.ThinSlabGen.frag (job e.H e.edge.packet))
  have h3 : (e.input.2.1.1.1.1, e.input.2.1.1.1.2.1, controlTally e) =
      (headerVal (Batch.ThinSlabGen.src (job e.H e.edge.packet)),
        tally (Batch.ThinSlabGen.frag (job e.H e.edge.packet)),
        tally (Batch.controlD e.c.batch
          (NativeAstraChart.Layout.cols (job e.H e.edge.packet)))) := rfl
  rw [h3, h2]

/-- **Cut header is Fast.**  From `Fits` for `Event.input` (so the input
can be read by an `Easy` map) and a `Fast` producing the control tally
`tally (cols * (thin * C))` from `Event.input`, the sheet's cut parent
header is `Fast` at the same `R, N` (cf. `LeafRun`/`Visit.header`, where
the header is likewise an `Easy` read of the parked wire).  The only
further hypothesis is the control tally, supplied as `hD`. -/
theorem header
    (hfit : Fits (@Event.R b) (@Event.N b) (@Event.input b))
    (hD : Fast (@Event.R b) (@Event.N b) (@Event.input b)
      (fun e : Event b => controlTally e)) :
    Fast (@Event.R b) (@Event.N b) (@Event.input b)
      (fun e : Event b => e.sheet.cut.parentHeader) := by
  have hpair : Fast (@Event.R b) (@Event.N b) (@Event.input b)
      (fun e : Event b => (e.input, controlTally e)) :=
    (Fast.easy hfit Easy.identity).pair hD
  exact hpair.thenDo ((Fast.easy hpair.finish hdrOf_easy).eq
    (fun e => (parentHeader_eq e).symm))

#print axioms parentHeader_eq
#print axioms header
end
end AdaptiveTape.NativeFourier.ThinRun.CutHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

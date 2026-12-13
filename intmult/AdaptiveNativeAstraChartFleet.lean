/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartMasks
import AdaptiveNativeAstraChartStrips

/-! All columns of the real bank at once. Row extraction is performed by
one segmentation, not by applying an indexed scanner for every label. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices NativeStrideGather
open NativeLabelWire NativeTileInject InterchangeFrameExec InterchangeStepLedger Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}

abbrev FlagSet (j : StrideStage cutoff parameter) (p k : ℕ) := Fin (cols j) → Face p k

def items (F : FlagSet j p k) : List (Item j p k) := List.ofFn (fun e => (F e,label j e))
def flags (ha : a j = hammingReserve p k) (F : FlagSet j p k) := List.ofFn (fun e => bitsOf ha (F e))

def combine (z : (Radices.Meta × TapeBuffer) × List Word) : Radices.Meta × List Fingers :=
  (z.1.1,zipFair ([] : Word) ([] : TapeBuffer) (z.2,divide (z.1.1.2,z.1.2)))

theorem combine_easy : Easy combine := by
  have h : Easy (fun z : (Radices.Meta × TapeBuffer) × List Word => divide (z.1.1.2,z.1.2)) :=
    Easy.compose (by fun_prop) divide_easy
  exact (Easy.fst.compose Easy.fst).pair ((Easy.snd.pair h).compose (easy_zip _ _))

theorem align (ha : a j = hammingReserve p k) (F : FlagSet j p k) :
    zipFair ([] : Word) ([] : TapeBuffer) (flags ha F,strips j) = (items F).map (fingers ha) := by
  have ht := fair (fun e : Fin (cols j) => bitsOf ha (F e)) (fun e => (label j e).code)
    (List.finRange (cols j)) ([] : Word) ([] : TapeBuffer)
  rw [flags,strips,items,List.map_ofFn,List.ofFn_eq_map,List.ofFn_eq_map,List.ofFn_eq_map]; exact ht

variable (H : Ready cutoff parameter)

abbrev Fleet := (i : WidePacket cutoff) → FlagSet (Jb H i) (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i)
abbrev X := H.clock.radices.metaStock.pair H.clock.radices.xStock

namespace Fleet
variable {H} (F : Fleet H)

def masks : Masks H where
  requests i := items (F i)
  paid i := by rw [items,List.length_ofFn]; exact cols_le _ _

abbrev code (i : WidePacket cutoff) := flags (reserve_eq H i) (F i)

private theorem rule (ha : a j = hammingReserve p k) (f : FlagSet j p k)
    (ctx : Radices.Meta) (x : TapeBuffer) (hc : ctx.2 = marks (strideLabels j))
    (hx : x = inject (bits (strideLabels j))) :
    combine ((ctx,x),flags ha f) = (ctx,(items f).map (fingers ha)) := by
  unfold combine; dsimp only; rw [hc,hx,divide_eq,align]

private theorem header (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (D.metaStock.get i).2 = marks (strideLabels (D.job i)) := by
  simp only [metaStock,Radices.context]

theorem issued (i : WidePacket cutoff) : combine ((X H).get i,F.code i) = F.masks.context.get i := by
  let D := H.clock.radices
  have hx := congrFun ((NativeAstraChart.Input.base D).trans (NativeAstraChart.Input.initial D)) i
  simp only [X,Stock.pair,Masks.context,Masks.source,Masks.entries,masks,code]
  exact rule (reserve_eq H i) (F i) (D.metaStock.get i) (D.xStock.get i) (header D i) hx

private theorem supply (m : Stock cutoff parameter Radices.Meta) (x : Stock cutoff parameter TapeBuffer)
    (y : Stock cutoff parameter (Radices.Meta × List Fingers)) (w : WidePacket cutoff → List Word)
    (hw : Pass (Setup.scale (parameter := parameter)) m.get w)
    (he : ∀ i, combine ((m.pair x).get i,w i) = y.get i) : Scoped (m.pair x) y (fun _ => []) := by
  have h := stock_paid (m.pair x)
  have hk : Pass (Setup.scale (parameter := parameter)) (m.pair x).get m.get := Pass.easy h _ Easy.fst
  have hg := (Pass.easy h id Easy.identity).pair (hk.trans hw)
  exact Scoped.costed ((hg.post combine combine_easy).eq he)

theorem dispatch (hp : Setup.Makes H.clock.radices F.code) :
    Scoped (X H) F.masks.plates.target F.masks.plates.calls := by
  have hu : Pass (Setup.scale (parameter := parameter)) H.clock.radices.metaStock.get F.code := by
    simp only [metaStock]; exact hp
  exact (supply H.clock.radices.metaStock H.clock.radices.xStock _ _ hu F.issued).before F.masks.execute

#print axioms align
#print axioms issued
#print axioms dispatch
end Fleet
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

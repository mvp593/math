/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartVisit

/-! Uniform mint of all temporary controls for a cross query, from the
actual stage `Meta`, two unary slot locations and the stock. -/
namespace AdaptiveTape.NativeAstraChart.Visit
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip.Dims
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeLiveFrame NativeMergeDims InterchangeFrameExec InterchangePivotHeader
open Layout
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter}

abbrev Makes {X : Type} [Codec X] (x : Visit D → X) := Pass E wire x

theorem read {X : Type} [Codec X] (w : Wire → X) (h : Easy w) :
    Makes (fun v : Visit D => w v.wire) := Pass.easy wire_paid w h

theorem offset (loc : (v : Visit D) → Loc v.j)
    (h : Makes (fun v => tally (loc v).val)) :
    Makes (fun v => tally (start v.j (loc v))) := by
  have hf : Makes (fun v : Visit D => tally (f v.j)) :=
    read (fun z => z.1.1.1.2.2.2.2.2.2.2.2.2) (by fun_prop)
  have hp : NativeAstraChart.Fits E (fun v => (loc v).val * f v.j) := by
    refine ⟨1,fun v => ?_⟩
    dsimp only
    have ha : frag v.j + (loc v).val * f v.j + f v.j ≤ v.p.n := inside v.j _
    have hb := v.n_le; have hc := v.vol_paid
    omega
  have hb : Makes (fun v : Visit D => tally (frag v.j)) :=
    read (fun z => z.1.1.1.1.2.1) (by fun_prop)
  exact ((hb.pair (Pass.product h hf hp)).post (fun z => z.1 ++ z.2) (by fun_prop)).eq
    (fun _ => mergeTally _ _)

theorem ticket : Makes (fun v : Visit D => v.sheet.cut.ticket) := by
  have hl : Makes (fun v : Visit D => tally v.l.val) := read (fun z => z.1.2.1) (by fun_prop)
  have hr : Makes (fun v : Visit D => tally v.r.val) := read (fun z => z.1.2.2) (by fun_prop)
  have hw : Makes (fun v : Visit D => tally (f v.j)) :=
    read (fun z => z.1.1.1.2.2.2.2.2.2.2.2.2) (by fun_prop)
  exact (offset l hl).pair ((offset r hr).pair hw)

def withBit (h : Header) : Header := (h.1,tally 2 :: h.2.1,h.2.2)

theorem header : Makes (fun v : Visit D => v.sheet.cut.parentHeader) := by
  have he : Easy withBit := by unfold withBit; fun_prop
  exact read (fun z => withBit z.1.1.1.1.1) (Easy.compose (by fun_prop) he)

/-- Produce the escaped cap tally, in O(m+1), not by computing m from
one selected record. -/
def widthTally (z : Tally) : Tally :=
  let t := ruler (born (z ++ tally 2).length) ++ tally 2
  t ++ t

theorem widthTally_easy : Easy widthTally := by
  have hh : Easy (fun z : Tally => ruler (born (z ++ tally 2).length) ++ tally 2) := by
    have hb := (show Easy (fun z : Tally => z ++ tally 2) by fun_prop).compose easy_chart
    have hu := Easy.ruler hb
    fun_prop
  unfold widthTally; dsimp only; fun_prop

theorem widthTally_eq (k : ℕ) : widthTally (tally k) = tally (2*wordCap k) := by
  have hr (l : Word) : ruler l = tally l.length := (recover_tally _).symm.trans (by simp)
  simp only [widthTally,mergeTally,tally_length,hr,wordCap,Nat.two_mul]

theorem capTape : Makes (fun v : Visit D => tally (2*v.cap)) := by
  have hh : Makes (fun v : Visit D => tally v.arity) := read (fun z => z.1.1.1.2.1) (by fun_prop)
  exact (hh.post widthTally widthTally_easy).eq (fun _ => widthTally_eq _)

/-- Generate the actual stock count using the prefix and full width
from the compact description. The doubling is for the binary spectator. -/
theorem doubled : Makes (fun v : Visit D => tally (2*v.p.rows.count)) := by
  obtain ⟨K,t,r,h,hK⟩ := genStage D
  have hred : Makes (fun v : Visit D => redOf (hdrVal D v.i)) :=
    read (fun z => (z.1.1.1.1.2.1,z.1.1.1.1.1)) (by fun_prop)
  have hk : NativeAstraChart.Fits (E : Visit D → ℕ) (fun v => t v.i + r v.i) := by
    refine ⟨K,fun v => ?_⟩
    have hv : vol v.i + 1 ≤ v.E + 1 := v.vol_paid.trans (Nat.le_succ _)
    exact (Nat.le_add_right _ _).trans ((hK v.i).trans (Nat.mul_le_mul_left _ hv))
  have hpair : Makes (fun v : Visit D => (tally (profP D v.i),tally (profW D v.i))) :=
    hred.trans (Pass.ofTask (h.on i) (hk.mono fun _ => Nat.le_add_right _ _)
       (hk.mono fun _ => Nat.le_add_left _ _))
  have he (v : Visit D) : profP D v.i * profW D v.i = v.p.rows.count :=
    (NativeLiveFragment.stock_count_factor _ _ v.j.1.fragmentFits).symm
  have hp : NativeAstraChart.Fits (E : Visit D → ℕ) (fun v => profP D v.i * profW D v.i) := by
    refine ⟨1,fun v => ?_⟩
    dsimp only
    rw [he,Nat.one_mul]
    have hle : v.p.rows.count ≤ v.V :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos v.p.w)).trans (Nat.le_add_right _ _)
    exact hle.trans ((Nat.le_succ _).trans (v.vol_paid.trans (Nat.le_succ _)))
  have hcnt := Pass.product (hpair.post Prod.fst Easy.fst) (hpair.post Prod.snd Easy.snd) hp
  apply (hcnt.post (fun z => z ++ z) (by fun_prop)).eq
  exact fun v => by rw [mergeTally,he,Nat.two_mul]

private theorem mkCounts {I : Type} {e : I → ℕ}
    (j : I → NativeStrideGather.StrideStage cutoff parameter)
    (header : I → StageHeader) (l r : I → Tally) (bs : I → TapeBuffer)
    (h : NativeAstraChart.Fits e (fun i => size
      (((header i,marks (NativeStrideGather.strideLabels (j i))),l i,r i),bs i))) :
    Pass e (fun i => (((header i,marks (NativeStrideGather.strideLabels (j i))),l i,r i),bs i))
      (fun i => List.replicate (live (j i)) (tally (src (j i)).w)) := by
  have g : Easy (fun z : Wire => rowCounts z.1.1.2) := Easy.compose (by fun_prop) rowCounts_easy
  exact (Pass.easy h _ g).eq (fun i => marks_counts (j i))

theorem counts : Makes (fun v : Visit D => List.replicate (live v.j) (tally (src v.j).w)) :=
  mkCounts j (fun v => hdrVal D v.i) (fun v => tally v.l.val) (fun v => tally v.r.val)
    (fun v => serialize v.x) wire_paid

/-- No extra control stream is assumed. -/
theorem controls : Makes (fun v : Visit D => v.sheet.raw) := by
  have hx : Makes (fun v : Visit D => serialize v.x) := read Prod.snd Easy.snd
  exact (ticket.pair header).pair (doubled.pair (counts.pair (capTape.pair hx)))

#print axioms ticket
#print axioms capTape
#print axioms doubled
#print axioms controls
end
end AdaptiveTape.NativeAstraChart.Visit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

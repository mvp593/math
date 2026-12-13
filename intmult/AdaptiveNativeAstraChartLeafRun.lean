/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartLeaf
import AdaptiveNativeAstraChartDispatch
import AdaptiveNativeAstraChartControls

/-! A repeated pivot exchange uses a compact label-local header. Rebuilding
all intermediate counts is linear in one label volume, not the full job. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Leaf
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip.Dims
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeLiveFrame NativeMergeDims NativeLiveFragment InterchangeFrameExec
open Layout
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

abbrev Makes {X : Type} [Codec X] (x : Leaf cutoff parameter → X) := Pass E wire x

theorem read {X : Type} [Codec X] (w : Wire → X) (h : Easy w) :
    Makes (fun v : Leaf cutoff parameter => w v.wire) := Pass.easy wire_paid w h

theorem offset (loc : (v : Leaf cutoff parameter) → Loc v.j)
    (h : Makes (fun v => tally (loc v).val)) :
    Makes (fun v => tally (left v.j (loc v))) := by
  have hf : Makes (fun v : Leaf cutoff parameter => tally (f v.j)) :=
    read (fun z => z.1.1.2.2.1) (by fun_prop)
  have hp : NativeAstraChart.Fits E (fun v => (loc v).val * f v.j) := by
    refine ⟨1,fun v => ?_⟩
    have ha := inside v.ok (loc v)
    have hb : (thin v.j).n ≤ v.E := (dim_le _).trans (paid _)
    change (src v.j).n - moved v.j ≤ _ at hb
    dsimp only; omega
  have hb : Makes (fun v : Leaf cutoff parameter => tally (small v.j)) :=
    read (fun z => z.1.1.2.1) (by fun_prop)
  exact ((hb.pair (Pass.product h hf hp)).post (fun z => z.1 ++ z.2) (by fun_prop)).eq
    (fun _ => mergeTally _ _)

theorem ticket : Makes (fun v : Leaf cutoff parameter => v.sheet.cut.ticket) := by
  have hl : Makes (fun v : Leaf cutoff parameter => tally v.l.val) := read (fun z => z.1.2.1) (by fun_prop)
  have hr : Makes (fun v : Leaf cutoff parameter => tally v.r.val) := read (fun z => z.1.2.2) (by fun_prop)
  have hw : Makes (fun v : Leaf cutoff parameter => tally (f v.j)) :=
    read (fun z => z.1.1.2.2.1) (by fun_prop)
  exact (offset l hl).pair ((offset r hr).pair hw)

theorem header : Makes (fun v : Leaf cutoff parameter => v.sheet.cut.parentHeader) := by
  have he : Easy Visit.withBit := by unfold Visit.withBit; fun_prop
  exact read (fun z => Visit.withBit z.1.1.1) (Easy.compose (by fun_prop) he)

abbrev reduced (v : Leaf cutoff parameter) := Rulers.red (thin v.j) (small v.j)

theorem doubled : Makes (fun v : Leaf cutoff parameter => tally (2*(thin v.j).rows.count)) := by
  obtain ⟨K,t,r,h,hK⟩ := pwGenR_bounded
  have hred : Makes (reduced : Leaf cutoff parameter → RedInput) :=
    read (fun z => (z.1.1.2.1,z.1.1.1)) (by fun_prop)
  have hk : NativeAstraChart.Fits (E : Leaf cutoff parameter → ℕ) (fun v => t v.reduced + r v.reduced) := by
    refine ⟨K*72,fun v => ?_⟩
    have hu := hK v.reduced (Rulers.rooms _ _)
    rw [Nat.mul_assoc]
    apply le_trans (le_trans (Nat.le_add_right _ _) hu); apply Nat.mul_le_mul_left
    have h₁ : (thin v.j).rows.count ≤ v.E := (row_le _).trans (paid _)
    have h₂ : budgetR v.reduced ≤ 72*(thin v.j).rows.count := Rulers.price _ _ (small_n v.ok)
    omega
  have hpair : Makes (fun v : Leaf cutoff parameter =>
      (tally (prefixCount (thin v.j)),tally (liveWidthStock (thin v.j) (small v.j)))) := by
    have hh : Pass E (reduced : Leaf cutoff parameter → RedInput)
        (fun v => (pOfR v.reduced,wOfR v.reduced)) :=
      Pass.ofTask (h.on reduced) (hk.mono fun _ => Nat.le_add_right _ _)
        (hk.mono fun _ => Nat.le_add_left _ _)
    exact (hred.trans hh).eq (fun v => congrArg₂ Prod.mk (Rulers.pref _ _) (Rulers.wid _ _))
  have he (v : Leaf cutoff parameter) :
      prefixCount (thin v.j) * liveWidthStock (thin v.j) (small v.j) = (thin v.j).rows.count :=
    (stock_count_factor _ _ (small_n v.ok)).symm
  have hp : NativeAstraChart.Fits (E : Leaf cutoff parameter → ℕ) (fun v =>
      prefixCount (thin v.j) * liveWidthStock (thin v.j) (small v.j)) := by
    refine ⟨1,fun v => ?_⟩
    dsimp only; rw [he,Nat.one_mul]
    exact (row_le _).trans ((paid _).trans (Nat.le_succ _))
  have hcnt := Pass.product (hpair.post Prod.fst Easy.fst) (hpair.post Prod.snd Easy.snd) hp
  exact (hcnt.post (fun z => z ++ z) (by fun_prop)).eq (fun v => by rw [mergeTally,he,Nat.two_mul])

theorem controls : Makes (fun v : Leaf cutoff parameter => v.sheet.raw) := by
  have hx : Makes (fun v : Leaf cutoff parameter => serialize v.x) := read Prod.snd Easy.snd
  have hm : Makes (fun v : Leaf cutoff parameter => marksOne v.j) :=
    read (fun z => z.1.1.2.2.2.2) (by fun_prop)
  have hc : Makes (fun v : Leaf cutoff parameter => tally (2*v.cap)) :=
    read (fun z => z.1.1.2.2.2.1) (by fun_prop)
  exact (ticket.pair header).pair (doubled.pair (hm.pair (hc.pair hx)))

theorem run : ∃ r : FrameStage (Leaf cutoff parameter) (fun v => send v.wire)
    (fun v => send v.sheet.result), (∀ v, r.calls v = [v.sheet.child]) ∧ NativeAstraChart.Fits E r.localCost := by
  have hv : NativeAstraChart.Fits (E : Leaf cutoff parameter → ℕ) (fun v => v.sheet.packetCost) :=
    ⟨28,fun v => v.payload_paid.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact Sheet.dispatch (v := sheet) controls hv

#print axioms doubled
#print axioms controls
#print axioms run
end
end AdaptiveTape.NativeAstraChart.Slab.Leaf
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

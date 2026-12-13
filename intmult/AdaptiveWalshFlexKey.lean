/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexReserve
import AdaptiveWalshAstraPredictWire
import AdaptiveWalshAstraPredictRoute

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip Staff Carry
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open Controlled.PositionProgram.FlexStream (spanBits)
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft Filter
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 490000

abbrev Tag := Tally × Tally × Tally

def tag {k : ℕ} (q : Gate k) : Tag :=
  (tally (label k q.1).val,tally q.2.1.val,tally q.2.2.val)

def key (p : Parent) (q : Gate p.k) := send (Mint.wire p,tag q)

structure Item where
  p : Parent
  good : Route.Good p p.k
  q : Gate p.k

def scale (z : Item) := z.p.k

theorem arity_dom : Dom id A := by
  apply (Regime.Small.extent Mint.arity).mono
  intro k
  change A k ≤ size (tally (A k))
  simp [size_tally]; omega

theorem labels_dom : Dom id labelWidth := by
  apply (Regime.Small.extent Mint.labels).mono
  intro k
  change labelWidth k ≤ size (tally (labelWidth k))
  simp [size_tally]; omega

theorem key_dom : Dom scale (fun z => (key z.p z.q).count) := by
  have a := arity_dom.map scale
  have l := labels_dom.map scale
  have w := ((Dom.const scale 1176).mul (Dom.base scale)).add (Dom.const _ 69)
  apply ((w.add ((Dom.const scale 2).mul (l.add (a.add a)))).add (Dom.const _ 6)).mono
  intro z
  have h := Header.scale_le_of_count (A_ge_two z.p.k) z.p.s z.good.high
  have hw : z.p.s.w = 96*z.p.k+4 := z.good.width
  have hl : (label z.p.k z.q.1).val < labelWidth z.p.k := (label _ z.q.1).isLt
  have hd := z.q.2.1.isLt
  have hs := z.q.2.2.isLt
  simp only [Header.scale] at h
  change size (Mint.wire z.p,tag z.q) ≤ _
  simp only [Mint.wire,tag,size_prod,size_tally,tally_length,scale] at h ⊢
  omega

def itemReg : Regime Item := ⟨scale,fun z => key z.p z.q,key_dom⟩

theorem itemInfo : GateInfo itemReg Item.p Item.q := by
  have data : itemReg.Has (fun z => (Mint.wire z.p,tag z.q)) := Regime.self
  have wire := data.ez Easy.fst
  have k := Mint.readWidth Item.p (fun z => z.good.width) wire
  have ar : Realizes itemReg (fun z => A z.p.k) := k.chain (Task.BT.map Mint.arity scale)
  have L : Realizes itemReg (fun z => grow (A z.p.k) z.p.s.level) :=
    wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have span : Realizes itemReg (fun z => spanBits (predecessor z.p.k) z.p.s) := by
    convert L.dividing ar using 1
    funext z
    unfold spanBits predecessor grow
    have pos := arity_pos z.p.k
    rw [Nat.sub_add_cancel pos]
    have eq : 2*A z.p.k ^ z.p.s.level = A z.p.k * (2*A z.p.k^(z.p.s.level-1)) := by
      rw [Nat.mul_left_comm (A _) 2,← pow_succ',Nat.sub_add_cancel z.p.hl]
    rw [eq,Nat.mul_div_cancel_left _ pos]
  have width : Realizes itemReg (fun z => z.p.s.w+1) := wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
  have pref : Figure itemReg (fun z => z.p.s.pref) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun _ => Header.binary_value _⟩
  have suff : Figure itemReg (fun z => z.p.s.suff) :=
    ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun _ => Header.binary_value _⟩
  have t := data.ez Easy.snd
  exact ⟨⟨fun z => (predecessor_large _).1,fun z => z.p.hl,ar.minused (Realizes.fix 1),span,width,pref,suff⟩,
    k.chain (Task.BT.map Mint.labels scale),k.chain (Task.BT.map Mint.shifts scale),
    t.ez Easy.fst,t.ez (Easy.snd.compose Easy.fst),t.ez (Easy.snd.compose Easy.snd)⟩

/-- Uniform in the chart: only a wire and three short tallies per instruction. -/
theorem primitive (p : InterchangeProgram) : ∃ N : ℕ, ∀ {I : Type} (P : I → Parent)
    (s : (i : I) → Chart (P i).k) (_ : ∀ i, Route.Good (P i) (P i).k) (_ : ∀ i, N ≤ (P i).k),
    Primitive P s (fun i => key (P i)) (fun i => stepTime p (P i)) (fun i => stepRoom (P i)) := by
  obtain ⟨d,h,run⟩ := passTask p itemInfo (fun z => z.good.width)
  obtain ⟨N,big⟩ := eventually_atTop.1 (reserve_eventual h d)
  refine ⟨N,?_⟩
  intro I P s good large
  let pick (z : Visit P s) : Item := ⟨P z.1,good z.1,z.2.1.val⟩
  exact run pick (fun z => z.2.2) (fun z => big _ (large z.1))

#print axioms primitive
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

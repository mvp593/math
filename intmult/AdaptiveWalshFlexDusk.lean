/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBeads
import AdaptiveWalshFlexCodec
import AdaptiveWalshFlexRulers

/-! A sharp aligned XOR on the caller's actual list of fixed-point records.
The two count hypotheses below only require polynomial spectator reserves. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Carry Staff Space PhysicalWalsh.XorSweep
open _root_.AdaptiveTape.PositionSharpRate _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 420000

variable {X : Type} {r : Regime X}

theorem table_dom {C : ℝ} (hc : 0 ≤ C) {k : X → ℕ} (hk : Realizes r k) :
    Dom r.scale (fun x => table C (k x)) := by
  obtain ⟨e,h⟩ := table_high hc
  have width : Dom r.scale (fun x => k x+1) := by
    apply (Regime.Small.extent hk).mono
    intro x
    change k x+1 ≤ size (tally (k x))
    rw [size_tally,tally_length]; omega
  apply ((Dom.const _ (table C 0)).add (((Dom.const _ 2).mul width).pow e)).mono
  intro x
  rcases Nat.eq_zero_or_pos (k x) with hz|hp
  · rw [hz]; exact Nat.le_add_right ..
  refine (h _ hp).trans (le_trans ?_ (Nat.le_add_left ..))
  rw [payloadBits,Nat.mul_comm e,pow_mul]
  apply Nat.pow_le_pow_left
  have z := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < k x+1 by omega)
  have d : 0 < Nat.clog 2 (k x+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simp [hp])
  calc
    _ = 2 * 2^(Nat.clog 2 (k x+1)-1) := by rw [← pow_succ',Nat.sub_add_cancel d]
    _ ≤ _ := Nat.mul_le_mul_left _ z.le

def total (N L S : ℕ) := N * 2^(3*L) * S

theorem recordXor (p : InterchangeProgram) {N L S w : X → ℕ}
    (hn : Figure r N) (hl : Realizes r L) (hs : Figure r S) (hw : Realizes r (fun x => w x + 1))
    (pn : ∀ x, 0 < N x) (ps : ∀ x, 0 < S x) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (f : (y : Y) → ℕ → Dusk.Grain (w (pick y))),
      (∀ y, H * (r.scale (pick y)+1)^D ≤ min (N (pick y)) (S (pick y))) →
      let n y := total (N (pick y)) (L (pick y)) (S (pick y))
      let V y := n y * (2*(w (pick y)+1))
      BoundedTask (fun y => V y * table p.packetTimeConstant (3*L (pick y))) V
        (fun y => .fork (r.header (pick y)) (send (records (n y) (f y))))
        (fun y => send (records (n y) (f y ∘ directedRead (L (pick y)) (S (pick y))))) := by
  have hc := p.packetTimeConstant_pos.le
  have top := ordinalStation hn pn
  have low := (ordinalStation hs ps).product (ordinalStation
    (Figure.of_spoken ((Realizes.fix 2).times hw)) (fun _ => by positivity))
  have hk := (Realizes.fix 3).times hl
  obtain ⟨d,h,core⟩ := flatXor p top hk low
  have pow := (Dom.const r.scale h).mul (((Dom.base r.scale).add (Dom.const _ 1)).pow d)
  obtain ⟨D,H,cap⟩ := (r.gauge.add pow).add ((Dom.const _ 25).mul (table_dom hc hk))
  refine ⟨D,H,?_⟩
  intro Y pick f reserve n V
  have fits y : (r.header (pick y)).count + h*(r.scale (pick y)+1)^d +
      25*table p.packetTimeConstant (3*L (pick y)) ≤ min (N (pick y)) (S (pick y)) :=
    (cap _).trans (reserve y)
  have pay y : h*(r.scale (pick y)+1)^d ≤ min (Series.natural (N (pick y))).count
      (tail (S (pick y)) (w (pick y))).count := by
    simp only [tail,Series.count_cart,Series.count_natural]
    have := fits y
    have q : S (pick y) ≤ S (pick y) * (2*(w (pick y)+1)) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have rate y : 25*table p.packetTimeConstant (3*L (pick y)) ≤ (Series.natural (N (pick y))).count := by
    rw [Series.count_natural]; have := fits y; omega
  have run := core pick (fun y => field _ _ _ (f y)) pay rate
  have count y : N (pick y) ≤ n y := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (Nat.le_mul_of_pos_right _ (ps _))
  have size y : volume (Series.natural (N (pick y))).count (3*L (pick y))
      (tail (S (pick y)) (w (pick y))).count = V y := by
    simp only [tail,Series.count_cart,Series.count_natural,V,n,total,volume,Nat.mul_assoc]
  refine recordAdapter n (w ∘ pick) _ (r.header ∘ pick) f _ (fun y => (pn _).trans_le (count y))
    (fun y => ?_) (fun y => Nat.le_mul_of_pos_right _ (table_positive hc _)) ?_
  · have q : (r.header (pick y)).count ≤ N (pick y) := by have := fits y; omega
    exact (q.trans (count y)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact run.conform (fun y => congrArg (· * _) (size y)) size
    (fun y => congrArg (Tree.fork _) (deck_eq _ _ _ (f y))) (fun y => deck_out _ _ _ (f y))

#print axioms table_dom
#print axioms recordXor
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

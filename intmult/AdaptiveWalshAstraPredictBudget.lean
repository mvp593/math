/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictHeaders
import AdaptiveWalshRectangleSchedule
import AdaptiveWalshEmittedRates

/-! The whole predictor control packet, including the choice-ordered free
incidence lists, fits a polynomial in the compact scale. This does not by
itself generate those incidence lists. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
open WalshGeneratedPhysical VisitSplice VisitCountBound
open private finrank_targetSpan_le finrank_orthogonal_le from AdaptiveWalshFreeRequests
open private mint_wire_size_compact from AdaptiveWalshVisitWireMint
noncomputable section
set_option maxHeartbeats 1200000

theorem lanes_length (k : ℕ) : (scheduledFreeRoles k).length = W k := by
  change (Finset.univ : Finset (Lane k)).toList.length = _
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_congr (label k),Fintype.card_fin,mul_comm]
  rfl

private theorem sized {X Y : Type} [Codec Y] (f : X → Y) (xs : List X) {B : ℕ}
    (bound : ∀ x, size (f x) ≤ B) : size (xs.map f) ≤ xs.length * (B + 1) + 1 := by
  rw [← List.ofFn_getElem_eq_map]
  exact PhysicalWalshBank.size_rows_le _ B (fun _ => bound _)

private theorem roles_size (k : ℕ) (rs : List (Lane k)) (h : rs.length ≤ W k) :
    size (rs.map laneKey) ≤ W k * (2 * W k + 1 + 1) + 1 := by
  apply (sized laneKey rs (B := 2 * W k + 1) (fun r => ?_)).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  simp only [laneKey,size_tally,tally_length]
  have := (role r.1 r.2).isLt; omega

def freeBound (k : ℕ) := 4 * (Geom k).D + 2 * (W k * (2 * W k + 1 + 1) + 1) + 5

theorem freeSeed_size {k : ℕ} (rs : List (Lane k)) (h : rs.length ≤ W k) (f : Rect k) :
    size (freeSeed rs f) ≤ freeBound k := by
  have hs : srcRank f ≤ (Geom k).D := finrank_targetSpan_le _ _ f
  have ht : dstRank f ≤ (Geom k).D := finrank_orthogonal_le _ _ f
  have hb (g : Lane k → Bool) := roles_size k (rs.filter g) ((List.length_filter_le _ _).trans h)
  have a := hb (fun r => decide (r.1 ∈ bitSources f.val))
  have b := hb (fun r => decide (r.1 ∈ bitTargets f.val))
  simp only [freeSeed,freeBound,size_prod,size_tally,tally_length]; omega

theorem width_dom : Dom compactBound W := (Dom.base _).mono (by
  intro k; have := W_le_poly k; unfold compactBound; omega)

theorem dimension_dom : Dom compactBound (fun k => (Geom k).D) := by
  apply ((Dom.const _ 8).mul (width_dom.pow 2)).mono
  intro k
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (commonAxes_le k)

private theorem freeBound_dom : Dom compactBound freeBound := by
  have two := Dom.const compactBound 2
  have one := Dom.const compactBound 1
  exact (((Dom.const _ 4).mul dimension_dom).add (two.mul
    ((width_dom.mul (((two.mul width_dom).add one).add one)).add one))).add (Dom.const _ 5)

theorem rect_total (k : ℕ) : chargedRectCount k + (freeList k).length ≤ 2 * W k := by
  have h := walshRectangleSchedule_length_le_twiceBatch k
  simp only [walshRectangleSchedule,List.length_append,List.length_map] at h
  exact h

private theorem charged_dom : Dom compactBound (fun k => size (chargedSeed k)) := by
  have hc : Dom compactBound chargedRectCount := ((Dom.const _ 2).mul width_dom).mono
    (fun k => (Nat.le_add_right _ _).trans (rect_total k))
  have hq : Dom compactBound walshQueryCount := width_dom.mono MultiplierWorkDraft.walshQueryCount_le_batch
  have hr : Dom compactBound walshShiftCount := width_dom.mono MultiplierWorkDraft.walshShiftCount_le_batch
  apply (((Dom.const _ 2).mul (((hc.add hq).add hr).add dimension_dom)).add (Dom.const _ 7)).mono
  intro k
  simp only [chargedSeed,size_prod,size_tally,tally_length]; omega

theorem seed_dom : Dom compactBound (fun k => size (seed k)) := by
  have hf : Dom compactBound (fun k => size ((freeList k).map (freeSeed (scheduledFreeRoles k)))) := by
    have hl : Dom compactBound (fun k => (freeList k).length) :=
      ((Dom.const _ 2).mul width_dom).mono (fun k => (Nat.le_add_left _ _).trans (rect_total k))
    apply ((hl.mul (freeBound_dom.add (Dom.const _ 1))).add (Dom.const _ 1)).mono
    exact fun k => sized _ _ (freeSeed_size (scheduledFreeRoles k) (lanes_length k).le)
  have hd : Dom compactBound walshWindowDegree := (width_dom.pow 5).mono windowDegree_le_W_pow_five
  apply ((((Dom.const _ 2).mul hd).add charged_dom).add (hf.add (Dom.const _ 3))).mono
  intro k
  simp only [seed,filmSeed,size_prod,size_tally,tally_length,chargedSeed]; omega

theorem input_dom : Dom (fun i : Index => compactBound i.1.val.k) regime.scale := by
  have a := (seed_dom.add (Dom.const _ 1)).map (fun i : Index => i.1.val.k)
  apply ((Dom.base (fun i : Index => compactBound i.1.val.k)).add a).mono
  intro i
  change size (input i.1.val) ≤ _
  rw [input,size_prod]
  have h := mint_wire_size_compact i.1
  dsimp only; omega

theorem compactHeaders : ∃ d C : ℕ,
    let t (i : Index) := C * (compactBound i.1.val.k + 1)^d
    BoundedTask t t (fun i => send (input i.1.val))
      (fun i => send ((i.1.val.predictorVisits i.2).map i.1.val.ins)) := by
  obtain ⟨d,C,r⟩ := predictorHeaders
  obtain ⟨d',C',h⟩ := (Dom.const _ C).mul ((input_dom.add (Dom.const _ 1)).pow d)
  exact ⟨d',C',r.mono h h⟩

#print axioms seed_dom
#print axioms compactHeaders
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

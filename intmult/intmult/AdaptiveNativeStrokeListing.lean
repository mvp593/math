/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesRoute
import AdaptiveNativeStrokeRank
namespace AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
  OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape
open OAI.Computability.NearSquareRoot.Interchange.StageScript
open OAI.Computability.NearSquareRoot.Interchange.StageLedger
open OAI.Computability.NearSquareRoot.Interchange.StageRoute
open AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- Listing length of any stage script is its unit cost: every route
instruction is counted exactly once, regardless of its paid `quote`. -/
theorem listing_length_eq_cost_one {T E A D : Type} (t : StageScript.Program T E A D) :
    (listing t).length = StageScript.cost (fun _ => 1) t := by
  induction t with
  | table => rfl
  | route src move => simp [listing, StageScript.cost_route, Finset.sum_const, Finset.card_univ]
  | seq t w ih ik => simp [listing, StageScript.cost_seq, ih, ik]

variable {p k m : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]

/-- **Exact listing count of the literal Pivot plan.** -/
theorem plan_listing_length (a : E →+ E) (b : Fin m → E →+ E) :
    (listing (AstraPivot.plan p k a b)).length
    = 6 * Fintype.card (AstraPivot.Lbl p k) + m * Fintype.card (AstraPivot.Lbl p k)
      + Fintype.card (Endpoint (nodeRectangles p k) false)
      + m * Fintype.card (Endpoint (nodeRectangles p k) false)
      + 2 * m * Fintype.card (HammingRectangleKey p k (Fact.out : p.Prime).pos)
      + m * Fintype.card (RankTerm (nodeRectangles p k) true (AstraPivot.select p k).row)
      + m * Fintype.card (RankTerm (nodeRectangles p k) false (AstraPivot.select p k).col)
      + m * Fintype.card (Endpoint (nodeRectangles p k) true)
      + Fintype.card (Endpoint (nodeRectangles p k) true) := by
  rw [listing_length_eq_cost_one]
  unfold AstraPivot.plan StageRoute.stage StageRoute.partials StageRoute.mix
    StageRoute.scatter StageRoute.collect
  simp only [StageScript.cost_seq, StageScript.cost_route, StageScript.cost_table]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Endpoint cardinality is at most labels times incidence. -/
theorem card_endpoint_le_incidence (side : Bool) :
    Fintype.card (Endpoint (nodeRectangles p k) side)
      ≤ Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k := by
  apply StageLedger.card_endpoint_le
  intro v
  exact hamming_incident_le p k (Fact.out : p.Prime).pos side v

/-- Rank-term cardinality is at most rank times `(1 + incidence)`. -/
theorem card_rankTerm_le_incidence (side : Bool)
    (sel : Fin (hammingLabelMatrix p (2 ^ k)).rank → AstraPivot.Lbl p k) :
    Fintype.card (RankTerm (nodeRectangles p k) side sel)
      ≤ (hammingLabelMatrix p (2 ^ k)).rank * (1 + AstraPivot.incidence p k) := by
  have h := StageLedger.card_rankTerm_le (nodeRectangles p k) side sel
    (inc := AstraPivot.incidence p k) (fun v =>
      hamming_incident_le p k (Fact.out : p.Prime).pos side v)
  simpa [Fintype.card_fin] using h

/-- **Explicit template bound for the full listing.** -/
theorem plan_listing_length_le_template (a : E →+ E) (b : Fin m → E →+ E) :
    (listing (AstraPivot.plan p k a b)).length
      ≤ 6 * Fintype.card (AstraPivot.Lbl p k) + m * Fintype.card (AstraPivot.Lbl p k)
        + Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k
        + m * (Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k)
        + 2 * m * Fintype.card (HammingRectangleKey p k (Fact.out : p.Prime).pos)
        + m * ((hammingLabelMatrix p (2 ^ k)).rank * (1 + AstraPivot.incidence p k))
        + m * ((hammingLabelMatrix p (2 ^ k)).rank * (1 + AstraPivot.incidence p k))
        + m * (Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k)
        + Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k := by
  rw [plan_listing_length]
  have hEf := card_endpoint_le_incidence (p := p) (k := k) false
  have hEt := card_endpoint_le_incidence (p := p) (k := k) true
  have hRTt := card_rankTerm_le_incidence (p := p) (k := k) true (AstraPivot.select p k).row
  have hRTf := card_rankTerm_le_incidence (p := p) (k := k) false (AstraPivot.select p k).col
  have hmEf : m * Fintype.card (Endpoint (nodeRectangles p k) false)
      ≤ m * (Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k) :=
    Nat.mul_le_mul_left m hEf
  have hmEt : m * Fintype.card (Endpoint (nodeRectangles p k) true)
      ≤ m * (Fintype.card (AstraPivot.Lbl p k) * AstraPivot.incidence p k) := by
    exact Nat.mul_le_mul_left m hEt
  have hmRTt : m * Fintype.card (RankTerm (nodeRectangles p k) true (AstraPivot.select p k).row)
      ≤ m * ((hammingLabelMatrix p (2 ^ k)).rank * (1 + AstraPivot.incidence p k)) :=
    Nat.mul_le_mul_left m hRTt
  have hmRTf : m * Fintype.card (RankTerm (nodeRectangles p k) false (AstraPivot.select p k).col)
      ≤ m * ((hammingLabelMatrix p (2 ^ k)).rank * (1 + AstraPivot.incidence p k)) :=
    Nat.mul_le_mul_left m hRTf
  omega
#print axioms listing_length_eq_cost_one
#print axioms plan_listing_length
#print axioms plan_listing_length_le_template
end
end AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

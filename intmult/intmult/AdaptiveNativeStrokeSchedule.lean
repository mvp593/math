/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffPin
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSchedule
open NativeSite.AstraMint NativeFourier
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open Interchange
open AstraPivot
open Interchange.StageScript StageScript Compiles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

variable {p k m f : ℕ} [Fact p.Prime] {E : Type}

/-- The literal-stage schedule traversed with a replacement letter script
`emitBy`, in place of `Pin.emit`.  Table instructions contribute no slots;
a route contributes the gate trace of `emitBy (move b)` for every output
register `b`, in enumeration order; sequencing concatenates. -/
def scheduleBy (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k (2 ^ f) m)) :
    {A B : Type} → Program (AstraPivot.Op p k m) E A B → List (AstraPivot.Slot p k m)
  | _, _, @Program.table _ _ _ _ _ _ _ => []
  | _, _, @Program.route _ _ _ _ _ fb _ move => (@Finset.univ _ fb).toList.flatMap
      (fun b => AstraPivot.Gate.trace (emitBy (move b)))
  | _, _, .seq before after => scheduleBy emitBy before ++ scheduleBy emitBy after

/-- The length of `scheduleBy emitBy s` is exactly the `Program.cost` of `s`
priced by the trace lengths of `emitBy`. -/
theorem scheduleBy_eq (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k (2 ^ f) m))
    (s : Program (AstraPivot.Op p k m) E A B) :
    (scheduleBy emitBy s).length =
      cost (fun u => (AstraPivot.Gate.trace (emitBy u)).length) s := by
  induction s with
  | table => rfl
  | route src move =>
    rw [scheduleBy, cost_route, List.length_flatMap, Finset.sum_map_toList]
  | seq s t ih ik =>
    rw [scheduleBy, cost_seq, List.length_append, ih, ik]

/-- **General `Pin.schedule_le` analogue for a replacement emitter.**
If every letter trace fits the pinned cap `Compiles.cap p k * quote u`,
every physical program `s` over any register types satisfies
`(scheduleBy emitBy s).length ≤ Compiles.cap p k * cost quote s`. -/
theorem scheduleBy_le (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k (2 ^ f) m))
    (hcap : ∀ u : AstraPivot.Op p k m,
      (AstraPivot.Gate.trace (emitBy u)).length ≤
        AstraPivot.Compiles.cap p k * AstraPivot.quote u)
    (s : Program (AstraPivot.Op p k m) E A B) :
    (scheduleBy emitBy s).length ≤
      AstraPivot.Compiles.cap p k * cost AstraPivot.quote s := by
  rw [scheduleBy_eq]
  induction s with
  | table => simp
  | route src move =>
    rw [cost_route, cost_route, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hcap _
  | seq s t ih ik =>
    rw [cost_seq, cost_seq, mul_add]
    exact Nat.add_le_add ih ik

/-- Explicit template bound for one literal plan under a capped replacement
emitter: the `scheduleBy_le` charge composed with `AstraPivot.conversions`. -/
theorem scheduleBy_plan_le_template
    (emitBy : AstraPivot.Op p k m → List (AstraPivot.Gate p k (2 ^ f) m))
    (hcap : ∀ u : AstraPivot.Op p k m,
      (AstraPivot.Gate.trace (emitBy u)).length ≤
        AstraPivot.Compiles.cap p k * AstraPivot.quote u)
    {E' : Type} [AddCommGroup E'] [Module (ZMod p) E']
    (a : E' →+ E') (b : Fin m → E' →+ E') :
    (scheduleBy emitBy (AstraPivot.plan p k a b)).length ≤
      AstraPivot.Compiles.cap p k * (2 * (1 + AstraPivot.incidence p k) *
        (Fintype.card (AstraPivot.Lbl p k) +
          m * (hammingLabelMatrix p (2 ^ k)).rank)) :=
  (scheduleBy_le emitBy hcap _).trans
    (Nat.mul_le_mul_left _ (AstraPivot.conversions a b p k))

/-- At the pinned stage `k = adaptiveLabelRadixExponent p m` (with `2 ≤ m`),
the capped replacement schedule of one plan is charged by
`cap p k` times the adaptive conversion count. -/
theorem scheduleBy_plan_le_adaptive
    (emitBy : AstraPivot.Op p (adaptiveLabelRadixExponent p m) m →
      List (AstraPivot.Gate p (adaptiveLabelRadixExponent p m) (2 ^ f) m))
    (hcap : ∀ u : AstraPivot.Op p (adaptiveLabelRadixExponent p m) m,
      (AstraPivot.Gate.trace (emitBy u)).length ≤
        AstraPivot.Compiles.cap p (adaptiveLabelRadixExponent p m) * AstraPivot.quote u)
    {E' : Type} [AddCommGroup E'] [Module (ZMod p) E']
    (a : E' →+ E') (b : Fin m → E' →+ E') (hm : 2 ≤ m) :
    (scheduleBy emitBy
      (AstraPivot.plan p (adaptiveLabelRadixExponent p m) a b)).length ≤
      AstraPivot.Compiles.cap p (adaptiveLabelRadixExponent p m) *
        (4 * (1 + AstraPivot.incidence p (adaptiveLabelRadixExponent p m)) *
          Fintype.card (AstraPivot.Lbl p (adaptiveLabelRadixExponent p m))) :=
  (scheduleBy_le emitBy hcap _).trans
    (Nat.mul_le_mul_left _ (AstraPivot.conversions_adaptive a b p hm))

open private factor_pin from AdaptiveNativeAstraTariffPin
/-- **Pinned-stage twice bound for the replacement schedule**, the exact
analogue of `twice_schedule` proved directly from `scheduleBy_le` and
`conversions_adaptive`: two physical batches of a capped replacement
schedule fit `2 * adaptiveNativeCallFactor p B.m * Fintype.card (Lbl p k)`. -/
theorem twice_scheduleBy (B : Batch) {p k : ℕ} [Fact p.Prime]
    (hk : k = adaptiveLabelRadixExponent p B.m) (f : ℕ)
    (emitBy : AstraPivot.Op p k B.m → List (AstraPivot.Gate p k (2 ^ f) B.m))
    (hcap : ∀ u : AstraPivot.Op p k B.m,
      (AstraPivot.Gate.trace (emitBy u)).length ≤
        AstraPivot.Compiles.cap p k * AstraPivot.quote u)
    {E' : Type} [AddCommGroup E'] [Module (ZMod p) E'] (a : E' →+ E') (b : Fin B.m → E' →+ E') :
    B.stages * (2 * (scheduleBy emitBy (AstraPivot.plan p k a b)).length) ≤
      2 * adaptiveNativeCallFactor p B.m * Fintype.card (AstraPivot.Lbl p k) := by
  subst k
  have h := scheduleBy_plan_le_adaptive (p := p) (m := B.m) (f := f) emitBy hcap a b B.arity
  have hcapEq : AstraPivot.Compiles.cap p (adaptiveLabelRadixExponent p B.m) =
      15 * hammingReserve p (adaptiveLabelRadixExponent p B.m) + 1 := by
    have e := Fintype.card_congr (AstraPivot.axisIndex p (adaptiveLabelRadixExponent p B.m))
    rw [Fintype.card_fin] at e
    unfold AstraPivot.Compiles.cap
    rw [e]
  rw [hcapEq] at h
  have z := factor_pin (p := p) (m := B.m) rfl B.stages (stages_le_order B)
  -- h : len ≤ (15*res+1) * (4 * (1+inc) * card)  [after cap rewrite]
  -- z : stages * (4 * (15*res+1) * (1+inc)) ≤ callFactor
  have key : B.stages * (2 * (scheduleBy emitBy (AstraPivot.plan p (adaptiveLabelRadixExponent p B.m) a b)).length) ≤
      2 * (B.stages * (4 * (15 * hammingReserve p (adaptiveLabelRadixExponent p B.m) + 1) * (1 + AstraPivot.incidence p (adaptiveLabelRadixExponent p B.m)))) * Fintype.card (AstraPivot.Lbl p (adaptiveLabelRadixExponent p B.m)) := by
    have hh := Nat.mul_le_mul_left (2 * B.stages) h
    have e1 : B.stages * (2 * (scheduleBy emitBy (AstraPivot.plan p (adaptiveLabelRadixExponent p B.m) a b)).length) =
        2 * B.stages * (scheduleBy emitBy (AstraPivot.plan p (adaptiveLabelRadixExponent p B.m) a b)).length := by ac_rfl
    rw [e1]
    refine hh.trans_eq (by ac_rfl)
  refine key.trans ?_
  have hz := Nat.mul_le_mul_right (Fintype.card (AstraPivot.Lbl p (adaptiveLabelRadixExponent p B.m)))
    (Nat.mul_le_mul_left 2 z)
  refine hz.trans_eq (by ac_rfl)

#print axioms scheduleBy_eq
#print axioms scheduleBy_le
#print axioms scheduleBy_plan_le_template
#print axioms scheduleBy_plan_le_adaptive
#print axioms twice_scheduleBy
end
end AdaptiveTape.NativeSite.AstraMint.StrokeSchedule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCost
import AdaptiveWalshPhysicalCore
import AdaptiveWalshFreeSourceFactor
import AdaptiveWalshIdealDecomp
import AdaptiveWalshPlanRealizesProd

/-! # Pointwise projected action of a lane-lifted plan at `projectionSlot`

At a general positive level, for the child-lane embedding determined by
(axis, role = `role w b`), the slot singled out by `visitChart_read`
carries the *actual* child output: the rounded child record equals the
fully lifted parent record, and the exact lifted operator reads the
child operator applied to the restricted vector there.  Every other
label/shift is off-lane at the same (g, z, t) and is parked unchanged by
both the rounded records and the exact lane action.  Specialised to
`Site`, the transported child-record array has the same pointwise
description at `projectionSlot`. -/
namespace AdaptiveTape.SharedExecution.VisitProjection
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion KernelPass OAI.LinearAlgebra.FiniteFourier

noncomputable section

variable {k : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)

/-- **On-lane pointwise rounded projection.** The record at
`projectionSlot hl hd g t w b z` after the lifted plan equals the child
record at the corresponding chart address after the child plan. -/
theorem slot_records_on
    (axis : Fin (A k))
    (plan : ℕ → Fin (count (A k) (descend (A k) (W k) axis s)) →
      WalshArrayEntry (Fin (count (A k) (descend (A k) (W k) axis s))))
    (x : Fin (count (A k) s) → Record k) (len : ℕ)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    walshArrayRecords
        (walshLanePlan (childLaneEmb s hl hd axis (role w b)) plan) x len
        (projectionSlot hl hd g t w b z) =
      walshArrayRecords plan (x ∘ childLaneEmb s hl hd axis (role w b)) len
        (visitChart hl axis (g, z, t)) := by
  rw [← visitChart_read hl hd axis g t w b z]
  exact congrFun
    (laneRecords_reproved (childLaneEmb s hl hd axis (role w b)) plan len x).1
    (visitChart hl axis (g, z, t))

/-- **Off-lane pointwise parking for other labels/shifts.** If
`(w', b') ≠ (w, b)` then `role w' b' ≠ role w b` (`role_inj` is private
upstream, so the val formula is used instead: the val determines
`(w', b')` through `finProdFinEquiv`/`label`), hence the slot at
`(w', b')` is disjoint from the `(axis, role w b)` lane (role ranges
partition) and the lifted records leave it unchanged. -/
theorem slot_records_off
    (axis : Fin (A k))
    (plan : ℕ → Fin (count (A k) (descend (A k) (W k) axis s)) →
      WalshArrayEntry (Fin (count (A k) (descend (A k) (W k) axis s))))
    (x : Fin (count (A k) s) → Record k) (len : ℕ)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (w' : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
    (hne : (w', b') ≠ (w, b))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    walshArrayRecords
        (walshLanePlan (childLaneEmb s hl hd axis (role w b)) plan) x len
        (projectionSlot hl hd g t w' b' z) =
      x (projectionSlot hl hd g t w' b' z) := by
  have hrole : role w' b' ≠ role w b := by
    intro hr
    apply hne
    have hv : (label k w').val * walshShiftCount k + b'.val =
        (label k w).val * walshShiftCount k + b.val := by
      rw [← role_val w' b', ← role_val w b, hr]
    have hbpos : 0 < walshShiftCount k := by
      unfold walshShiftCount; positivity
    have hmod : b'.val = b.val := by
      have h := congrArg (· % walshShiftCount k) hv
      rw [show ((label k w').val * walshShiftCount k + b'.val) % walshShiftCount k = b'.val from
        (Nat.mul_add_mod_of_lt b'.isLt),
        show ((label k w).val * walshShiftCount k + b.val) % walshShiftCount k = b.val from
        (Nat.mul_add_mod_of_lt b.isLt)] at h
      exact h
    have hdiv : (label k w').val = (label k w).val := by
      rw [hmod] at hv
      have h2 : (label k w').val * walshShiftCount k = (label k w).val * walshShiftCount k :=
        Nat.add_right_cancel hv
      exact Nat.mul_right_cancel hbpos h2
    exact Prod.ext ((label k).injective (Fin.ext hdiv)) (Fin.ext hmod)
  refine (laneRecords_reproved (childLaneEmb s hl hd axis (role w b)) plan len x).2 _ ?_
  rintro ⟨a, ha⟩
  rw [← visitChart_read hl hd axis g t w' b' z] at ha
  have hpart := (IdealDecomp.lane_ranges_partition hl hd axis).1
    (role w' b') (role w b) (visitChart hl axis (g, z, t)) a ha.symm
  exact hrole hpart

/-- **Exact-operator on-lane projection.** At the slot, the exact lifted
operator (`exactInterval` of `walshArrayOperator` over the lane plan)
evaluates to the child operator applied to the restricted vector at the
chart address. -/
theorem slot_operator_on
    (axis : Fin (A k))
    (plan : ℕ → Fin (count (A k) (descend (A k) (W k) axis s)) → WalshArrayEntry (Fin (count (A k) (descend (A k) (W k) axis s))))
    (v : EuclideanSpace ℂ (Fin (count (A k) s))) (len : ℕ)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    exactInterval
        (fun u => walshArrayOperator (walshLanePlan (childLaneEmb s hl hd axis (role w b)) plan u))
        0 len v (projectionSlot hl hd g t w b z) =
      exactInterval (fun u => walshArrayOperator (plan u)) 0 len
        (WithLp.toLp 2 (fun a => v (childLaneEmb s hl hd axis (role w b) a)))
        (visitChart hl axis (g, z, t)) := by
  rw [← visitChart_read hl hd axis g t w b z]
  exact (PlanRealizesProd.exactInterval_walshLanePlan_apply
    (childLaneEmb s hl hd axis (role w b)) plan len v).1 _

/-- **Exact-operator off-lane parking for other labels/shifts.** -/
theorem slot_operator_off
    (axis : Fin (A k))
    (plan : ℕ → Fin (count (A k) (descend (A k) (W k) axis s)) → WalshArrayEntry (Fin (count (A k) (descend (A k) (W k) axis s))))
    (v : EuclideanSpace ℂ (Fin (count (A k) s))) (len : ℕ)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (w' : WalshFilmLabel k) (b' : Fin (walshShiftCount k))
    (hne : (w', b') ≠ (w, b))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    exactInterval
        (fun u => walshArrayOperator (walshLanePlan (childLaneEmb s hl hd axis (role w b)) plan u))
        0 len v (projectionSlot hl hd g t w' b' z) =
      v (projectionSlot hl hd g t w' b' z) := by
  have hrole : role w' b' ≠ role w b := by
    intro hr
    apply hne
    have hv : (label k w').val * walshShiftCount k + b'.val =
        (label k w).val * walshShiftCount k + b.val := by
      rw [← role_val w' b', ← role_val w b, hr]
    have hbpos : 0 < walshShiftCount k := by
      unfold walshShiftCount; positivity
    have hmod : b'.val = b.val := by
      have h := congrArg (· % walshShiftCount k) hv
      rw [show ((label k w').val * walshShiftCount k + b'.val) % walshShiftCount k = b'.val from
        (Nat.mul_add_mod_of_lt b'.isLt),
        show ((label k w).val * walshShiftCount k + b.val) % walshShiftCount k = b.val from
        (Nat.mul_add_mod_of_lt b.isLt)] at h
      exact h
    have hdiv : (label k w').val = (label k w).val := by
      rw [hmod] at hv
      have h2 : (label k w').val * walshShiftCount k = (label k w).val * walshShiftCount k :=
        Nat.add_right_cancel hv
      exact Nat.mul_right_cancel hbpos h2
    exact Prod.ext ((label k).injective (Fin.ext hdiv)) (Fin.ext hmod)
  refine (PlanRealizesProd.exactInterval_walshLanePlan_apply
    (childLaneEmb s hl hd axis (role w b)) plan len v).2 _ ?_
  rintro ⟨a, ha⟩
  rw [← visitChart_read hl hd axis g t w' b' z] at ha
  have hpart := (IdealDecomp.lane_ranges_partition hl hd axis).1
    (role w' b') (role w b) (visitChart hl axis (g, z, t)) a ha.symm
  exact hrole hpart

/-- **Site form (rounded records).** For a `Site` whose visit is
`(src, axis, ρ)` with `ρ = role w b`, the transported child output read
at the chart address equals the fully lifted parent output at the
`projectionSlot`. -/
theorem site_slot_records {p : VisitSplice.Site} {w : WalshFilmLabel p.k}
    {b : Fin (walshShiftCount p.k)} (hρ : p.visit.2.2 = role w b)
    (plan : ℕ → Fin p.N → WalshArrayEntry (Fin p.N))
    (x : Fin p.M → Record p.k) (len : ℕ)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    walshArrayRecords plan (x ∘ p.emb) len (visitChart p.hl p.visit.2.1 (g, z, t)) =
      walshArrayRecords (walshLanePlan p.emb plan) x len
        (projectionSlot p.hl p.hd g t w b z) := by
  have hemb : p.emb = childLaneEmb p.s p.hl p.hd p.visit.2.1 (role w b) := by
    rw [VisitSplice.Site.emb, hρ]
  rw [hemb]
  exact (slot_records_on p.hl p.hd p.visit.2.1 plan x len w b g t z).symm

/-- **Site form (exact operator).** -/
theorem site_slot_operator {p : VisitSplice.Site} {w : WalshFilmLabel p.k}
    {b : Fin (walshShiftCount p.k)} (hρ : p.visit.2.2 = role w b)
    (plan : ℕ → Fin p.N → WalshArrayEntry (Fin p.N))
    (v : EuclideanSpace ℂ (Fin p.M)) (len : ℕ)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    exactInterval (fun u => walshArrayOperator (plan u)) 0 len
        (WithLp.toLp 2 (fun a => v (p.emb a))) (visitChart p.hl p.visit.2.1 (g, z, t)) =
      exactInterval (fun u => walshArrayOperator (walshLanePlan p.emb plan u)) 0 len v
        (projectionSlot p.hl p.hd g t w b z) := by
  have hemb : p.emb = childLaneEmb p.s p.hl p.hd p.visit.2.1 (role w b) := by
    rw [VisitSplice.Site.emb, hρ]
  rw [hemb]
  exact (slot_operator_on p.hl p.hd p.visit.2.1 plan v len w b g t z).symm

/-- **Site form (other roles parked, rounded).** At the slot of any
other label/shift, the lifted Site plan leaves the record unchanged. -/
theorem site_slot_records_off {p : VisitSplice.Site} {w : WalshFilmLabel p.k}
    {b : Fin (walshShiftCount p.k)} (hρ : p.visit.2.2 = role w b)
    (plan : ℕ → Fin p.N → WalshArrayEntry (Fin p.N))
    (x : Fin p.M → Record p.k) (len : ℕ)
    (w' : WalshFilmLabel p.k) (b' : Fin (walshShiftCount p.k))
    (hne : (w', b') ≠ (w, b))
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    walshArrayRecords (walshLanePlan p.emb plan) x len
        (projectionSlot p.hl p.hd g t w' b' z) =
      x (projectionSlot p.hl p.hd g t w' b' z) := by
  have hemb : p.emb = childLaneEmb p.s p.hl p.hd p.visit.2.1 (role w b) := by
    rw [VisitSplice.Site.emb, hρ]
  rw [hemb]
  exact slot_records_off p.hl p.hd p.visit.2.1 plan x len w b w' b' hne g t z

end
#print axioms slot_records_on
#print axioms slot_records_off
#print axioms slot_operator_on
#print axioms slot_operator_off
#print axioms site_slot_records
#print axioms site_slot_operator
#print axioms site_slot_records_off
end AdaptiveTape.SharedExecution.VisitProjection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun
import AdaptiveWalshVisitWeightedTime
import AdaptiveWalshVisitDescent

/-! Charge a mixed trace. The actual local transformations between calls
may change the bank, so a single fold of `advance` is not assumed here. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open WalshGeneratedPhysical AdaptiveWalshPhysicalRate
open private degree from AdaptiveWalshScheduledChecks
noncomputable section
variable (p : Parent)

def predictorVisits (src : CoreSource) : List (CoreVisit p.k) :=
  (scheduledOrderedRectangleRequests p.k).map (fun q => (src,q))

def trace := p.predictorVisits .input ++
  (p.serialChecks .checkPX ++ p.serialChecks .checkX ++ p.serialChecks .inverseZ ++
    p.serialChecks .inverseFZ) ++ p.predictorVisits .px ++ p.predictorVisits .ppx ++ p.predictorVisits .z

theorem trace_perm : p.trace.Perm (physicalCore p.k) := by
  have h (src : CoreSource) : (p.serialChecks src).Perm (checkBlock src p.k) := by
    rw [checkBlock_flatMap]
    unfold serialChecks axes
    apply List.Perm.flatMap_right
    exact serial_perm p.k
  have c := (((h .checkPX).append (h .checkX)).append (h .inverseZ)).append (h .inverseFZ)
  exact ((((c.append_left (p.predictorVisits .input)).append_right (p.predictorVisits .px)).append_right
    (p.predictorVisits .ppx)).append_right (p.predictorVisits .z))

/-- The equality is ordered, and includes source, axis, role and all repeats. -/
def Ordered (qs : List Job) := qs.map Job.p = p.trace.map p.site

theorem Ordered.child {p : Parent} {qs : List Job} (h : p.Ordered qs)
    {j : Job} (hj : j ∈ qs) : ∃ v ∈ physicalCore p.k, p.site v = j.p := by
  have a := List.mem_map_of_mem (f := Job.p) hj
  rw [show qs.map Job.p = _ from h] at a
  obtain ⟨v,hv,e⟩ := List.mem_map.mp a
  exact ⟨v,p.trace_perm.mem_iff.mp hv,e⟩

theorem Ordered.descends {p : Parent} {qs : List Job} (h : p.Ordered qs)
    {j : Job} (hj : j ∈ qs) {root : Shape} {n : ℕ}
    (path : VisitDescent.Descends p.k root n p.s) :
    VisitDescent.Descends p.k root (n+1) j.shape ∧ j.shape.level < p.s.level := by
  obtain ⟨v,hv,e⟩ := h.child hj
  unfold Job.shape; rw [← e]
  exact ⟨.step path p.hl v hv,visitShape_smaller p.hl v⟩

def rate (k : ℕ) := Real.exp (200 * Real.sqrt (tval k * Real.log (2 + tval k)))

def weight (k : ℕ) (s : Shape) : ℝ := count (A k) s * Real.sqrt (grow (A k) s.level)

def credit (k : ℕ) (M : ℝ) (s : Shape) : ℝ :=
  M * (s.level + 1 : ℝ) * rate k ^ s.level * weight k s

private def atSite (k : ℕ) (s : Site) := weight k (visitShape s.s s.visit)

theorem Ordered.sum_weight {p : Parent} {qs : List Job} (h : p.Ordered qs) :
    (qs.map (fun j => weight p.k j.shape)).sum ≤ rate p.k * weight p.k p.s := by
  have a : (qs.map (fun j => weight p.k j.shape)).Perm
      ((physicalCore p.k).map (fun v => weight p.k (visitShape p.s v))) := by
    have b := (List.Perm.of_eq (show qs.map Job.p = p.trace.map p.site from h)).trans
      (p.trace_perm.map p.site)
    have c := b.map (atSite p.k)
    rw [List.map_map,List.map_map] at c
    exact c
  rw [a.sum_eq,← List.ofFn_getElem_eq_map,List.sum_ofFn]
  exact (physicalCore_childWeight (k := p.k) p.hl p.hd).trans
    (mul_le_mul_of_nonneg_right (physicalCharge_div_sqrt_le_exp p.k) (WeightedTime.parentWeight_nonneg p))

theorem Ordered.charge {p : Parent} {qs : List Job} (h : p.Ordered qs)
    (time : Job → ℕ) (ordinary : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (ho : (ordinary : ℝ) ≤ M * weight p.k p.s)
    (ih : ∀ j ∈ qs, (time j : ℝ) ≤ credit p.k M j.shape) :
    ((ordinary + (qs.map time).sum : ℕ) : ℝ) ≤ credit p.k M p.s := by
  have br : 1 ≤ rate p.k := Real.one_le_exp (by positivity)
  let n := p.s.level - 1
  have en : p.s.level = n + 1 := by have := p.hl; unfold n; omega
  let c := M * ((n : ℝ)+1) * rate p.k ^ n
  have hc : 0 ≤ c := by
    unfold c
    have hr : 0 ≤ rate p.k := zero_le_one.trans br
    positivity
  have hb : (((qs.map time).sum : ℕ) : ℝ) ≤ c * (qs.map (fun j => weight p.k j.shape)).sum := by
    rw [Nat.cast_list_sum,List.map_map,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro j hj
    obtain ⟨v,_,e⟩ := h.child hj
    have el : j.shape.level = n := by unfold Job.shape; rw [← e]; rfl
    refine (ih j hj).trans_eq ?_
    unfold credit; rw [el]
  have hw : 0 ≤ weight p.k p.s := WeightedTime.parentWeight_nonneg p
  have ho' : (ordinary : ℝ) ≤ M * rate p.k ^ p.s.level * weight p.k p.s :=
    ho.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm (one_le_pow₀ br)) hw)
  rw [Nat.cast_add]
  refine (add_le_add ho' (hb.trans (mul_le_mul_of_nonneg_left h.sum_weight hc))).trans_eq ?_
  unfold c credit
  rw [en,pow_succ,Nat.cast_add,Nat.cast_one]; ring

#print axioms Ordered.descends
#print axioms Ordered.charge
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

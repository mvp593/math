/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedRectangles
import AdaptiveWalshRectangleIncidence

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

/-- The charged endpoints use the same restriction on their support. -/
def walshChargedEndpointTest {L b t : ℕ} (R : ChargedRectangle L b t)
    (v : BitLabel L b) : Bool :=
  let S := R.2.1.val
  (List.finRange S.card).all fun i =>
    let j := S.orderIsoOfFin rfl i
    decide (R.2.2 j = v j.val)

theorem walshChargedEndpointTest_correct {L b t : ℕ} (R : ChargedRectangle L b t)
    (v : BitLabel L b) : walshChargedEndpointTest R v = true ↔ v ∈ chargedEndpoint R := by
  change (List.finRange R.2.1.val.card).all _ = true ↔ ∀ i, R.2.2 i = v i.val
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  let e := (R.2.1.val.orderIsoOfFin rfl).toEquiv
  change (∀ i, R.2.2 (e i) = v (e i).val) ↔ ∀ i, R.2.2 i = v i.val
  exact ⟨fun h i => by simpa only [e.apply_symm_apply] using h (e.symm i), fun h i => h (e i)⟩

/-- Each free endpoint matches the stored letter or cut prefix. The target
uses the opposite bit at each cut, as specified by `rightBitRecord`. -/
def walshFreeEndpointTest {L b : ℕ} (target : Bool) (R : FreeBitRectangle 2 L b)
    (v : BitLabel L b) : Bool :=
  (List.finRange L).all fun i =>
    decide (R.val.2 i =
      if target then rightBitRecord (R.val.1 i) (v i) else leftBitRecord (R.val.1 i) (v i))

theorem walshFreeEndpointTest_correct {L b : ℕ} (target : Bool) (R : FreeBitRectangle 2 L b)
    (v : BitLabel L b) : walshFreeEndpointTest target R v = true ↔
      if target then v ∈ bitTargets R.val else v ∈ bitSources R.val := by
  cases target <;> simp only [walshFreeEndpointTest, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true] <;> rfl

private theorem walsh_listSum_eq_filter {α A : Type*} [Fintype α] [AddCommMonoid A]
    (l : List α) (hn : l.Nodup) (p : α → Prop) [DecidablePred p]
    (hm : ∀ i, i ∈ l ↔ p i) (f : α → A) :
    (l.map f).sum = ∑ i, if p i then f i else 0 := by
  let s : Finset α := ⟨l, Multiset.coe_nodup.mpr hn⟩
  have hs : s = Finset.univ.filter p := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm i
  calc
    _ = ∑ i ∈ s, f i := by
      dsimp only [s]
      rw [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]
    _ = _ := by rw [hs, Finset.sum_filter]

/-- Select the generated charged rectangles simultaneously incident to a
source and a target. -/
def walshChargedRoutes {m b : ℕ} (v w : BitLabel (2 * m) b) :
    List (ChargedRectangle (2 * m) b m) :=
  (walshChargedRectangles (2 * m) b m).filter
    fun R => walshChargedEndpointTest R v && walshChargedEndpointTest R w

/-- Only the source incidence list is visited when selecting a free route
for a particular pair of endpoints. -/
def walshFreeRoutes {L b : ℕ} (v w : BitLabel L b) : List (FreeBitRectangle 2 L b) :=
  (walshFreeRectangleIncidence false v).filter fun R => walshFreeEndpointTest true R w

theorem walshChargedRoutes_mem {m b : ℕ} (v w : BitLabel (2 * m) b)
    (R : ChargedRectangle (2 * m) b m) :
    R ∈ walshChargedRoutes v w ↔ v ∈ chargedEndpoint R ∧ w ∈ chargedEndpoint R := by
  simp [walshChargedRoutes, walshChargedRectangles_mem, walshChargedEndpointTest_correct]

theorem walshFreeRoutes_mem {L b : ℕ} (v w : BitLabel L b) (R : FreeBitRectangle 2 L b) :
    R ∈ walshFreeRoutes v w ↔ v ∈ bitSources R.val ∧ w ∈ bitTargets R.val := by
  simp [walshFreeRoutes, walshFreeRectangleIncidence_mem, walshFreeEndpointTest_correct]

/-- Entry of the routing operator obtained by summing weights over the
generated routes. -/
def walshGeneratedRoutingEntry {m b : ℕ} (v w : BitLabel (2 * m) b) : ℚ :=
  ((walshChargedRoutes v w).map fun R => walshRectangleWeight m R.1).sum +
    ((walshFreeRoutes v w).map fun R => walshFreeRectangleWeight m (bitCutDistance R.val.1)).sum

open scoped Classical in
theorem walshGeneratedRoutingEntry_eq {m b : ℕ} (v w : BitLabel (2 * m) b) :
    walshGeneratedRoutingEntry v w = if v = w then 1 else 0 := by
  have hc : (walshChargedRoutes v w).Nodup :=
    (walshChargedRectangles_nodup (2 * m) b m).filter _
  have hf : (walshFreeRoutes v w).Nodup := (walshFreeRectangleIncidence_nodup false v).filter _
  rw [walshGeneratedRoutingEntry,
    walsh_listSum_eq_filter _ hc _ (walshChargedRoutes_mem v w),
    walsh_listSum_eq_filter _ hf _ (walshFreeRoutes_mem v w)]
  exact walshRectangleWeight_identity v w

private theorem walsh_route_smul_sum {R V : Type*} [AddCommMonoid V] [Module ℚ V]
    (l : List R) (weight : R → ℚ) (out : R → V) (h : V) (agree : ∀ r ∈ l, out r = h) :
    (l.map fun r => weight r • out r).sum = (l.map weight).sum • h := by
  rw [List.map_congr_left (g := fun r => weight r • h) (fun r hr => congrArg _ (agree r hr))]
  induction l with
  | nil => simp
  | cons r l ih => simp [List.sum_cons, add_smul, ih (fun r hr => agree r (List.mem_cons_of_mem _ hr))]

open scoped Classical in
/-- The factors in each incident route implement the same cross-label
kernel. Summing the generated rationally weighted deliveries therefore
keeps exactly its diagonal blocks. -/
theorem walshGeneratedRoutedKernel_eq {m b : ℕ} {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (v w : BitLabel (2 * m) b) (kernel : V)
    (charged : ChargedRectangle (2 * m) b m → V) (free : FreeBitRectangle 2 (2 * m) b → V)
    (chargedFactor : ∀ r, v ∈ chargedEndpoint r → w ∈ chargedEndpoint r → charged r = kernel)
    (freeFactor : ∀ r, v ∈ bitSources r.val → w ∈ bitTargets r.val → free r = kernel) :
    ((walshChargedRoutes v w).map fun r => walshRectangleWeight m r.1 • charged r).sum +
      ((walshFreeRoutes v w).map fun r =>
        walshFreeRectangleWeight m (bitCutDistance r.val.1) • free r).sum =
      if v = w then kernel else 0 := by
  have hc (r : ChargedRectangle (2 * m) b m) (hr : r ∈ walshChargedRoutes v w) :
      charged r = kernel := by
    exact chargedFactor r ((walshChargedRoutes_mem v w r).mp hr).1
      ((walshChargedRoutes_mem v w r).mp hr).2
  have hf (r : FreeBitRectangle 2 (2 * m) b) (hr : r ∈ walshFreeRoutes v w) : free r = kernel := by
    exact freeFactor r ((walshFreeRoutes_mem v w r).mp hr).1 ((walshFreeRoutes_mem v w r).mp hr).2
  rw [walsh_route_smul_sum _ _ _ _ hc, walsh_route_smul_sum _ _ _ _ hf, ← add_smul]
  change walshGeneratedRoutingEntry v w • kernel = _
  rw [walshGeneratedRoutingEntry_eq]
  by_cases e : v = w <;> simp [e]

#print axioms walshGeneratedRoutingEntry_eq
#print axioms walshGeneratedRoutedKernel_eq

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRoles

/-! A change of order is allowed between disjoint roles, never between
successive axes of one role. The result concerns rounded records. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion
open private role_inj from AdaptiveWalshGeneratedPhysicalProjection
open private lanes degree from AdaptiveWalshScheduledChecks
noncomputable section
variable (p : Parent) (prog : p.Programs)

private def region (r : Fin (W p.k)) (i : Fin (count (A p.k) p.s)) : Prop :=
  ∃ a : Fin (A p.k), ∃ j, childLaneEmb p.s p.hl p.hd a r j = i

private theorem unique {r t : Fin (W p.k)} {i} (h : p.region r i) (g : p.region t i) : r = t := by
  obtain ⟨a,j,rfl⟩ := h
  obtain ⟨b,u,e⟩ := g
  have he : count (A p.k) (descend (A p.k) (W p.k) b p.s) =
      count (A p.k) (descend (A p.k) (W p.k) a p.s) :=
    (child_count p.s b p.hl).trans (child_count p.s a p.hl).symm
  apply (IdealDecomp.lane_ranges_partition p.hl p.hd a).1 r t j (u.cast he)
  apply Fin.ext
  rw [← e,IdealDecomp.childLaneEmb_val,IdealDecomp.childLaneEmb_val]; rfl

private def localTo (r : Fin (W p.k)) (f : p.Bank → p.Bank) : Prop :=
  (∀ x i, ¬ p.region r i → f x i = x i) ∧
  (∀ x y, (∀ i, p.region r i → x i = y i) → ∀ i, p.region r i → f x i = f y i)

private theorem visit_local (v : CoreVisit p.k) :
    p.localTo v.2.2 (fun x => p.advance prog x v) := by
  let e := (p.site v).emb
  have h (x : p.Bank) := (prog v).lanes e x
  constructor
  · intro x i hi
    exact (h x).2 i (fun ⟨j,hj⟩ => hi ⟨v.2.1,j,hj⟩)
  · intro x y eq i hi
    by_cases he : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := he
      have xy : x ∘ e = y ∘ e := funext (fun u => eq _ ⟨v.2.1,u,rfl⟩)
      have same := congrArg (prog v).run xy
      exact congrFun ((h x).1.trans (same.trans (h y).1.symm)) j
    · exact ((h x).2 i he).trans ((eq i hi).trans ((h y).2 i he).symm)

private theorem block_local (r : Fin (W p.k)) (vs : List (CoreVisit p.k))
    (h : ∀ v ∈ vs, v.2.2 = r) : p.localTo r (fun x => vs.foldl (p.advance prog) x) := by
  induction vs with
  | nil => exact ⟨fun _ _ _ => rfl,fun _ _ e => e⟩
  | cons v vs ih =>
    have hv := p.visit_local prog v
    rw [h v (by simp)] at hv
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨fun x i hi => (ht.1 _ i hi).trans (hv.1 x i hi),
      fun x y e => ht.2 _ _ (hv.2 x y e)⟩

private theorem commute {r t : Fin (W p.k)} {f g : p.Bank → p.Bank}
    (hf : p.localTo r f) (hg : p.localTo t g) (ne : r ≠ t) (x : p.Bank) : g (f x) = f (g x) := by
  funext i
  by_cases h : p.region r i
  · rw [hg.1 _ i (fun ht => ne (p.unique h ht))]
    exact hf.2 _ _ (fun j hj => (hg.1 _ j (fun ht => ne (p.unique hj ht))).symm) _ h
  rw [hf.1 _ i h]
  by_cases u : p.region t i
  · exact hg.2 _ _ (fun j hj => hf.1 _ j (fun hr => ne (p.unique hr hj))) _ u
  rw [hg.1 _ i u,hg.1 x i u,hf.1 _ i h]

def serialChecks (src : CoreSource) :=
  (serial p.k).flatMap (fun a => p.axes src (role a.1 (degree a.2)))

theorem serialChecks_rounded (src : CoreSource) (x : p.Bank) :
    (p.serialChecks src).foldl (p.advance prog) x =
      (checkBlock src p.k).foldl (p.advance prog) x := by
  let f (a : CheckLane p.k) := p.axes src (role a.1 (degree a.2))
  have loc (a : CheckLane p.k) := p.block_local prog (role a.1 (degree a.2)) (f a)
    (by simp [f,axes])
  rw [checkBlock_flatMap,serialChecks,List.foldl_flatMap,List.foldl_flatMap]
  apply (serial_perm p.k).foldl_eq'
  intro a _ b _ y
  by_cases h : role a.1 (degree a.2) = role b.1 (degree b.2)
  · have ab : a = b := Prod.ext (role_inj h).1 (Fin.ext (congrArg (@Fin.val (walshShiftCount p.k)) (role_inj h).2))
    subst b; rfl
  exact p.commute (loc a) (loc b) h y

#print axioms serialChecks_rounded
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

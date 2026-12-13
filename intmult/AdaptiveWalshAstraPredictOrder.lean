/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictFilm
import AdaptiveWalshVisitSerial

/-! Switching from `Finset.univ.toList` to a tape-realizable label order
only within a source or target factor. The commutation is on the *rounded
bank*, and preserves not just ranks but the actual reached `(site,node)`
pairs, including each child's input records and returned records. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice LevelRecursion Filter
open private region unique localTo visit_local block_local commute from AdaptiveWalshVisitSerial
open private copies_const from AdaptiveWalshAstraPredictFilm
open private role_inj from AdaptiveWalshGeneratedPhysicalProjection
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 1200000

def canonical (k : ℕ) : List (Lane k) :=
  ((List.finRange (labelWidth k)).map (label k).symm).product (List.finRange (walshShiftCount k))

theorem canonical_perm (k : ℕ) : (canonical k).Perm (scheduledFreeRoles k) := by
  refine List.perm_ext_iff_of_nodup
    (((List.nodup_finRange _).map (label k).symm.injective).product (List.nodup_finRange _))
    (Finset.nodup_toList _) |>.mpr ?_
  rintro ⟨w,b⟩
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_product,List.mem_map]
  exact ⟨⟨label k w,List.mem_finRange _,(label k).symm_apply_apply _⟩,List.mem_finRange _⟩

abbrev Projected := (s : Site) × (Fin s.N → Record s.k) × (Fin s.N → Record s.k)

def reached (j : Job) : Projected :=
  ⟨j.p,j.x ∘ j.p.emb,j.action.run (j.x ∘ j.p.emb)⟩

variable {p : Parent} {prog : p.Programs}

def Same (p : Parent) (prog : p.Programs) (vs ws : List (CoreVisit p.k)) : Prop :=
  ∀ x : p.Bank, vs.foldl (p.advance prog) x = ws.foldl (p.advance prog) x ∧
    ((p.jobs prog vs x).map reached).Perm ((p.jobs prog ws x).map reached)

private theorem jobs_append (p : Parent) (prog : p.Programs) (vs ws : List (CoreVisit p.k)) (x : p.Bank) :
    p.jobs prog (vs ++ ws) x = p.jobs prog vs x ++ p.jobs prog ws (vs.foldl (p.advance prog) x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Parent.jobs,List.foldl_cons,ih]

theorem Same.refl (vs : List (CoreVisit p.k)) : Same p prog vs vs := fun _ => ⟨rfl,.refl _⟩

theorem Same.trans {vs ws zs : List (CoreVisit p.k)} (a : Same p prog vs ws) (b : Same p prog ws zs) :
    Same p prog vs zs := fun x => ⟨(a x).1.trans (b x).1,(a x).2.trans (b x).2⟩

theorem Same.append {vs vs' ws ws' : List (CoreVisit p.k)} (a : Same p prog vs vs')
    (b : Same p prog ws ws') : Same p prog (vs ++ ws) (vs' ++ ws') := by
  intro x
  simp only [jobs_append,List.foldl_append,List.map_append,(a x).1]
  exact ⟨(b _).1,(a x).2.append (b _).2⟩

theorem Same.flatMap {X : Type} (xs : List X) {f g : X → List (CoreVisit p.k)}
    (h : ∀ x, Same p prog (f x) (g x)) : Same p prog (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact Same.refl _
  | cons x xs ih => exact (h x).append ih

private theorem reached_congr (p : Parent) (prog : p.Programs) (r : Fin (W p.k))
    (vs : List (CoreVisit p.k)) (h : ∀ v ∈ vs, v.2.2 = r)
    (x y : p.Bank) (he : ∀ i, region p r i → x i = y i) :
    (p.jobs prog vs x).map reached = (p.jobs prog vs y).map reached := by
  induction vs generalizing x y with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (List.mem_cons_self ..)
    have live : x ∘ (p.site v).emb = y ∘ (p.site v).emb := by
      funext i
      apply he
      rw [← hv]
      exact ⟨v.2.1,i,rfl⟩
    have eq : reached (p.job prog v x) = reached (p.job prog v y) := by
      exact congrArg (fun z => (⟨p.site v,z,(prog v).run z⟩ : Projected)) live
    have hn := visit_local p prog v
    rw [hv] at hn
    simp only [Parent.jobs,List.map_cons,eq]
    exact congrArg _ (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ _ (hn.2 x y he))

private theorem disjoint_swap (p : Parent) (prog : p.Programs) {a b : Fin (W p.k)}
    (ne : a ≠ b) {vs ws : List (CoreVisit p.k)}
    (ha : ∀ v ∈ vs, v.2.2 = a) (hb : ∀ v ∈ ws, v.2.2 = b) :
    Same p prog (vs ++ ws) (ws ++ vs) := by
  intro x
  have l := block_local p prog a vs ha
  have r := block_local p prog b ws hb
  have ev := reached_congr p prog a vs ha (ws.foldl (p.advance prog) x) x
    (fun i hi => r.1 x i (fun hj => ne (unique p hi hj)))
  have ew := reached_congr p prog b ws hb (vs.foldl (p.advance prog) x) x
    (fun i hi => l.1 x i (fun hj => ne (unique p hj hi)))
  simp only [jobs_append,List.map_append,List.foldl_append,ev,ew]
  exact ⟨commute p l r ne x,List.perm_append_comm⟩

private theorem factor (p : Parent) (prog : p.Programs) (f : Lane p.k → List (CoreVisit p.k))
    (hf : ∀ a v, v ∈ f a → v.2.2 = role a.1 a.2) {xs ys : List (Lane p.k)} (h : xs.Perm ys) :
    Same p prog (xs.flatMap f) (ys.flatMap f) := by
  induction h with
  | nil => exact Same.refl _
  | cons a _ ih => exact (Same.refl (f a)).append ih
  | swap a b xs =>
    by_cases ne : role b.1 b.2 = role a.1 a.2
    · have eq : b = a := Prod.ext (role_inj ne).1 (role_inj ne).2
      subst b; exact Same.refl _
    simp only [List.flatMap_cons,← List.append_assoc]
    exact (disjoint_swap p prog ne (hf b) (hf a)).append (Same.refl _)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def tag {k : ℕ} (src : CoreSource) (q : Fin (A k) × Fin (W k)) : CoreVisit k := (src,q)

theorem free_same (p : Parent) (prog : p.Programs) (src : CoreSource) (f : Rect p.k) :
    Same p prog ((freeRequests (canonical p.k) f).map (tag src))
      ((scheduledFreeRequests f).map (tag src)) := by
  simp only [freeRequests,scheduledFreeRequests,List.map_append,List.map_flatMap]
  apply Same.append
  · exact factor p prog _ (by simp [generatedSourceRequests,tag]) (canonical_perm p.k)
  · exact factor p prog _ (by simp [tag]) (canonical_perm p.k)

def orderedWith {k : ℕ} (rs : List (Lane k)) :=
  (scheduledDescending (walshWindowDegree k)).flatMap fun _ =>
    (chargedList k).flatMap (fun _ => scheduledChargedRequests (scratchLabel k)) ++
      (freeList k).flatMap (freeRequests rs)

theorem orderedWith_eq (k : ℕ) : orderedWith (scheduledFreeRoles k) = scheduledOrderedRectangleRequests k := by
  rw [scheduledOrderedRectangleRequests_eq]
  simp only [orderedWith,scheduledFilmRequests,walshRectangleDescriptorFilm,walshRectangleSchedule,
    List.map_append,List.flatMap_append,List.flatMap_map,scheduledDescriptorRequests,chargedList,freeList]
  rfl

theorem generatedWith_eq {k : ℕ} (rs : List (Lane k)) :
    generate (filmSeed rs) = (orderedWith rs).map key := by
  let ds := scheduledDescending (walshWindowDegree k)
  have hd := scheduledDescending_length (walshWindowDegree k)
  simp only [generate,filmSeed,orderedWith,List.map_flatMap,List.map_append,emitCharged_eq,
    ← List.flatMap_def,List.flatMap_map,emitFree_eq]
  conv_lhs => rw [← hd,copies_const]

def canonicalVisits (p : Parent) (src : CoreSource) :=
  (orderedWith (canonical p.k)).map (tag src)

theorem canonical_same (p : Parent) (prog : p.Programs) (src : CoreSource) :
    Same p prog (canonicalVisits p src) ((scheduledOrderedRectangleRequests p.k).map (tag src)) := by
  rw [← orderedWith_eq]
  simp only [canonicalVisits,orderedWith,List.map_flatMap,List.map_append]
  exact Same.flatMap _ fun _ => (Same.refl _).append (Same.flatMap _ (free_same p prog src))

theorem canonical_length (p : Parent) (src : CoreSource) :
    (canonicalVisits p src).length = ((scheduledOrderedRectangleRequests p.k).map (tag src)).length := by
  have a : (orderedWith (canonical p.k)).Perm (orderedWith (scheduledFreeRoles p.k)) := by
    apply List.Perm.flatMap_left
    intro i hi
    apply List.Perm.append_left
    apply List.Perm.flatMap_left
    intro f hf
    exact ((canonical_perm p.k).flatMap_right _).append ((canonical_perm p.k).flatMap_right _)
  rw [orderedWith_eq] at a
  exact (a.map (tag src)).length_eq

#print axioms canonical_same
#print axioms canonical_length
#print axioms generatedWith_eq
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

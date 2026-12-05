import Submission.OAI.Geometry.UnitDistances.Blocks

/-! Adapted from `OAI.PlanarUnitDistances.GenericGrid.exists_real_grid`,
retaining the joint independence of `exists_independent_grid`. -/

namespace OAI.PlanarUnitDistances.GenericGrid
open Filter PowerGrowth UnitDistanceBlockAvoidance UnitDistances.UltraField
variable {σ τ : Type*} [Countable σ] [Countable τ]

theorem exists_joint_real_grid (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (x : ℂ → σ → ℂ) (y : ℂ → τ → ℂ)
    (hx0 : ∀ s, x 0 s=0) (hy0 : ∀ s, y 0 s=0)
    (hx : UniformBlocks (U : Filter ℕ) t (fun n (a : A n) => x a))
    (hy : UniformBlocks (U : Filter ℕ) t (fun n (b : B n) => y b))
    (N j : ℕ) (L : Type*) [Field L] [Countable L]
    [Algebra L (FieldProduct U (fun _ => ℂ))] :
    ∃ p : Fin (N+1) → ℕ → ℂ, ∃ r : Fin (j+1) → ℕ → ℂ,
      (∀ᶠ n in U, ∀ i j, p i n ∈ A n ∧ r j n ∈ B n ∧ E n (p i n) (r j n)) ∧
      AlgebraicIndependent L (Sum.elim
        (fun iq : Fin (N+1) × σ => mk U (fun _ => ℂ) (fun n => x (p iq.1 n) iq.2))
        (fun iq : Fin (j+1) × τ => mk U (fun _ => ℂ) (fun n => y (r iq.1 n) iq.2))) := by
  classical
  obtain ⟨u,hu,hai⟩ := exists_independent_grid U hU t ht
    (fun n (a : A n) (b : B n) => E n a b)
    (by simpa only [Fintype.card_coe] using hA)
    (by simpa only [Fintype.card_coe] using hB) he
    (fun n (a : A n) => x a) (fun n (b : B n) => y b) hx hy N j L
  let p : Fin (N+1) → ℕ → ℂ := fun i n => match u n with
    | none => 0
    | some v => (tupleEquiv (A n) (N+1) v.1 i).val
  let r : Fin (j+1) → ℕ → ℂ := fun i n => match u n with
    | none => 0
    | some v => (tupleEquiv (B n) (j+1) v.2 i).val
  refine ⟨p,r,?_,?_⟩
  · filter_upwards [hu] with n hn
    obtain ⟨v,hv,he⟩ := hn
    intro i q
    refine ⟨?_,?_,?_⟩
    · simpa only [p,hv] using (tupleEquiv (A n) (N+1) v.1 i).property
    · simpa only [r,hv] using (tupleEquiv (B n) (j+1) v.2 q).property
    · simpa only [p,r,hv] using (mem_blockGrids _ _ _ v).mp he i q
  · let idx : (Fin (N+1) × σ) ⊕ (Fin (j+1) × τ) → _ :=
      Sum.map (varIndex σ (N+1)) (varIndex τ (j+1))
    have hi : Function.Injective idx :=
      (varIndex_injective σ (N+1)).sumMap (varIndex_injective τ (j+1))
    convert hai.comp idx hi using 1
    funext iq
    rcases iq with iq | iq
    · change mk U (fun _ => ℂ) (fun n => x (p iq.1 n) iq.2) = _
      congr 1
      funext n
      cases hv : u n with
      | none => simpa [p, hv, idx, optionalCoordinates] using hx0 iq.2
      | some v => simp [p, hv, idx, optionalCoordinates, blockEval_varIndex]
    · change mk U (fun _ => ℂ) (fun n => y (r iq.1 n) iq.2) = _
      congr 1
      funext n
      cases hv : u n with
      | none => simpa [r, hv, idx, optionalCoordinates] using hy0 iq.2
      | some v => simp [r, hv, idx, optionalCoordinates, blockEval_varIndex]

end OAI.PlanarUnitDistances.GenericGrid

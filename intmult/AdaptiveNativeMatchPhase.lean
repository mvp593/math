/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal

noncomputable section

variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Equality of cast flat ordinals is componentwise equality, via
`idx_injective` on the ordinal equivalences. -/
private theorem cast_idx_eq {P b S n : ℕ} (hn : P * b * S = n)
    {u₁ u₂ : Fin P} {m₁ m₂ : Fin b} {v₁ v₂ : Fin S} :
    Fin.cast hn (idx u₁ m₁ v₁) = Fin.cast hn (idx u₂ m₂ v₂) ↔
      u₁ = u₂ ∧ m₁ = m₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have heq' : idx u₁ m₁ v₁ = idx u₂ m₂ v₂ := by
      have h2 := congrArg (Fin.cast hn.symm) h
      simpa using h2
    have h3 : ((u₁, m₁), v₁) = ((u₂, m₂), v₂) := idx_injective heq'
    simp only [Prod.mk.injEq] at h3
    exact ⟨h3.1.1, h3.1.2, h3.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The `phase` token of `a : Compiler l` sends the column at
`(u, jointIdx i k, v)` to the sum over output basis coordinates `j` of the
column at `(u, jointIdx i j, v)` scaled by `wordValZ p (aw i j k) * z`.
This is `tokAct_phase_idx` evaluated on the single-supported column, with
the output index decomposed through the ordinal equivalences `idxEquiv`
and `finProdFinEquiv`. -/
theorem tokAct_phase_column (a : Compiler l) (id t : ℕ)
    (u : Fin (a.block id).P) (i : Fin (a.block id).c) (k : Fin (a.block id).d)
    (v : Fin (a.block id).S) (z : ZMod p) :
    tokAct (M := p) a.emit t (.phase id)
        (column (a.block id).count u (AdaptiveNativeTilePhase.jointIdx i k) v z)
      = ∑ j : Fin (a.block id).d,
          column (a.block id).count u (AdaptiveNativeTilePhase.jointIdx i j) v
            (NativeFieldZmod.wordValZ p ((a.block id).aw i j k) * z) := by
  haveI : NeZero (a.block id).c := ⟨(a.block id).hc.ne'⟩
  funext q
  obtain ⟨⟨⟨u', m⟩, v'⟩, hq⟩ := idx_surjective (Fin.cast (a.block id).count.symm q)
  have hq2 : q = Fin.cast (a.block id).count (idx u' m v') := by
    have h2 := congrArg (Fin.cast (a.block id).count) hq
    have h3 : Fin.cast (a.block id).count (idx u' m v') = q := by
      simpa using h2
    exact h3.symm
  obtain ⟨i', j', hm⟩ : ∃ i' j', m = AdaptiveNativeTilePhase.jointIdx i' j' :=
    ⟨(finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2,
      (finProdFinEquiv.apply_symm_apply m).symm⟩
  rw [hq2, hm, tokAct_phase_idx a id t _ u' i' j' v', Finset.sum_apply]
  simp only [column, Pi.single_apply]
  by_cases hsrc : u' = u ∧ i' = i ∧ v' = v
  · obtain ⟨rfl, rfl, rfl⟩ := hsrc
    have hne : ∀ {x y : Fin (a.block id).d}, x ≠ y →
        Fin.cast (a.block id).count (idx u' (AdaptiveNativeTilePhase.jointIdx i' x) v')
          ≠ Fin.cast (a.block id).count (idx u' (AdaptiveNativeTilePhase.jointIdx i' y) v') := by
      intro x y hxy hEq
      obtain ⟨-, h2, -⟩ := (cast_idx_eq (a.block id).count).mp hEq
      exact hxy (AdaptiveNativeTilePhase.jointIdx_eq_jointIdx.mp h2).2
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (by intro x _ hx; rw [if_neg (hne hx), mul_zero])]
    rw [Finset.sum_eq_single_of_mem j' (Finset.mem_univ j') (by intro x _ hx; rw [if_neg (Ne.symm (hne hx))])]
    simp
  · have hzL : ∀ j0 : Fin (a.block id).d,
        Fin.cast (a.block id).count (idx u' (AdaptiveNativeTilePhase.jointIdx i' j0) v')
          ≠ Fin.cast (a.block id).count
              (idx u (AdaptiveNativeTilePhase.jointIdx i k) v) := by
      intro j0 hEq
      obtain ⟨h1, h2, h3⟩ := (cast_idx_eq _).mp hEq
      obtain ⟨hi, -⟩ := AdaptiveNativeTilePhase.jointIdx_eq_jointIdx.mp h2
      exact hsrc ⟨h1, hi, h3⟩
    have hzR : ∀ j : Fin (a.block id).d,
        Fin.cast (a.block id).count (idx u' (AdaptiveNativeTilePhase.jointIdx i' j') v')
          ≠ Fin.cast (a.block id).count
              (idx u (AdaptiveNativeTilePhase.jointIdx i j) v) := by
      intro j hEq
      obtain ⟨h1, h2, h3⟩ := (cast_idx_eq _).mp hEq
      obtain ⟨hi, -⟩ := AdaptiveNativeTilePhase.jointIdx_eq_jointIdx.mp h2.symm
      exact hsrc ⟨h1, hi.symm, h3⟩
    simp only [hzL, hzR, ↓reduceIte]
    simp

#print axioms tokAct_phase_column

end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

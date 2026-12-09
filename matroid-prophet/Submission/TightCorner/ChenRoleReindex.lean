/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenRoleFamily
import Submission.OAI.Probability.MatroidProphet.Pivots.Reindex

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- The identity of an occurrence is its label within each movable block;
changing the enumeration of a block preserves the realized certificate. -/
noncomputable def ChenRoleStreamWitness.reindex
    {n : ℕ} {a : ℤ} {ε : Fin 2} {L I G Z G' Z' : Type*}
    [Fintype G] [Fintype Z] [Fintype G'] [Fintype Z'] [DecidableEq L]
    {M : Matroid (Fin n)} {F : ℤ → Set (Fin n)} {K : ParityWindow a ε → Set (Fin n)}
    {label : L → Fin n} {gi : G → L} {zi : Z → L} {test : L → Prop}
    {ι : I → L} {role : L → Fin 6} {R : Finset L}
    (W : ChenRoleStreamWitness M F K label gi zi test ι role R)
    (eg : G' ≃ G) (ez : Z' ≃ Z) :
    ChenRoleStreamWitness M F K label (gi ∘ eg) (zi ∘ ez) test ι role R := by
  classical
  let e₁ := Equiv.sumCongr (Equiv.refl (ChenFirstOld F a)) eg
  let e₂ := Equiv.sumCongr (Equiv.refl (ChenPhaseOld F a ε K)) (Equiv.sumCongr eg ez)
  let g := label ∘ gi
  let z := label ∘ zi
  let old₁ := fun k : IntWindow a => F k.val
  let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
  let t₁ := chenFirstTime (F := F) (a := a) g W.time
  let t₂ := chenPhaseTime (F := F) (K := K) g z W.time W.β
  let l₁ := blockLabel old₁ g
  let l₂ := blockLabel old₂ (Sum.elim g z)
  have hl₁ : blockLabel old₁ (label ∘ gi ∘ eg) = l₁ ∘ e₁ := by
    funext o
    cases o <;> rfl
  have hl₂ : blockLabel old₂ (Sum.elim (label ∘ gi ∘ eg) (label ∘ zi ∘ ez)) = l₂ ∘ e₂ := by
    funext o
    rcases o with o | (i | j) <;> rfl
  have ht₁ : chenFirstTime (F := F) (a := a) (label ∘ gi ∘ eg) (W.time ∘ eg) = t₁ ∘ e₁ := by
    funext o
    cases o <;> rfl
  have ht₂ : chenPhaseTime (F := F) (K := K) (label ∘ gi ∘ eg) (label ∘ zi ∘ ez)
      (W.time ∘ eg) (W.β ∘ ez) = t₂ ∘ e₂ := by
    funext o
    rcases o with o | (i | j) <;> rfl
  let hb : ∀ i, a ≤ (W.time ∘ eg) i ∧ (W.time ∘ eg) i ≤ 0 := fun i => W.time_bounds (eg i)
  have hs₁ : blockStage old₁ (windowPlacement a (W.time ∘ eg) hb) =
      blockStage old₁ (windowPlacement a W.time W.time_bounds) ∘ e₁ := by
    funext o
    cases o <;> rfl
  have hs₂ : blockStage old₂ (phasePlacement (parityPlacement a ε (W.time ∘ eg) hb) (W.β ∘ ez)) =
      blockStage old₂ (phasePlacement (parityPlacement a ε W.time W.time_bounds) W.β) ∘ e₂ := by
    funext o
    rcases o with o | (i | j) <;> rfl
  refine ⟨W.time ∘ eg, hb, fun i => W.time_gap (eg i), W.β ∘ ez, W.kept ∘ eg,
    fun i => W.role_gen (eg i), ?_, ?_, ?_, e₁.symm ∘ W.pivotFirst, e₂.symm ∘ W.pivotSecond,
    ?_, ?_, ?_, W.residual_test⟩
  · intro i
    rw [hl₁, ht₁, chen_kept_reindex]
    exact W.keepFirst (eg i)
  · intro i
    rw [hl₂, ht₂, chen_kept_reindex]
    exact W.keepGen (eg i)
  · intro j
    rw [hl₂, ht₂, chen_kept_reindex]
    exact W.keepWit (ez j)
  · intro i
    rw [hl₁, ht₁, isPivot_reindex]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using W.isPivotFirst i
  · intro i
    rw [hl₂, ht₂, isPivot_reindex]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using W.isPivotSecond i
  · intro i
    rw [hs₁, hs₂]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using W.residual_iff i

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

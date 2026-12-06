/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.JointThirtyDifferential

namespace GridRefinement.JointThirty

universe u

variable {F : Type u} [Field F] {n m : ℕ}

/-- Renumbering points does not affect the hypotheses on their loci or genericity. -/
def reindexPositions (P : GridPositions F n m) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) : GridPositions F n m :=
  ⟨P.z ∘ σ, P.w ∘ σ, P.a ∘ τ, P.b ∘ τ⟩

lemma generalPosition_reindex {B : Subfield F} {P : GridPositions F n m}
    (h : GeneralPosition B P) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    GeneralPosition B (reindexPositions P σ τ) := by
  let left (d : ℕ) : Fin n × Fin d ≃ Fin n × Fin d := σ.prodCongr (Equiv.refl _)
  let right (d : ℕ) : Fin m × Fin d ≃ Fin m × Fin d := τ.prodCongr (Equiv.refl _)
  cases h with
  | planePlane h =>
    refine .planePlane ?_
    convert h.comp _ ((left 2).sumCongr (right 2)).injective using 1
    funext x
    cases x <;> rfl
  | planeCurve g hg hr hj hd =>
    refine .planeCurve g hg (fun j => hr (τ j)) ?_ (hd.comp τ.injective)
    convert hj.comp _ ((left 2).sumCongr τ).injective using 1
    funext x
    cases x <;> rfl
  | curvePlane f hf hd hl hj =>
    refine .curvePlane f hf hd (fun i => hl (σ i)) ?_
    convert hj.comp _ ((left 1).sumCongr (right 2)).injective using 1
    funext x
    cases x <;> rfl
  | curveCurve f g hf hg hfd hgd hfs hgs hl hr hj hd hu =>
    refine .curveCurve f g hf hg hfd hgd hfs hgs (fun i => hl (σ i)) (fun j => hr (τ j))
      ?_ (hd.comp τ.injective) hu
    convert hj.comp _ ((left 1).sumCongr τ).injective using 1
    funext x
    cases x <;> rfl

end GridRefinement.JointThirty
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

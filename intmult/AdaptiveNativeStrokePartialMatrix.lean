/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeStageOps

namespace AdaptiveTape.StrokeMinor.LinearRows
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
open NativeSite.AstraMint.StrokeStageOps
noncomputable section
variable {L B Q : Type} [DecidableEq L] [Fintype L] [Fintype B] [Fintype Q]
  {p : ℕ} [Fact p.Prime] (r : B → Rectangle L)

def partialTag : (L ⊕ (Q × Endpoint r false)) → L ⊕ (Q × B) :=
  Sum.map id (fun z => (z.1,z.2.2.1))

def indicator {D : Type} (p : ℕ) [DecidableEq D] (d a : D) : ZMod p := if d = a then 1 else 0

theorem partialMatrix [DecidableEq B] [DecidableEq Q] {n : ℕ}
    (x : (L ⊕ (Q × Endpoint r false)) → Fin n → ZMod p) (d : L ⊕ (Q × B)) (k : Fin n) :
    partialTable r x d k = ∑ a, indicator p d (partialTag r a) * x a k := by
  rw [partialTable_eval]
  cases d with
  | inl v =>
    rw [Finset.sum_eq_single (Sum.inl v)]
    · simp [partialTable,indicator,partialTag]
    · intro a _ ha
      cases a with
      | inl w => simp [indicator,partialTag,show v ≠ w from fun h => ha (congrArg Sum.inl h.symm)]
      | inr z => simp [indicator,partialTag]
    · simp
  | inr jb =>
    obtain ⟨j,b⟩ := jb
    let e : (r b).sources → L ⊕ Q × Endpoint r false := fun v => .inr (j,⟨v.1,b,v.2⟩)
    have he : Function.Injective e := by
      intro v w eq
      exact Subtype.ext (congrArg (fun z : Q × Endpoint r false => z.2.1) (Sum.inr.inj eq))
    rw [partialTable]
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro a ha
      have h : Sum.inr (j,b) ≠ partialTag r a := by
        intro eq
        apply ha
        rcases a with v | ⟨q,v,c,h⟩
        · contradiction
        · change Sum.inr (j,b) = (Sum.inr (q,c) : L ⊕ Q × B) at eq
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
          exact ⟨⟨v,h⟩,rfl⟩
      simp [indicator,h]
    · intro v
      simp [e,partialTag,indicator]

#print axioms partialMatrix
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

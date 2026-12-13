/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRecipeFactors
import AdaptiveNativeStrokeDecodeShape

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code NativeSite.AstraMint
open SignRecipe RecipeFactorsSlim42
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512

variable {I X : Type} [Codec X] {x : I → X} {R N f G S : I → ℕ}

abbrev Powers (R N f : I → ℕ) : Prop := ∀ e : I → ℕ, Dom R e →
  (∀ i, (2^f i)^e i ≤ N i) → Fast R N (fun i => (tally (2^f i),tally (e i)))
    (fun i => tally ((2^f i)^e i))

theorem evalRecipe {r : I → Recipe} (pw : Powers R N f)
    (hg : ∀ i, 0 < G i) (hs : ∀ i, 0 < S i) (gn : ∀ i, G i ≤ N i) (sn : ∀ i, S i ≤ N i)
    (he : Dom R (fun i => (r i).1.length))
    (hl : ∀ i, recipeValue (f i) (G i) (S i) (r i) ≤ N i)
    (base : Fast R N x (fun i => tally (2^f i)))
    (lg : Fast R N x (fun i => tally (G i))) (ls : Fast R N x (fun i => tally (S i)))
    (hr : Fast R N x r) : Fast R N x (fun i => tally (recipeValue (f i) (G i) (S i) (r i))) := by
  let a := fun i => (2^f i)^(r i).1.length
  have hval (i : I) : recipeValue (f i) (G i) (S i) (r i) =
      a i * selNat (r i).2.1 (G i) * selNat (r i).2.2 (S i) := by
    cases u : (r i).2.1 <;> cases v : (r i).2.2 <;> simp [recipeValue,a,u,v,selNat]
  have prod := fun i => (hval i).symm.le.trans (hl i)
  have bound : ∀ i, a i ≤ N i := by
    intro i
    exact (Nat.le_mul_of_pos_right _ (selNat_pos (b := (r i).2.1) (hg i))).trans
      ((Nat.le_mul_of_pos_right _ (selNat_pos (b := (r i).2.2) (hs i))).trans (prod i))
  have expn : Fast R N x (fun i => tally (r i).1.length) :=
    (hr.thenDo (Fast.easy hr.finish Easy.fst)).eq (fun i => NativePrice.tally_eq_of_length (by simp))
  have pow : Fast R N x (fun i => tally (a i)) := (base.pair expn).thenDo (pw _ he bound)
  have u := hr.thenDo (Fast.easy hr.finish (show Easy (fun t : Recipe => t.2.1) by fun_prop))
  have v := hr.thenDo (Fast.easy hr.finish (show Easy (fun t : Recipe => t.2.2) by fun_prop))
  have pos : ∀ i, 0 < a i := by intro i; unfold a; positivity
  exact ((u.pair (lg.pair (v.pair (ls.pair pow)))).thenDo
    (recipeFactors_fast pos hg hs gn sn prod)).eq (fun i => congrArg tally (hval i).symm)

#print axioms evalRecipe
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

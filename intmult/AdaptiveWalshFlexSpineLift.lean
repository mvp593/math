/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreePort
import AdaptiveWalshStrokeRational

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private partialPrefixChart prefixAxes from AdaptiveWalshPartialXorPlan
noncomputable section
set_option maxHeartbeats 420000
variable {a n r s h : ℕ}

private theorem tally_inj : Function.Injective (fun i : Fin a => tally i.val) := by
  intro x y e
  exact Fin.ext (by simpa only [tally_length] using congrArg List.length e)

theorem prefix_chart (e : a = n+r) (l : List (Fin a))
    (hl : l.map (fun i => tally i.val) = down (tally n)) :
    let u := (resize e).trans (splitBits n r)
    partialLocal l.reverse = partialChart u u := by
  subst a
  have eq : l = (prefixAxes n r).reverse := by
    apply (List.map_injective_iff.mpr tally_inj)
    rw [hl]
    simp [prefixAxes,down,List.ofFn_eq_map,Function.comp_def]
  rw [eq,List.reverse_reverse,partialPrefixChart]; rfl

theorem triple_chart (e : a = n+(r+s)) (l : List (Fin a))
    (hl : l.map (fun i => tally i.val) = down (tally n)) :
    let u := (resize e).trans ((splitBits n (r+s)).trans
      ((LinearEquiv.refl _ (Bits n)).prodCongr (splitBits r s)))
    partialLocal l.reverse = partialChart u u := by
  rw [prefix_chart e l hl]
  intro u
  ext y x
  simp only [partialChart,u,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply,EmbeddingLike.apply_eq_iff_eq]
  split
  · exact if_pos (by assumption)
  · exact if_neg (by assumption)

theorem spine_lift (l : List (Fin a)) (x : Addr a h → ℚ) :
    up (spineQ l x) = lift h (partialLocal l.reverse) *ᵥ up x := by
  rw [up_spine,← implements_partial l.reverse h]; rfl

theorem act_lift (u : Signed a) (x : Addr a h → ℚ) :
    up (u.act x) = lift h u.mat *ᵥ up x := by
  rw [up_act]
  funext y
  rw [u.read,Signed.act]
  rcases u.unit y with e|e <;> norm_num [e]

#print axioms triple_chart
#print axioms spine_lift
#print axioms act_lift
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

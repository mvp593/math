/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeExpandFast
import AdaptiveNativeStrokeShapeLimits
import AdaptiveNativeStrokeShapeSize

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint NativeSite.AstraTri NativeSite.AstraMint.StrokeMicro
open SignRecipe ShapeSize42 ShapeLimitsBlock
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512

variable {I X : Type} [Codec X] {x : I → X} {R N p k f m G S : I → ℕ}

theorem expandScan (s : ∀ i, Scan (p i) (k i) (f i) (m i)) (pw : Powers R N f)
    (hg : ∀ i, 0 < G i) (hs : ∀ i, 0 < S i) (gn : ∀ i, G i ≤ N i) (sn : ∀ i, S i ≤ N i)
    (hm : ∀ i, 2 ≤ m i) (cap : ∀ i, Capacity (p i) (k i) (f i) (m i) (G i) (S i) = N i)
    (hw : Dom R (fun i => hammingReserve (p i) (k i))) (hd : Dom R m)
    (base : Fast R N x (fun i => tally (2^f i)))
    (lg : Fast R N x (fun i => tally (G i))) (ls : Fast R N x (fun i => tally (S i)))
    (hr : Fast R N x (fun i => encode (s i))) :
    Fast R N x (fun i => tall (expand (f i) (G i) (S i) (encode (s i)))) := by
  let r := fun i => encode (s i)
  have bound (i : I) := encode_recipe_lengths_le (s i)
  have dims (i : I) := values_dims_le (hm i) (hg i) (hs i) (cap i) (s i)
  simp only [← expand_encode, expand] at dims
  have proj {Y : Type} [Codec Y] (g : Header → Y) (e : Easy g) : Fast R N x (fun i => g (r i)) :=
    hr.thenDo (Fast.easy hr.finish e)
  have a := evalRecipe (r := fun i => (r i).2.2.1) pw hg hs gn sn
    (dom_of_width_m_bound hw hd (fun i => (bound i).1)) (fun i => (dims i).1)
    base lg ls (proj (fun h => h.2.2.1) (by fun_prop))
  have b := evalRecipe (r := fun i => (r i).2.2.2.1) pw hg hs gn sn
    (dom_of_width_m_bound hw hd (fun i => (bound i).2.1)) (fun i => (dims i).2.1)
    base lg ls (proj (fun h => h.2.2.2.1) (by fun_prop))
  have c := evalRecipe (r := fun i => (r i).2.2.2.2) pw hg hs gn sn
    (dom_of_width_m_bound hw hd (fun i => (bound i).2.2)) (fun i => (dims i).2.2)
    base lg ls (proj (fun h => h.2.2.2.2) (by fun_prop))
  exact (proj Prod.fst Easy.fst).pair ((proj (fun h => h.2.1) (by fun_prop)).pair (a.pair (b.pair c)))

#print axioms expandScan
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

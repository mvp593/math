/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotMerged

namespace AdaptiveTape.AstraPivot.Recipe.Pad
open OAI.Computability.NearSquareRoot.Interchange NativeFourier.Axis
noncomputable section
set_option maxHeartbeats 450000
variable {p d b w : ℕ} (e : w * b = d)

def split (e : w * b = d) : Fin w × Fin b ≃ Fin d := finProdFinEquiv.trans (finCongr e)

def take (s : Fin w) : Vec p d →+ Vec p b where
  toFun x c := x (split e (s,c))
  map_zero' := rfl
  map_add' _ _ := rfl

def lift (a : Vec p b →+ Vec p b) : Vec p d →+ Vec p d where
  toFun x z := let q := (split e).symm z; a (take e q.1 x) q.2
  map_zero' := by funext z; simp
  map_add' x y := by funext z; simp

theorem take_lift (a : Vec p b →+ Vec p b) (x : Vec p d) (s : Fin w) :
    take e s (lift e a x) = a (take e s x) := by
  funext c
  change (let q := (split e).symm (split e (s,c)); a (take e q.1 x) q.2) = _
  rw [Equiv.symm_apply_apply]

theorem ext {x y : Vec p d} (h : ∀ s, take e s x = take e s y) : x = y := by
  funext z
  obtain ⟨⟨s,c⟩,rfl⟩ := (split e).surjective z
  exact congrFun (h s) c

/-- The physically stored clock has a private padding factor. Each block
sees the actual, shorter clock recipe with exactly the same pivot routes. -/
theorem merged {k m f G S n : ℕ} [Fact p.Prime] (h : Capacity p k f m G S = n) (hp : 2 < p)
    (a : Vec p b →+ Vec p b) (q : Fin m → Vec p b →+ Vec p b)
    (Y : Lbl p k → Fin n → Vec p d) (v : Lbl p k) (z : Fin n) (s : Fin w) :
    take e s (Recipe.merged h hp (lift e a) (fun j => lift e (q j)) Y v z) =
      Recipe.merged h hp a q (fun l t => take e s (Y l t)) v z := by
  rw [merged_eq,merged_eq,map_add,map_sum]
  simp only [take_lift]

#print axioms ext
#print axioms merged
end
end AdaptiveTape.AstraPivot.Recipe.Pad
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

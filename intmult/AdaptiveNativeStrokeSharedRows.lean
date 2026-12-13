/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSharedMap

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 490000
variable {I H X Y : Type} [Codec X] [Codec Y] [Codec H] {D : I → Type}
  {R N : I → ℕ} {h : I → H}

theorem Fits.mapped (l : ∀ i, List (D i)) (x : ∀ i, D i → X)
    (len : Dom R (fun i => (l i).length))
    (each : Fits (fun j : Sigma D => R j.1) (fun j => N j.1) (fun j => x j.1 j.2)) :
    Fits R N (fun i => (l i).map (x i)) := by
  obtain ⟨C,e,hC⟩ := each
  apply ((Cost.const R N 1).add ((((Cost.clock R N e).times C).add (Cost.const _ _ 1)).factor len)).mono
  intro i
  have b : ∀ t ∈ (l i).map (x i), size t ≤ C * bill R N e i := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact hC ⟨i,a⟩
  simpa only [List.length_map,Nat.mul_comm (l i).length] using sizeList _ b

theorem Fast.sharedRows (l : ∀ i, List (D i)) (x : ∀ i, D i → X) (y : ∀ i, D i → Y)
    (len : Dom R (fun i => (l i).length)) (header : Fits R N h)
    (step : Fast (fun j : Sigma D => R j.1) (fun j => N j.1)
      (fun j => (h j.1,x j.1 j.2)) (fun j => y j.1 j.2)) :
    Fast R N (fun i => (h i,(l i).map (x i))) (fun i => (l i).map (y i)) := by
  have data := Fits.mapped l x len (step.start.easy Easy.snd)
  have input := header.pair data
  exact Fast.sharedMap l x y len (Fast.easy input Easy.fst) (Fast.easy input Easy.snd) step

theorem Fast.enlarge {M : I → ℕ} {x : I → X} {y : I → Y} (run : Fast R N x y)
    (le : ∀ i, N i ≤ M i) : Fast R M x y := by
  obtain ⟨e,h⟩ := run
  have he (i : I) : bill R N e i ≤ bill R M e i := Nat.mul_le_mul_right _ (Nat.succ_le_succ (le i))
  exact ⟨e,h.mono he he⟩

#print axioms Fast.sharedRows
#print axioms Fast.enlarge
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

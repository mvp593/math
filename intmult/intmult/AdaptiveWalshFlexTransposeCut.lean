/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCutAt
import AdaptiveWalshFreeCharts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section
set_option maxHeartbeats 430000
variable {X : Type} {r : Regime X} {d h c : X → ℕ}

/-- A coordinate splitter preserving the pairing needs only a forward
algorithm. Apply that algorithm to a single basis vector to read each
coordinate of the input back from the two outputs. -/
theorem splitBy (u : (i : X) → Cut (d i) (h i) (c i))
    (hd : r.Has (fun i => tally (d i)))
    (pair : ∀ i x y, x ⬝ᵥ y = (u i x).1 ⬝ᵥ (u i y).1 + (u i x).2 ⬝ᵥ (u i y).2)
    (forward : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j →
      ∀ x : (i : I) → Bits (d (j i)), VectorAt s x →
      VectorAt s (n:=fun i => h (j i)) (fun i => (u (j i) (x i)).1) ∧
      VectorAt s (n:=fun i => c (j i)) (fun i => (u (j i) (x i)).2)) : CutAt r u := by
  intro x
  refine ⟨forward id ⟨fun _ => rfl,Regime.self⟩ x,?_⟩
  rintro ⟨l,b⟩
  apply vectorBy hd
  intro I s j a k hk
  obtain ⟨m,n⟩ := forward j a _ (basisAt (n:=fun i => d (j i)) (a.get hd) (k:=k) hk)
  have e := ((l.pull a).dot m).add ((b.pull a).dot n)
  simp only [← pair,dotProduct_single_one] at e
  exact e

theorem transposeBy (u v : (i : X) → Bits (d i) ≃ₗ[ZMod 2] Bits (d i))
    (hd : r.Has (fun i => tally (d i))) (pair : ∀ i x y, u i x ⬝ᵥ v i y = x ⬝ᵥ y)
    (run : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j →
      ∀ x : (i : I) → Bits (d (j i)), VectorAt s x ↔
      VectorAt s (n:=fun i => d (j i)) (fun i => v (j i) (x i)))
    (x : (i : X) → Bits (d i)) : VectorAt r x ↔ VectorAt r (n:=d) (fun i => u i (x i)) := by
  constructor
  · intro hx
    apply vectorBy hd
    intro I s j a k hk
    have b := basisAt (n:=fun i => d (j i)) (a.get hd) (k:=k) hk
    have z := (run j a (fun i => (v (j i)).symm (Pi.single (k i) 1))).mpr (by
      simp only [LinearEquiv.apply_symm_apply]; exact b)
    have e := (hx.pull a).dot z
    have t i : x (j i) ⬝ᵥ (v (j i)).symm (Pi.single (k i) 1) = u (j i) (x (j i)) (k i) := by
      rw [← pair,LinearEquiv.apply_symm_apply,dotProduct_single_one]
    simp only [t] at e; exact e
  · intro hx
    apply vectorBy hd
    intro I s j a k hk
    have z := (run j a _).mp (basisAt (n:=fun i => d (j i)) (a.get hd) (k:=k) hk)
    have e := (hx.pull a).dot z
    simp only [pair,dotProduct_single_one] at e; exact e

#print axioms splitBy
#print axioms transposeBy
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

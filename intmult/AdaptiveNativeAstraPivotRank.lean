/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotBank

/-! Exact O(a) compilation for a rank-one update with a visible unit
pivot and determinant ±1. This also handles the characteristic-two
address collapse. -/
namespace AdaptiveTape.AstraPivot.Bank
noncomputable section
set_option maxHeartbeats 1200000
variable {U R : Type} [DecidableEq U] [CommRing R] [Fintype U]

omit [Fintype U] in
@[simp] theorem spot (b : U) : (spike b : U → R) b = 1 := by simp [spike]

theorem signedGather (b : U) (φ : (U → R) →ₗ[R] R) (h : φ (spike b) = 0 ∨ φ (spike b) = -2) :
    Bank (fun x : U → R => x + φ x • spike b) (2*Fintype.card U) := by
  rcases h with h | h
  · exact gather _ _ h
  let χ := φ + (2:R) • (LinearMap.proj b : (U → R) →ₗ[R] R)
  have he : χ (spike b) = 0 := by simp [χ,h]
  have hz (x : U → R) : χ (negateSlot b x) = φ x + 2 * x b := by
    rw [negateSlot,map_add,map_smul,he,smul_zero,add_zero]; rfl
  have ht : ((fun x : U → R => x + χ x • spike b) ∘ negateSlot b) =
      (fun x : U → R => x + φ x • spike b) := by
    funext x; simp only [Function.comp_apply,hz]; simp only [negateSlot,add_smul,neg_mul,neg_smul]; abel
  rw [← ht]; exact ((flip b).thenDo (gather _ _ he)).weaken (by omega)

theorem rankOne (b : U) (v : U → R) (hv : v b = 1) (φ : (U → R) →ₗ[R] R)
    (h : φ v = 0 ∨ φ v = -2) :
    Bank (fun x : U → R => x + φ x • v) (6*Fintype.card U) := by
  let u := v - spike b
  have hu : u b = 0 := by simp [u,hv]
  let ψ := φ + (φ u) • (LinearMap.proj b : (U → R) →ₗ[R] R)
  have he : ψ (spike b) = φ v := by simp [ψ,u]
  let back := fun x : U → R => x + x b • (-u)
  let add := fun x : U → R => x + ψ x • spike b
  let push := fun x : U → R => x + x b • u
  have hb (x : U → R) : back x b = x b := by simp [back,hu]
  have hz (x : U → R) : ψ (back x) = φ x := by
    change φ (back x) + φ u * back x b = φ x
    rw [hb]; unfold back; rw [map_add,map_smul,map_neg,smul_eq_mul,mul_neg,mul_comm]; abel
  have ht : push ∘ (add ∘ back) = (fun x : U → R => x + φ x • v) := by
    funext x
    simp only [Function.comp_apply,push,add,hz,Pi.add_apply,hb,Pi.smul_apply,spot,
      smul_eq_mul,mul_one]; simp only [back,add_smul,smul_neg,u,smul_sub]; abel
  rw [← ht]
  exact (((fan b (-u) (by simp [hu])).thenDo (signedGather b ψ (he.symm ▸ h))).thenDo
    (fan b u hu)).weaken (by omega)
end
#print axioms rankOne
end AdaptiveTape.AstraPivot.Bank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

import ArtinPrimitiveRoots.Theta.TorusIndPart1

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-TORUS-IND -/

section Torus

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- **tor:pairing** (nondegeneracy on `K^×/K^{×3}`). -/
theorem torusPairing_nondeg (x : (v.adicCompletion F)ˣ)
    (hx : ∀ y, torusPairing D H v x y = 1) : ∃ t : (v.adicCompletion F)ˣ, x = t ^ 3 := by
  have hfour (y : (v.adicCompletion F)ˣ) : (H.hilb v x y) ^ 4 = 1 := by
    have hskew := H.skew v x y
    rw [mul_comm] at hskew
    have hyx : H.hilb v y x = (H.hilb v x y)⁻¹ :=
      eq_inv_of_mul_eq_one_left hskew
    let a : F := (((H.hilb v x y : rootsOfUnity 6 F) : Fˣ) : F)
    have hval : D.σ0 a ^ 2 * D.σ0 a ^ 2 = 1 := by
      have h := congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ)) (hx y)
      simpa [torusPairing, hyx, muThree, a, ← map_pow] using h
    apply rootsOfUnity.coe_injective
    apply D.σ0.injective
    simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
    calc
      D.σ0 (a ^ 4) = (D.σ0 a) ^ 4 := by rw [map_pow]
      _ = D.σ0 a ^ 2 * D.σ0 a ^ 2 := by ring
      _ = D.σ0 1 := by simpa [a] using hval
  have hsq (y : (v.adicCompletion F)ˣ) : (H.hilb v x y) ^ 2 = 1 := by
    let z := H.hilb v x y
    have h6 : z ^ 6 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 6 (z : Fˣ)).mp z.2
    have h4 : z ^ 4 = 1 := hfour y
    calc
      z ^ 2 = z ^ 6 * (z ^ 4)⁻¹ := by group
      _ = 1 := by rw [h6, h4]; simp
  have hnondeg : ∀ y, H.hilb v (x ^ 2) y = 1 := by
    intro y
    calc
      H.hilb v (x ^ 2) y = H.hilb v x y * H.hilb v x y := by
        simpa [pow_two] using H.mul_left v x x y
      _ = 1 := by simpa [pow_two] using hsq y
  obtain ⟨c, hc⟩ := H.nondeg v (x ^ 2) hnondeg
  let q : (v.adicCompletion F)ˣ := x / c ^ 3
  have hq : q ^ 2 = 1 := by
    dsimp [q]
    rw [div_pow, hc]
    rw [div_eq_mul_inv, show (c ^ 3) ^ 2 = c ^ 6 by rw [← pow_mul]]
    exact mul_inv_cancel _
  have hqval : ((q : v.adicCompletion F) ^ 2) = 1 := by
    have h := congrArg (fun u : (v.adicCompletion F)ˣ => (u : v.adicCompletion F)) hq
    simpa using h
  rcases sq_eq_one_iff.mp hqval with hqpos | hqneg
  · have hqeq : q = 1 := Units.ext hqpos
    refine ⟨c, ?_⟩
    calc
      x = q * c ^ 3 := by simp [q]
      _ = c ^ 3 := by rw [hqeq]; simp
  · have hqeq : q = -1 := Units.ext hqneg
    refine ⟨-c, ?_⟩
    calc
      x = q * c ^ 3 := by simp [q]
      _ = (-1) * c ^ 3 := by rw [hqeq]
      _ = (-c) ^ 3 := by
        apply Units.ext
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        ring


end Torus

end ArtinPrimitiveRoots.A1.Theta

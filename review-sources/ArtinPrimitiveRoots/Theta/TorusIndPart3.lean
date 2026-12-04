import ArtinPrimitiveRoots.Theta.TorusIndPart2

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

/-- **tor:center**: `t ↦ a(t³)` is a homomorphism into the centre of the covering torus. -/
theorem a_cube_mul (L : FinLocalCover D H v) (s t : (v.adicCompletion F)ˣ) :
    L.a (s ^ 3) * L.a (t ^ 3) = L.a ((s * t) ^ 3) ∧ ∀ y, L.a (s ^ 3) * L.a y = L.a y * L.a (s ^ 3) := by
  have hmul (x y : (v.adicCompletion F)ˣ) :
      H.hilb v (x ^ 3) (y ^ 3) = (H.hilb v x y) ^ 9 := by
    simp [pow_succ, H.mul_left, H.mul_right] <;> ac_rfl
  have hleft (x y : (v.adicCompletion F)ˣ) :
      H.hilb v (x ^ 3) y = (H.hilb v x y) ^ 3 := by
    simp [pow_succ, H.mul_left]
  have hright (x y : (v.adicCompletion F)ˣ) :
      H.hilb v x (y ^ 3) = (H.hilb v x y) ^ 3 := by
    simp [pow_succ, H.mul_right]
  have hcube (ζ : rootsOfUnity 6 F) : muThree D (ζ ^ 9) = 1 := by
    rw [show ζ ^ 9 = (ζ ^ 3) ^ 3 by group]
    exact torusIndAux_muThree_pow_three_eq_one D (ζ ^ 3)
  constructor
  · have hs : muThree D (H.hilb v (s ^ 3) (t ^ 3)) = 1 := by
      rw [hmul]
      exact hcube (H.hilb v s t)
    calc
      L.a (s ^ 3) * L.a (t ^ 3) =
          L.z (muThree D (H.hilb v (s ^ 3) (t ^ 3))) * L.a (s ^ 3 * t ^ 3) :=
        L.a_mul (s ^ 3) (t ^ 3)
      _ = L.a ((s * t) ^ 3) := by rw [hs]; simp [mul_pow]
  · intro y
    have hs : muThree D (H.hilb v (s ^ 3) y) = 1 := by
      rw [hleft]
      exact torusIndAux_muThree_pow_three_eq_one D (H.hilb v s y)
    have hy : muThree D (H.hilb v y (s ^ 3)) = 1 := by
      rw [hright]
      exact torusIndAux_muThree_pow_three_eq_one D (H.hilb v y s)
    have hpair : torusPairing D H v (s ^ 3) y = 1 := by
      simp [torusPairing, hs, hy]
    have hc := torus_commutator (L := L) (x := s ^ 3) (y := y)
    rw [hpair] at hc
    have hcomm : L.a (s ^ 3) * L.a y = L.a y * L.a (s ^ 3) := by
      calc
        L.a (s ^ 3) * L.a y =
            (L.a (s ^ 3) * L.a y * (L.a (s ^ 3))⁻¹ * (L.a y)⁻¹) *
              (L.a y * L.a (s ^ 3)) := by group
        _ = L.a y * L.a (s ^ 3) := by rw [hc]; simp
    exact hcomm


end Torus

end ArtinPrimitiveRoots.A1.Theta

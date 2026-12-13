/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCenter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private packPair from AdaptiveWalshChargedPlans
noncomputable section
variable {d h c m : ℕ}

abbrev Cut (d h c : ℕ) := Bits d ≃ₗ[ZMod 2] Bits h × Bits c

def shuffle (h c : ℕ) : ((Bits h × Bits c) × (Bits h × Bits c)) ≃ₗ[ZMod 2]
    ((Bits h × Bits h) × (Bits c × Bits c)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def divide (u : Cut d h c) : Cut (d+d) (h+h) (c+c) :=
  (splitBits d d).trans ((u.prodCongr u).trans ((shuffle h c).trans
    ((splitBits h h).symm.prodCongr (splitBits c c).symm)))

def regroupFree (m : ℕ) (out : Bool) (u : Cut d h c) :
    Physical d m ≃ₗ[ZMod 2] Bits (h+h) × Bits (c+c) × Bits (m+m) :=
  (flatten d m out).trans (((divide u).prodCongr (LinearEquiv.refl _ (Bits (m+m)))).trans
    (LinearEquiv.prodAssoc _ _ _ _))

theorem parts_dot {a b : ℕ} (x y : Bits (a+b)) : x ⬝ᵥ y =
    ((splitBits a b x).1 ⬝ᵥ (splitBits a b y).1) + ((splitBits a b x).2 ⬝ᵥ (splitBits a b y).2) := by
  rw [dotProduct,Fin.sum_univ_add]; rfl

theorem joined_dot (x y : Bits h × Bits h) :
    (splitBits h h).symm x ⬝ᵥ (splitBits h h).symm y = x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 := by
  rw [parts_dot,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem divide_dot (u : Cut d h c) (v : Cut d c h)
    (dual : ∀ x y, x ⬝ᵥ y = (v y).2 ⬝ᵥ (u x).1 + (u x).2 ⬝ᵥ (v y).1)
    (x y : Bits (d+d)) : y ⬝ᵥ x =
    (divide u x).2 ⬝ᵥ (divide v y).1 + (divide v y).2 ⬝ᵥ (divide u x).1 := by
  rw [dotProduct_comm,parts_dot (a:=d) (b:=d),dual,dual]
  simp only [divide,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,shuffle,
    LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,joined_dot]
  abel

#print axioms divide_dot
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

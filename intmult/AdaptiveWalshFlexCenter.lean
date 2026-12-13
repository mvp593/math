/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPorts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization SynchronizedPair
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private packPair axes_split from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 490000
variable {n d m : ℕ}

theorem sandwich (l r : Signed n) (B : Local n) (y x : Bits n) :
    (l.mat * B * r.mat) y x = character (l.phase y) *
      B (l.address y) (r.address.symm x) * character (r.phase (r.address.symm x)) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (r.address.symm x)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single (l.address y)]
    · simp [Signed.mat]
    · intro z _ h; simp [Signed.mat,Ne.symm h]
    · simp
  · intro z _ h
    have ne : r.address z ≠ x := fun e => h (by rw [← e,LinearEquiv.symm_apply_apply])
    simp [Signed.mat,ne]
  · simp

def flatten (d m : ℕ) (out : Bool) := (pair d out).prodCongr (packPair m)

def chirp (x : Physical d m) := x.1.1 0 ⬝ᵥ x.1.2 0

theorem kernel (B : LinearMap.BilinForm (ZMod 2) (Bits d)) (e : ∀ u v, B u v = u ⬝ᵥ v)
    (y x : Physical d m) :
    primeCommonKernel binaryRoot B 1 d y x = character (chirp y) *
      (if (flatten d m true y).2 = (flatten d m false x).2 then
        (w : ℂ)^(d+d) * character ((flatten d m true y).1 ⬝ᵥ (flatten d m false x).1) else 0) *
      character (chirp x) := by
  have normal : (w : ℂ)^(d+d) = (2 : ℂ)⁻¹ ^ d := by rw [← two_mul,even_child_normalization]
  have sp : (flatten d m true y).2 = (flatten d m false x).2 ↔ x.2 = y.2 :=
    (packPair m).injective.eq_iff.trans eq_comm
  have dot : (flatten d m true y).1 ⬝ᵥ (flatten d m false x).1 =
      B (x.1.1 0) (y.1.2 0) + B (y.1.1 0) (x.1.2 0) := by
    change Fin.append (y.1.2 0) (y.1.1 0) ⬝ᵥ Fin.append (x.1.1 0) (x.1.2 0) = _
    rw [e,e,dotProduct,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,dotProduct]
    congr 1; apply Finset.sum_congr rfl; intro i _; exact mul_comm ..
  have phase_eq (z : Physical d m) : chirp z = -B (z.1.1 0) (z.1.2 0) := by
    rw [e]; exact (show ∀ t : ZMod 2, t = -t by decide) _
  have expand : B (x.1.1 0-y.1.1 0) (y.1.2 0-x.1.2 0) = chirp y +
      (B (x.1.1 0) (y.1.2 0) + B (y.1.1 0) (x.1.2 0)) + chirp x := by
    simp only [phase_eq,map_sub,LinearMap.sub_apply]; abel
  unfold primeCommonKernel
  simp only [Fintype.card_unique,invOf_eq_inv,Nat.cast_ofNat,inv_one,Units.val_one,one_mul,
    Finset.univ_unique,Finset.sum_singleton,sp,normal,dot,show (default : Fin 1) = 0 from rfl,expand]
  by_cases h : x.2 = y.2
  · simp only [h,ite_true,character,AddChar.map_add_eq_mul]; ring
  · simp [h]

#print axioms sandwich
#print axioms kernel
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

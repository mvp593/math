/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeWings

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private columnWord_spec sourcePlan_sign sourcePlan_append_implements plan_xors from AdaptiveWalshFreeSourceFactor
open private routed_lift from AdaptiveWalshSparseBridge
open private character_if from OAI.Computability.NearSquareRoot.KernelPassFactors
noncomputable section
set_option maxHeartbeats 640000

structure Signed (a : ℕ) where
  address : Bits a ≃ₗ[ZMod 2] Bits a
  phase : Bits a → ZMod 2

variable {a h : ℕ}

namespace Signed
variable (s t : Signed a)

def mat : Local a := fun y x => if s.address y = x then character (s.phase y) else 0

def seq : Signed a := ⟨s.address.trans t.address,fun y => s.phase y + t.phase (s.address y)⟩

theorem product : (s.seq t).mat = s.mat * t.mat := by
  ext y x
  rw [Matrix.mul_apply,Finset.sum_eq_single (s.address y)]
  · simp only [mat,seq,LinearEquiv.trans_apply,ite_true]
    by_cases e : t.address (s.address y) = x <;> simp [e,character,AddChar.map_add_eq_mul]
  · intro z _ hz; simp [mat,Ne.symm hz]
  · simp

def pull (y : Addr a h) := freeBridgeRoute s.address.toEquiv y
def sign (y : Addr a h) := freeBridgeSign s.phase y

theorem unit (y : Addr a h) : s.sign y = 1 ∨ s.sign y = -1 := by
  unfold sign freeBridgeSign
  generalize (Finset.univ : Finset (Fin h × Fin 2)) = z
  induction z using Finset.induction_on with
  | empty => simp
  | @insert c z hc ih =>
    rw [Finset.prod_insert hc]
    rcases ih with he | he <;> rw [he] <;> split <;> simp

theorem read (x : Addr a h → ℂ) (y : Addr a h) :
    (lift h s.mat *ᵥ x) y = (s.sign y : ℂ) * x (s.pull y) := by
  have row (z : Addr a h) : lift h s.mat y z = if s.pull y = z then (s.sign y : ℂ) else 0 := by
    change lift h (show Local a from fun i j => if s.address.toEquiv i = j then character (s.phase i) else 0) y z = _
    rw [routed_lift]
    by_cases e : freeBridgeRoute s.address.toEquiv y = z <;> simp [pull,sign,e]
  simp only [Matrix.mulVec,dotProduct,row,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Signed

variable {l : List (SourceOp a)}

theorem Wing.signed (w : Wing l) : ∃ s : Signed a, Implements (sourcePlan l) s.mat := by
  induction w with
  | nil =>
    refine ⟨⟨LinearEquiv.refl _ _,fun _ => 0⟩,?_⟩
    change Implements identity _
    convert (implements_identity (A := a)) using 1
    ext y x; by_cases e : y = x <;> simp [Signed.mat,character_if,Matrix.one_apply,e]
  | linear e =>
    refine ⟨⟨e.symm,fun _ => 0⟩,?_⟩
    rw [plan_xors]
    convert columnWord_spec e using 1
    ext y x; simp [Signed.mat,character_if,pushAddress,e.symm_apply_eq]
  | phase φ =>
    refine ⟨⟨LinearEquiv.refl _ _,φ⟩,?_⟩
    convert sourcePlan_sign φ using 1
    ext y x; by_cases e : y = x <;> simp [Signed.mat,diagonal_apply,e]
  | append _ _ ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ik
    exact ⟨s.seq t,by rw [Signed.product]; exact sourcePlan_append_implements hs ht⟩

def Wing.chart (w : Wing l) := w.signed.choose

theorem Wing.read (w : Wing l) (x : Addr a h → ℂ) (y : Addr a h) :
    (complexPlan h (sourcePlan l) *ᵥ x) y = (w.chart.sign y : ℂ) * x (w.chart.pull y) := by
  rw [show complexPlan h (sourcePlan l) = lift h w.chart.mat from w.signed.choose_spec h]
  exact w.chart.read x y

#print axioms Wing.read
#print axioms Signed.unit
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

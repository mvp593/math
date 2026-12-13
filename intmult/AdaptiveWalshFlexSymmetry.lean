/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGauge
import OAI.Computability.NearSquareRoot.KernelPassRational

namespace AdaptiveTape.SharedExecution.Gauge
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery Matrix
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 390000
variable {L b m : ℕ} {G : BitRoutingGeometry 2 L b} {v : BitLabel L b}
variable (a d : G.LabelCharts v)

abbrev Width (m : ℕ) (G : BitRoutingGeometry 2 L b) := Arity (m+1) (G.D-1)

def linear (m : ℕ) : Bits (Width m G) ≃ₗ[ZMod 2] Bits (Width m G) :=
  (physicalLinear (0 : Fin (m+1)) a.first a.second).trans (physicalLinear 0 d.first d.second).symm

theorem agrees (j : Fin (m+1)) (x : Bits (Width m G)) :
    physicalLinear j d.first d.second (linear a d m x) = physicalLinear j a.first a.second x := by
  have e : linear a d m x = move a d x := by
    apply (physicalLinear (0 : Fin (m+1)) d.first d.second).injective
    rw [align,linear,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [e,align]

theorem invariant (j : Fin (m+1)) (y x : Bits (Width m G)) :
    query j (linear a d m y) (linear a d m x) = query j y x := by
  conv_lhs => rw [physical_query_linear j G.form d.first d.second d.pair]
  conv_rhs => rw [physical_query_linear j G.form a.first a.second a.pair]
  rw [submatrix_apply,submatrix_apply,agrees,agrees]

def perm (m h : ℕ) : Equiv.Perm (Addr (Width m G) h) :=
  (expose h).trans ((Equiv.piCongrRight fun _ => (linear a d m).toEquiv).trans (expose h).symm)

theorem lifted {h : ℕ} (j : Fin (m+1)) (y x : Addr (Width m G) h) :
    rationalLift h (query j) (perm a d m h y) (perm a d m h x) = rationalLift h (query j) y x := by
  apply congrArg rationalPart
  change (∏ i : Fin h × Fin 2, query j (linear a d m (expose h y i)) (linear a d m (expose h x i))) =
    ∏ i : Fin h × Fin 2, query j (expose h y i) (expose h x i)
  exact Finset.prod_congr rfl fun i _ => invariant a d j _ _

theorem commute {h : ℕ} (j : Fin (m+1)) (x : Addr (Width m G) h → ℚ) (y : Addr (Width m G) h) :
    (rationalLift h (query j) *ᵥ (x ∘ perm a d m h)) y =
      (rationalLift h (query j) *ᵥ x) (perm a d m h y) := by
  apply Fintype.sum_equiv (perm a d m h)
  intro i
  exact congrArg (fun z => z * x (perm a d m h i)) (lifted a d j y i).symm

#print axioms commute
end
end AdaptiveTape.SharedExecution.Gauge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

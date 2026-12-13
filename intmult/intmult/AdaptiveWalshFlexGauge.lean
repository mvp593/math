/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBinaryLabelCharts

/-! Changing the dual tail coordinates of a label gives one permutation,
independent of the queried digit. It therefore passes through every query. -/
namespace AdaptiveTape.SharedExecution.Gauge
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 430000
variable {L b m : ℕ} {G : BitRoutingGeometry 2 L b} {v : BitLabel L b}

abbrev Half (G : BitRoutingGeometry 2 L b) := G.Space ≃ₗ[ZMod 2] ZMod 2 × G.AuxSpace

def changeTail (p q : Half G) (z : Index (m+1) (G.D-1) → ZMod 2) :
    Index (m+1) (G.D-1) → ZMod 2 := fun (c,i) => match i with
  | .inl j => z (c,.inl j)
  | .inr a => (q (p.symm (0,fun t => z (c,.inr t)))).2 a

private theorem read_tail (p q : Half G) (hp : p (G.vector v) = (1,0)) (hq : q (G.vector v) = (1,0))
    (same : ∀ x, (p x).1 = (q x).1) (r : ZMod 2) (z : G.AuxSpace) :
    q.symm (r,(q (p.symm (0,z))).2) = p.symm (r,z) := by
  have e : p.symm (r,z) = r • G.vector v + p.symm (0,z) := by
    apply p.injective
    rw [map_add,map_smul,hp,p.apply_symm_apply,p.apply_symm_apply]
    simp
  apply q.injective
  rw [q.apply_symm_apply,e,map_add,map_smul,hq]
  apply Prod.ext
  · simp [← same,p.apply_symm_apply]
  · simp

def move (a d : G.LabelCharts v) (x : Bits (Arity (m+1) (G.D-1))) :=
  let z := halves (m+1) (G.D-1) x
  (halves (m+1) (G.D-1)).symm (changeTail a.first d.first z.1,changeTail a.second d.second z.2)

theorem align (a d : G.LabelCharts v) (j : Fin (m+1)) (x : Bits (Arity (m+1) (G.D-1))) :
    physicalLinear j d.first d.second (move a d x) = physicalLinear j a.first a.second x := by
  unfold move
  let z := halves (m+1) (G.D-1) x
  change (endpointDigitCurry.trans (endpointQueryPhysicalChart j d.first.toEquiv d.second.toEquiv))
    (halves (m+1) (G.D-1) ((halves (m+1) (G.D-1)).symm _)) = _
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext c
    exact read_tail a.first d.first a.first_vector d.first_vector
      (fun t => (a.coordinate t).1.trans (d.coordinate t).1.symm) (z.1 (c,.inl j)) (fun t => z.1 (c,.inr t))
  · funext c
    exact read_tail a.second d.second a.second_vector d.second_vector
      (fun t => (a.coordinate t).2.trans (d.coordinate t).2.symm) (z.2 (c,.inl j)) (fun t => z.2 (c,.inr t))

#print axioms align
end
end AdaptiveTape.SharedExecution.Gauge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

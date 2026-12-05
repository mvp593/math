import Submission.PrivateGeometry
import Submission.PreparedGrid

namespace GridRefinement
open UnitDistanceGrid
open OAI.PlanarUnitDistances.Radicals

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

omit [IsAlgClosed F] in
/-- Plane-left branch with an 8×4 witness, starting from the edge labels
supplied by the transfer. The base here already contains anchor positions. -/
theorem eight_four_plane (G : LabelGrid k F 8 4) (C : Subfield F)
    (I : F) (hI : I^2 = -1) (hIC : I ∈ C)
    (hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C)
    (ha : Function.Injective G.a) (hb : Function.Injective G.b)
    (hx : AlgebraicIndependent C (fun ij : Fin 8 × Fin 2 => ![G.z ij.1, G.w ij.1] ij.2)) : False := by
  have hv : dot (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0))
      (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0)) ≠ 0 := by
    rw [euclidean_sep_norm I hI]
    exact mul_ne_zero (sub_ne_zero.mpr (ha.ne (by decide))) (sub_ne_zero.mpr (hb.ne (by decide)))
  obtain ⟨V,g,i,hp,hr',hR,hg,hi⟩ := prepare_eight_four G C I hI hr hIC hv _ hx
  let K := Coeff C g
  have hbase : C ≤ K.toSubfield := fun x hx => generator_field_le C g (base_mem g hx)
  let a : Fin 4 → K := fun j => ⟨G.a j, hbase (hr j).1⟩
  let b : Fin 4 → K := fun j => ⟨G.b j, hbase (hr j).2⟩
  obtain ⟨da,db,t,hU,hT⟩ := split_anchor_data V K.toSubfield I hI (hbase hIC) hg
  let x : Fin 2 → F := ![G.z i, G.w i]
  have hab : Function.Injective (fun j => (a j,b j)) := by
    intro j j' h
    exact ha (congrArg (fun p : K × K => (p.1 : F)) h)
  apply plane_normalized_obstruction I hI x hi a b da db t hab (G.l i) (V.H i) (V.A i)
    (G.label_ne_zero i) (G.dist i)
  · intro j
    have h := V.eqn i j
    rw [hp,hr',hR,hU,hT] at h
    exact h
  · intro j
    change V.A i - (t j : F) ≠ 0
    simpa only [hT] using V.nz i j

end GridRefinement

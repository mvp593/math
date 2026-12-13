/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotAtlas

/-! Every marked atom inside a rectangle is read either by all points on
one side or by none of them. Suppressing all unmarked atoms therefore
reduces the many simultaneous integer equations to *one* difference. -/
namespace AdaptiveTape.AstraPivot.Pt
open OAI.Computability.NearSquareRoot.Interchange
open private edges_of_cross edges_symm from OAI.Computability.NearSquareRoot.InterchangeLabelRectangles
noncomputable section
set_option maxHeartbeats 1000000
variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}
variable (i j t : Pt r) (a : Fin (2*p-1))

theorem same (h : i.side = j.side) : hammingDist (i.lab a) (j.lab a) ≠ p := by
  have hi : i.lab ∈ labelsOn i.side r := by
    rcases i with ⟨⟨b,u⟩,hu⟩; cases b <;> exact hu
  have hj : j.lab ∈ labelsOn j.side r := by
    rcases j with ⟨⟨b,u⟩,hu⟩; cases b <;> exact hu
  rw [h] at hi
  intro he
  have hh := Finset.card_eq_zero.mp (count_hammingRectangle_same hi hj)
  exact Finset.notMem_empty a (hh ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a,he⟩)

theorem diff (h : i.side ≠ j.side) (he : i.lab a ≠ j.lab a) : hammingDist (i.lab a) (j.lab a) = p := by
  rcases i with ⟨⟨b,u⟩,hu⟩; rcases j with ⟨⟨c,v⟩,hv⟩
  cases b <;> cases c
  · exact (h rfl).elim
  · exact (edges_of_cross (r := r) hu hv).2 a he
  · exact (edges_symm (edges_of_cross (r := r) hv hu)).2 a he
  · exact (h rfl).elim

theorem uniform (h : i.side = j.side) (he : hammingDist (i.lab a) (t.lab a) = p) :
    hammingDist (j.lab a) (t.lab a) = p := by
  have hx : i.side ≠ t.side := fun e => same i t a e he
  apply diff j t a (h ▸ hx)
  intro et; exact same i j a h (et.symm ▸ he)

variable {R : Type} [CommRing R]
open scoped Classical

def live (r : Key k hp) (z : Axis p k) : Prop := ∃ i : Pt r, i.lab z.1 = z.2

def mask (r : Key k hp) : Module.End R (Outer p k R) where
  toFun x z := if live r z then x z else 0
  map_add' x y := by funext z; by_cases h : live r z <;> simp [h]
  map_smul' c x := by funext z; by_cases h : live r z <;> simp [h]

theorem mask_apply (x : Outer p k R) (z : Axis p k) : mask r x z = if live r z then x z else 0 := rfl

@[simp] theorem mask_idem (r : Key k hp) (x : Outer p k R) : mask r (mask r x) = mask r x := by
  funext z; by_cases h : live r z <;> simp [mask_apply,h]

@[simp] theorem mask_mark (i : Pt r) : mask r (mark i.lab : Outer p k R) = mark i.lab := by
  funext z; by_cases he : z.2 = i.lab z.1
  · simp [mask_apply,show live r z from ⟨i,he.symm⟩]
  · simp [mask_apply,mark,he]

theorem weight_mask (h : i.side = j.side) (x : Outer p k R) :
    weight i.lab (mask r x) = weight j.lab (mask r x) := by
  simp only [weight,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases ht : live r (b,u)
  · obtain ⟨q,hq⟩ := ht; change q.lab b = u at hq; subst u
    simp only [show (hammingDist (i.lab b) (q.lab b) = p) = (hammingDist (j.lab b) (q.lab b) = p) from
      propext ⟨uniform i j q b h,uniform j i q b h.symm⟩]
  · simp [mask_apply,ht]
end
#print axioms weight_mask
#print axioms mask_mark
end AdaptiveTape.AstraPivot.Pt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

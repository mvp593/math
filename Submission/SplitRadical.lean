import Submission.RadicalRow
import Submission.OAI.Geometry.UnitDistances.GenericCurves

namespace GridRefinement
open UnitDistanceGrid
open OAI.PlanarUnitDistances.Radicals
open OAI.UnitDistances.DifferentialSystem

universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F] [CharZero F]

/-- Square classes are computed in the split-coordinate function field. The
unknown normalized velocities can live in the larger ambient field. -/
theorem split_radical_row_four (f : K →+* F) (I : F) (hI : I^2 = -1)
    (z w : K) (a b da db t : Fin 4 → K)
    (l : Fin 4 → F) (hl : ∀ j, l j ≠ 0)
    (hdist : ∀ j, (f z-f (a j))*(f w-f (b j)) = 2-l j-(l j)⁻¹)
    (hind : SquareIndependent
      (List.ofFn (fun j : Fin 4 => ((z-a j)*(w-b j))*((z-a j)*(w-b j)-4))))
    (H : F × F) (A : F)
    (he : ∀ j, SysEq (euclidean I (f z) (f w)) (euclidean I (f (a j)) (f (b j))) H
      (euclidean I (f (da j)) (f (db j))) ((l j)⁻¹-l j) A (f (t j)))
    (hne : ∀ j, A-f (t j) ≠ 0) : False := by
  let d : Fin 4 → K := fun j => ((z-a j)*(w-b j))*((z-a j)*(w-b j)-4)
  have hind' : SquareIndependent [d 0,d 1,d 2,d 3] := by
    simpa [List.ofFn_succ, Fin.succ, d] using hind
  have hb0 : w-b 0 ≠ 0 := by
    intro h
    have h0 := hind'.get_ne_zero (0 : Fin 4)
    simp only [List.get_eq_getElem] at h0
    apply h0
    simp [d, h]
  apply radical_system_impossible f d (fun j => w-b j) (fun j => z-a j)
    (fun j => (w-b j)*da j+(z-a j)*db j) t hind'
    (fun j => (l j)⁻¹-l j) (fun j => ?_) hb0 (split I H).1 (split I H).2 A
    (fun j => ?_) (fun j => sub_ne_zero.mp (hne j))
  · simpa only [d, map_mul, map_sub, map_ofNat] using edge_radicand (hl j) (hdist j)
  · have hn : I ≠ 0 := by intro hh; simp [hh] at hI
    have hh := he j
    unfold SysEq at hh
    rw [split_dot I hI, split_sub, split_sub] at hh
    simp only [split_euclidean hn, Prod.fst_sub, Prod.snd_sub] at hh
    simp only [map_add, map_mul, map_sub]
    linear_combination hh

end GridRefinement

import Submission.DifferentialGrid
import Submission.OAI.Geometry.UnitDistances.Radicals

namespace GridRefinement
open UnitDistanceGrid
open OAI.PlanarUnitDistances.Radicals

universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]

def mapPoint (f : K →+* F) (p : K × K) : F × F := (f p.1, f p.2)

/-- The four-anchor contradiction in the coefficient field of a surviving
point. Square independence here is proved by the private valuations, not
assumed of the normalized data or of the ambient algebraically closed field. -/
theorem radical_row_four (f : K →+* F) (p : K × K) (r U : Fin 4 → K × K)
    (t d : Fin 4 → K) (R : Fin 4 → F) (H : F × F) (A : F)
    (hind : SquareIndependent [d 0, d 1, d 2, d 3])
    (hR : ∀ j, R j ^ 2 = f (d j))
    (hrank : let a : Fin 4 → K := fun j => 2*(p-r j).1
             let b : Fin 4 → K := fun j => 2*(p-r j).2
             a 0*b 1-b 0*a 1 ≠ 0 ∨ a 0*b 2-b 0*a 2 ≠ 0 ∨ a 1*b 2-b 1*a 2 ≠ 0)
    (he : ∀ j, SysEq (mapPoint f p) (mapPoint f (r j)) H (mapPoint f (U j)) (R j) A (f (t j)))
    (hn : A-f (t 3) ≠ 0) : False := by
  apply hn
  apply sub_eq_zero.mpr
  apply planar_radical_forces_scalar f d (fun j => 2*(p-r j).1)
    (fun j => 2*(p-r j).2) (fun j => 2*dot (p-r j) (U j)) t hind R hR hrank H.1 H.2 A
  intro j
  have h := (sysEq_iff_linear _ _ _ _ _ _ _).mp (he j)
  simp only [mapPoint, dot, Prod.fst_sub, Prod.snd_sub, map_mul, map_add, map_sub,
    map_ofNat] at h ⊢
  linear_combination h

/-- The common-line system uses only one velocity component and the log
velocity. The third radical is unused by the first two equations. -/
theorem radical_row_three (f : K →+* F) (p v : K × K) (r U : Fin 3 → K × K)
    (s t d : Fin 3 → K) (R : Fin 3 → F) (H : F × F) (A : F)
    (hind : SquareIndependent [d 0, d 1, d 2])
    (hR : ∀ j, R j ^ 2 = f (d j)) (h0 : s 0 ≠ 0)
    (hline : ∀ j, p-r j = s j • v)
    (he : ∀ j, SysEq (mapPoint f p) (mapPoint f (r j)) H (mapPoint f (U j)) (R j) A (f (t j)))
    (hn : A-f (t 2) ≠ 0) : False := by
  apply hn
  apply sub_eq_zero.mpr
  apply line_radical_forces_scalar f d (fun j => 2*s j)
    (fun j => 2*dot (p-r j) (U j)) t hind R hR (mul_ne_zero (by norm_num) h0)
    (dot (mapPoint f v) H) A
  intro j
  have h := (sysEq_iff_linear _ _ _ _ _ _ _).mp (he j)
  have hline1 : p.1-(r j).1 = s j * v.1 := congrArg Prod.fst (hline j)
  have hline2 : p.2-(r j).2 = s j * v.2 := congrArg Prod.snd (hline j)
  simp only [mapPoint, dot, Prod.fst_sub, Prod.snd_sub, map_mul, map_add, map_sub, map_ofNat]
  simp only [mapPoint, dot, Prod.fst_sub, Prod.snd_sub] at h
  rw [← map_sub, ← map_sub] at h ⊢
  rw [hline1, hline2, map_mul, map_mul] at h ⊢
  linear_combination h

end GridRefinement

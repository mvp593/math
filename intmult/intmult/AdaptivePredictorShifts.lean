/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic

/-! Low-degree coefficient vectors index the compact predictor shifts. -/

namespace AdaptiveTape

open Polynomial

variable {F : Type*} [Field F] {m v : ℕ}

/-- Projection of a degree-<`v` polynomial at each of the `m` shift nodes. -/
def predictorShift (project : F →+ ZMod 2) (node : Fin m → F) (c : Fin v → F) :
    Fin m → ZMod 2 :=
  fun j => project (∑ i : Fin v, c i * node j ^ i.val)

private theorem eval_coeffFin_eq (p : F[X]) (hv : p.degree < v) (x : F) :
    (∑ i : Fin v, p.coeff i * x ^ i.val) = p.eval x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i) v]
  by_cases hp : p = 0
  · simp [hp]
  · exact (eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp).2 hv) x).symm

/-- Every assignment to at most `v` selected nodes occurs as a projection of
a coefficient vector. Lagrange interpolation gives all lifts at once. -/
theorem predictorShift_restrict_surjective (project : F →+ ZMod 2)
    (hproject : Function.Surjective project) (node : Fin m → F)
    (hnode : Function.Injective node) (s : Finset (Fin m)) (hs : s.card ≤ v) :
    Function.Surjective (fun c : Fin v → F => fun j : s => predictorShift project node c j) := by
  classical
  intro y
  let lift (j : Fin m) : F :=
    if h : j ∈ s then (hproject (y ⟨j, h⟩)).choose else 0
  let p := Lagrange.interpolate s node lift
  have hd : p.degree < v :=
    (Lagrange.degree_interpolate_lt (s := s) (v := node) (r := lift) hnode.injOn).trans_le
      (by exact_mod_cast hs)
  refine ⟨fun i => p.coeff i, ?_⟩
  funext j
  change project (∑ i : Fin v, p.coeff i * node j ^ i.val) = y j
  rw [eval_coeffFin_eq p hd, Lagrange.eval_interpolate_at_node (r := lift) hnode.injOn j.property]
  rw [show lift j = (hproject (y j)).choose by simp [lift, j.property]]
  exact (hproject (y j)).choose_spec

/-- Restriction to any set of at most `v` nodes has fibers of equal size.
The translation respects the indexing vectors, including repeated shifts. -/
theorem predictorShift_restrict_fiberEquiv (project : F →+ ZMod 2)
    (hproject : Function.Surjective project) (node : Fin m → F)
    (hnode : Function.Injective node) (s : Finset (Fin m)) (hs : s.card ≤ v)
    (y z : s → ZMod 2) :
    Nonempty ({c : Fin v → F // ∀ j : s, predictorShift project node c j = y j} ≃
      {c : Fin v → F // ∀ j : s, predictorShift project node c j = z j}) := by
  obtain ⟨d, hd⟩ := predictorShift_restrict_surjective project hproject node hnode s hs (z - y)
  have add (a b : Fin v → F) (j : Fin m) :
      predictorShift project node (a + b) j =
        predictorShift project node a j + predictorShift project node b j := by
    simp only [predictorShift, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
  have sub (a b : Fin v → F) (j : Fin m) :
      predictorShift project node (a - b) j =
        predictorShift project node a j - predictorShift project node b j := by
    simp only [predictorShift, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, map_sub]
  have hit (j : s) : predictorShift project node d j = z j - y j := congrFun hd j
  refine ⟨{
    toFun := fun c => ⟨c.val + d, fun j => ?_⟩
    invFun := fun c => ⟨c.val - d, fun j => ?_⟩
    left_inv := fun c => Subtype.ext (add_sub_cancel_right c.val d)
    right_inv := fun c => Subtype.ext (sub_add_cancel c.val d) }⟩
  · rw [add, c.property j, hit j]
    abel
  · rw [sub, c.property j, hit j]
    abel

/-- Summing a function of the selected coordinates over the compact shift
indices is the full cube sum on those coordinates times one common
multiplicity. The same multiplicity works for every summand. -/
theorem predictorShift_restrict_sum [Fintype F] (project : F →+ ZMod 2)
    (hproject : Function.Surjective project) (node : Fin m → F)
    (hnode : Function.Injective node) (s : Finset (Fin m)) (hs : s.card ≤ v) :
    ∃ u : ℕ, Fintype.card F ^ v = 2 ^ s.card * u ∧
      ∀ {M : Type*} [AddCommMonoid M] (f : (s → ZMod 2) → M),
        (∑ c : Fin v → F, f (fun j : s => predictorShift project node c j)) =
          u • ∑ y : s → ZMod 2, f y := by
  classical
  let r (c : Fin v → F) (j : s) := predictorShift project node c j
  let Fiber (y : s → ZMod 2) := {c : Fin v → F // r c = y}
  have equate (y : s → ZMod 2) : Nonempty (Fiber y ≃ Fiber 0) := by
    obtain ⟨e⟩ := predictorShift_restrict_fiberEquiv project hproject node hnode s hs y 0
    have fiber (z : s → ZMod 2) :
        Fiber z ≃ {c : Fin v → F // ∀ j : s, predictorShift project node c j = z j} :=
      Equiv.subtypeEquivRight (fun _ => ⟨congrFun, funext⟩)
    exact ⟨(fiber y).trans (e.trans (fiber 0).symm)⟩
  let e := (Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight fun y => (equate y).some).trans (Equiv.sigmaEquivProd _ _))
  have efst (c : Fin v → F) : (e c).1 = r c := rfl
  refine ⟨Fintype.card (Fiber 0), ?_, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card,
      Fintype.card_coe] using Fintype.card_congr e
  · intro M _ f
    calc
      (∑ c, f (r c)) = ∑ p : (s → ZMod 2) × Fiber 0, f p.1 :=
        Fintype.sum_equiv e _ _ (fun c => congrArg f (efst c).symm)
      _ = _ := by rw [Fintype.sum_prod_type]; simp [Finset.sum_nsmul]

private theorem cube_restrict_sum (s : Finset (Fin m)) :
    ∃ w : ℕ, 2 ^ m = 2 ^ s.card * w ∧
      ∀ (f : (s → ZMod 2) → ℤ),
        (∑ z : Fin m → ZMod 2, f (fun j : s => z j)) = w • ∑ y : s → ZMod 2, f y := by
  classical
  let C := {j : Fin m // j ∉ s}
  let e : (Fin m → ZMod 2) ≃ (s → ZMod 2) × (C → ZMod 2) :=
    (Equiv.arrowCongr (Equiv.sumCompl (· ∈ s)).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have efst (z : Fin m → ZMod 2) (j : s) : (e z).1 j = z j := rfl
  refine ⟨Fintype.card (C → ZMod 2), ?_, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card,
      Fintype.card_coe] using Fintype.card_congr e
  · intro f
    calc
      (∑ z : Fin m → ZMod 2, f (fun j : s => z j)) =
          ∑ p : (s → ZMod 2) × (C → ZMod 2), f p.1 :=
        Fintype.sum_equiv e _ _ (fun z => congrArg f (funext (efst z)).symm)
      _ = _ := by rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]

/-- All moments through degree `v` of the sum of coordinate contributions
agree with the full binary cube after normalization. The contributions can
include a different fixed sign translation at each coordinate. -/
theorem predictorShift_sum_pow [Fintype F] (project : F →+ ZMod 2)
    (hproject : Function.Surjective project) (node : Fin m → F)
    (hnode : Function.Injective node) (h : Fin m → ZMod 2 → ℤ) (d : ℕ) (hd : d ≤ v) :
    (2 : ℤ) ^ m * (∑ c : Fin v → F, (∑ j, h j (predictorShift project node c j)) ^ d) =
      (Fintype.card F : ℤ) ^ v * (∑ z : Fin m → ZMod 2, (∑ j, h j (z j)) ^ d) := by
  classical
  have expand (x : Fin m → ℤ) :
      (∑ j, x j) ^ d = ∑ g : Fin d → Fin m, ∏ i, x (g i) := by
    simpa using (Finset.sum_pow' (Finset.univ : Finset (Fin m)) x d)
  simp_rw [expand]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin v → F))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin m → ZMod 2))), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  let s := Finset.univ.image g
  have hs : s.card ≤ v := (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin d)).card ≤ d)).trans hd
  let p (y : s → ZMod 2) := ∏ i, h (g i) (y ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
  obtain ⟨u, hu, hsu⟩ := predictorShift_restrict_sum project hproject node hnode s hs
  obtain ⟨w, hw, hsw⟩ := cube_restrict_sum s
  have hu' : (Fintype.card F : ℤ) ^ v = (2 : ℤ) ^ s.card * u := by exact_mod_cast hu
  have hw' : (2 : ℤ) ^ m = (2 : ℤ) ^ s.card * w := by exact_mod_cast hw
  change (2 : ℤ) ^ m * (∑ c : Fin v → F, p (fun j : s => predictorShift project node c j)) =
    (Fintype.card F : ℤ) ^ v * (∑ z : Fin m → ZMod 2, p (fun j : s => z j))
  rw [hsu p, hsw p, hu', hw', nsmul_eq_mul, nsmul_eq_mul]
  ring

end AdaptiveTape

#print axioms AdaptiveTape.predictorShift_restrict_surjective
#print axioms AdaptiveTape.predictorShift_restrict_fiberEquiv
#print axioms AdaptiveTape.predictorShift_restrict_sum
#print axioms AdaptiveTape.predictorShift_sum_pow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.Polynomial

@[expose] public section

open Finset Polynomial
open scoped BigOperators

namespace CatalanMeasure

noncomputable section

def rowAtomMatrixRing {R : Type*} [CommRing R] {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (W : Fin J → Fin n → R)
    (f : Fin n → Option (Fin J)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r k => (f r).elim (A r k) (fun a => W a k)

def rowSelectedAtomMatrixRing {R : Type*} [CommRing R] {n J : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (U : Fin n → Fin J → R)
    (W : Fin J → Fin n → R) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r k => if r ∈ S then ∑ a, U r a * W a k else A r k

/-- Fixed-support Cauchy–Binet identity over any commutative ring. -/
theorem det_rowSelectedAtomMatrixRing_eq_sum_support {R : Type*} [CommRing R]
    {n J : ℕ} (A : Matrix (Fin n) (Fin n) R) (U : Fin n → Fin J → R)
    (W : Fin J → Fin n → R) (S : Finset (Fin n)) :
    (rowSelectedAtomMatrixRing A U W S).det =
      ∑ f : Fin n → Option (Fin J),
        if (Finset.univ.filter (fun r : Fin n => (f r).isSome) : Finset (Fin n)) = S then
          (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrixRing A W f).det else 0 := by
  classical
  let w : Fin n → Option (Fin J) → R := fun r o =>
    if r ∈ S then o.elim 0 (fun a => U r a) else o.elim 1 (fun _ => 0)
  let V : Fin n → Option (Fin J) → (Fin n → R) := fun r o k =>
    o.elim (A r k) (fun a => W a k)
  have hcol : rowSelectedAtomMatrixRing A U W S =
      fun k => ∑ o : Option (Fin J), w k o • V k o := by
    funext k j
    by_cases hk : k ∈ S
    · simp [rowSelectedAtomMatrixRing, w, V, hk, Fintype.sum_option, Pi.smul_apply,
        smul_eq_mul, mul_sum]
    · simp [rowSelectedAtomMatrixRing, w, V, hk, Fintype.sum_option, Pi.smul_apply,
        smul_eq_mul]
  rw [hcol]
  change Matrix.detRowAlternating (fun k => ∑ o : Option (Fin J), w k o • V k o) = _
  have hms := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun k o => w k o • V k o)
  rw [AlternatingMap.coe_multilinearMap] at hms
  rw [hms]
  apply sum_congr rfl
  intro f hf
  have hsm := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_smul_univ
    (fun k => w k (f k)) (fun k => V k (f k))
  rw [AlternatingMap.coe_multilinearMap] at hsm
  rw [hsm, smul_eq_mul]
  let S_f : Finset (Fin n) := Finset.univ.filter (fun r => (f r).isSome)
  by_cases hfs : S_f = S
  · rw [if_pos hfs]
    have hw : (∏ r, w r (f r)) = ∏ r, (f r).elim 1 (fun a => U r a) := by
      apply Finset.prod_congr rfl
      intro r hr
      by_cases hrs : r ∈ S
      · have hsome : (f r).isSome := by
          have : r ∈ S_f := by simp [S_f, hfs, hrs]
          simpa [S_f] using this
        cases hf' : f r with
        | none => simp [hf'] at hsome
        | some a => simp [w, hrs, hf']
      · have hnone : f r = none := by
          cases hf' : f r with
          | none => rfl
          | some a =>
            have : r ∈ S_f := by simp [S_f, hf']
            have : r ∈ S := by simpa [hfs] using this
            exact (hrs this).elim
        simp [w, hrs, hnone]
    have hmat : (Matrix.of fun r k => V r (f r) k) = rowAtomMatrixRing A W f := by
      ext r k
      rfl
    have hdetmat : Matrix.detRowAlternating (fun k => V k (f k)) =
        (rowAtomMatrixRing A W f).det := by
      change (Matrix.of fun r k => V r (f r) k).det = _
      rw [hmat]
    rw [hw, hdetmat]
  · rw [if_neg hfs]
    have hmis : ∃ r : Fin n, (r ∈ S) ≠ (f r).isSome := by
      by_contra h
      push_neg at h
      apply hfs
      ext r
      simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [h r]
    obtain ⟨r, hr⟩ := hmis
    have hwzero : w r (f r) = 0 := by
      by_cases hrs : r ∈ S
      · have hnone : f r = none := by
          have hnot : ¬(f r).isSome := by
            intro hs
            exact hr (by simp [hrs, hs])
          cases hf' : f r with
          | none => rfl
          | some a => simp [hf'] at hnot
        simp [w, hrs, hnone]
      · have hsome : ∃ a, f r = some a := by
          have hs : (f r).isSome := by
            by_contra hnone
            exact hr (by simp [hrs, hnone])
          cases hf' : f r with
          | none => simp [hf'] at hs
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a, ha⟩ := hsome
        simp [w, hrs, ha]
    have hprod : (∏ k, w k (f k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      exact hwzero
    simp [hprod]

/-- Degree-`m` coefficient expansion for a row-wise rank-`J` perturbation over any
commutative coefficient ring. The support cardinality records the perturbation degree. -/
theorem coeff_det_add_atoms_poly_rows_order_ring {R : Type*} [CommRing R]
    {n J : ℕ} (A : Matrix (Fin n) (Fin n) R) (U : Fin n → Fin J → R)
    (W : Fin J → Fin n → R) (m : ℕ) :
    ((Matrix.of fun r k => Polynomial.C (A r k) +
      Polynomial.X * Polynomial.C (∑ a, U r a * W a k)).det).coeff m =
      ∑ f : Fin n → Option (Fin J),
        if (Finset.univ.filter (fun r : Fin n => (f r).isSome)).card = m then
          (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrixRing A W f).det else 0 := by
  classical
  let supp (f : Fin n → Option (Fin J)) : Finset (Fin n) :=
    Finset.univ.filter fun r => (f r).isSome
  let pw (r : Fin n) (o : Option (Fin J)) : R[X] :=
    o.elim 1 (fun a => X * C (U r a))
  let V (r : Fin n) (o : Option (Fin J)) : Fin n → R[X] :=
    fun k => o.elim (C (A r k)) (fun a => C (W a k))
  have hcol : (Matrix.of fun r k => C (A r k) +
      X * C (∑ a, U r a * W a k)) =
      fun r => ∑ o : Option (Fin J), pw r o • V r o := by
    funext r k
    simp only [Matrix.of_apply, pw, V, Fintype.sum_option, Option.elim,
      Pi.smul_apply, smul_eq_mul, one_mul, one_smul, map_sum, map_mul]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    change X * (C (U r a) * C (W a k)) = (X * C (U r a)) * C (W a k)
    ring
  have hdet : (Matrix.of fun r k => C (A r k) +
      X * C (∑ a, U r a * W a k)).det =
      ∑ f : Fin n → Option (Fin J),
        (∏ r, pw r (f r)) * C ((rowAtomMatrixRing A W f).det) := by
    rw [hcol]
    change Matrix.detRowAlternating (fun r => ∑ o : Option (Fin J), pw r o • V r o) = _
    have hms := (Matrix.detRowAlternating (R := R[X]) (n := Fin n)).toMultilinearMap.map_sum
      (fun r o => pw r o • V r o)
    rw [AlternatingMap.coe_multilinearMap] at hms
    rw [hms]
    apply sum_congr rfl
    intro f hf
    have hsm := (Matrix.detRowAlternating (R := R[X]) (n := Fin n)).toMultilinearMap.map_smul_univ
      (fun r => pw r (f r)) (fun r => V r (f r))
    rw [AlternatingMap.coe_multilinearMap] at hsm
    rw [hsm, smul_eq_mul]
    congr 1
    change (Matrix.of fun r k => V r (f r) k).det = C (rowAtomMatrixRing A W f).det
    have hmat : (Matrix.of fun r k => V r (f r) k) =
        C.mapMatrix (rowAtomMatrixRing A W f) := by
      ext r k
      cases hf' : f r <;> simp [V, rowAtomMatrixRing, hf']
    rw [hmat]
    exact (RingHom.map_det (C : R →+* R[X]) (rowAtomMatrixRing A W f)).symm
  rw [hdet, finsetSum_coeff]
  apply sum_congr rfl
  intro f hf
  have hprod : (∏ r, pw r (f r)) =
      X ^ (supp f).card * C (∏ r, (f r).elim 1 (fun a => U r a)) := by
    calc
      _ = ∏ r, (if r ∈ supp f then X else 1) *
          C ((f r).elim 1 (fun a => U r a)) := by
        apply Finset.prod_congr rfl
        intro r hr
        cases hfr : f r <;> simp [pw, supp, hfr]
      _ = (∏ r, if r ∈ supp f then X else 1) *
          ∏ r, C ((f r).elim 1 (fun a => U r a)) := Finset.prod_mul_distrib
      _ = X ^ (supp f).card * C (∏ r, (f r).elim 1 (fun a => U r a)) := by
        rw [Finset.prod_ite_mem_eq]
        simp [map_prod, supp]
  rw [hprod, mul_assoc, ← map_mul]
  have hcoeff (c : R) (k : ℕ) : (X ^ k * C c : R[X]).coeff m =
      if k = m then c else 0 := by
    rw [coeff_X_pow_mul']
    by_cases hkm : k = m
    · simp [hkm]
    · by_cases hle : k ≤ m
      · have hpos : m - k ≠ 0 := by omega
        simp [hkm, hle, coeff_C, hpos]
      · simp [hkm, hle]
  simpa [supp] using hcoeff
    ((∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrixRing A W f).det)
    (supp f).card

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

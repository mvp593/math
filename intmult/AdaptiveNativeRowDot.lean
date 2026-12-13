/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativePolyMul

namespace AdaptiveTape.NativePoly

open Polynomial
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice

/-- Zip of two `List.ofFn` tally lists, mapped by product of lengths. -/
theorem zip_ofFn_tally_map_length_mul {n : ℕ} (a b : Fin n → ℕ) :
    ((List.ofFn (fun j => tally (a j))).zip
        (List.ofFn (fun j => tally (b j)))).map
      (fun pr => pr.1.length * pr.2.length) =
    List.ofFn (fun j => a j * b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [List.zip_cons_cons, List.map_cons, tally_length]
    rw [ih (a := fun j => a j.succ) (b := fun j => b j.succ)]

/-- The tally dot product over the first `i+1` coefficients is the tally
of the `i`-th coefficient of the polynomial product. -/
theorem dot_coeff {p : ℕ} (hp : p.Prime) (f g : (ZMod p)[X]) (i : ℕ) :
    polyTally (tally p,
      List.ofFn (fun j : Fin (i + 1) => tally (f.coeff j.val).val),
      List.ofFn (fun j : Fin (i + 1) => tally (g.coeff (i - j.val)).val)) =
    tally ((f * g).coeff i).val := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  apply tally_eq_of_length
  rw [polyTally_length _ _ _ (by simp), tally_length, tally_length]
  have hzip :
      ((List.ofFn (fun j : Fin (i + 1) => tally (f.coeff j.val).val)).zip
        (List.ofFn (fun j : Fin (i + 1) => tally (g.coeff (i - j.val)).val))).map
        (fun pr => pr.1.length * pr.2.length) =
      List.ofFn (fun j : Fin (i + 1) => (f.coeff j.val).val * (g.coeff (i - j.val)).val) :=
    zip_ofFn_tally_map_length_mul _ _
  rw [hzip]
  have hsum : (List.ofFn (fun j : Fin (i + 1) =>
        (f.coeff j.val).val * (g.coeff (i - j.val)).val)).sum =
      ∑ k ∈ Finset.range (i + 1), (f.coeff k).val * (g.coeff (i - k)).val := by
    rw [Fin.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range
      (fun k => (f.coeff k).val * (g.coeff (i - k)).val) (i + 1)
  rw [hsum]
  have hcoeff : (f * g).coeff i =
      ∑ k ∈ Finset.range (i + 1), f.coeff k * g.coeff (i - k) := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b) i]
  have hcast :
      ((∑ k ∈ Finset.range (i + 1), (f.coeff k).val * (g.coeff (i - k)).val : ℕ) :
        ZMod p) =
      ∑ k ∈ Finset.range (i + 1), f.coeff k * g.coeff (i - k) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hval : ((f * g).coeff i).val =
      (∑ k ∈ Finset.range (i + 1), (f.coeff k).val * (g.coeff (i - k)).val) % p := by
    rw [hcoeff, ← hcast, ZMod.val_natCast]
  rw [hval]

#print axioms dot_coeff

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

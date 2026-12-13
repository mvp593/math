/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Free

open Module

/-! Native good nodes in `K = GaloisField p ell`, where `ell = Nat.clog p R`.

This is the scalar field prescribed in §3 of
`03-native-predictor-repair.md`: `ell` is the least positive integer with
`R ≤ p ^ ell`, hence also `p ^ ell ≤ p * R`.  Nodes are the first `R`
coefficient tuples, read in the chosen basis of `K` over `ZMod p`; they are
injective because distinct tuples have distinct basis expansions. -/

namespace AdaptiveTape.NativeGood

variable {p R : ℕ} [Fact p.Prime]

theorem prime_one_lt : 1 < p := (Fact.out : p.Prime).one_lt

theorem prime_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem prime_neZero : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩

/-- `ell_N = Nat.clog p R` is positive for `R ≥ 2`. -/
theorem clog_pos_of_ge_two (hR : 2 ≤ R) : 0 < Nat.clog p R :=
  Nat.clog_pos prime_one_lt hR

/-- The two-sided size estimate `R ≤ p ^ clog p R ≤ p * R`. -/
theorem pow_clog_bounds (hR : 2 ≤ R) :
    R ≤ p ^ Nat.clog p R ∧ p ^ Nat.clog p R ≤ p * R := by
  refine ⟨Nat.le_pow_clog prime_one_lt R, ?_⟩
  have hpos : 0 < Nat.clog p R := clog_pos_of_ge_two hR
  have hlt : p ^ (Nat.clog p R).pred < R :=
    Nat.pow_pred_clog_lt_self prime_one_lt hR
  have hsucc : Nat.clog p R = (Nat.clog p R).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hpos).symm
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog p R = k + 1 := ⟨(Nat.clog p R).pred, hsucc⟩
  calc
    p ^ Nat.clog p R = p ^ k * p := by rw [hk, pow_succ]
    _ ≤ R * p := Nat.mul_le_mul_right p (by rw [hk] at hlt; simpa using hlt.le)
    _ = p * R := mul_comm _ _

/-- A chosen basis of `GaloisField p (Nat.clog p R)` over `ZMod p`. -/
noncomputable def goodBasis (hR : 2 ≤ R) :
    Basis (Fin (Nat.clog p R)) (ZMod p) (GaloisField p (Nat.clog p R)) :=
  Module.finBasisOfFinrankEq (ZMod p) (GaloisField p (Nat.clog p R))
    (GaloisField.finrank p (n := Nat.clog p R) (clog_pos_of_ge_two hR).ne')

/-- Coefficient tuples in the chosen basis are exactly the field elements. -/
noncomputable def coeffEquiv (hR : 2 ≤ R) :
    (Fin (Nat.clog p R) → ZMod p) ≃ GaloisField p (Nat.clog p R) :=
  (goodBasis hR).equivFun.symm.toEquiv

theorem coeffEquiv_apply (hR : 2 ≤ R) (c : Fin (Nat.clog p R) → ZMod p) :
    coeffEquiv hR c = ∑ j, c j • goodBasis hR j := by
  simp [coeffEquiv, Module.Basis.equivFun_symm_apply]

/-- Number coefficient tuples as elements of `Fin (p ^ ell)` (mixed radix). -/
noncomputable def tupleEquivFinPow (ell : ℕ) :
    (Fin ell → ZMod p) ≃ Fin (p ^ ell) :=
  (Equiv.piCongrRight fun _ =>
    Fintype.equivFinOfCardEq (α := ZMod p) (ZMod.card p)).trans
    finFunctionFinEquiv

/-- Enumerate the whole field by basis-coefficient tuples. -/
noncomputable def fieldEquivFinPow (_hR : 2 ≤ R) :
    GaloisField p (Nat.clog p R) ≃ Fin (p ^ Nat.clog p R) :=
  (coeffEquiv _hR).symm.trans (tupleEquivFinPow (Nat.clog p R))

/-- The cardinality of the extension field is `p ^ ell`. -/
theorem galoisField_card (hR : 2 ≤ R) :
    Nat.card (GaloisField p (Nat.clog p R)) = p ^ Nat.clog p R :=
  GaloisField.card p (Nat.clog p R) (clog_pos_of_ge_two hR).ne'

/-- The coefficient tuple attached to the `i`-th good node: the `i`-th tuple
in mixed-radix order, for `i < R ≤ p ^ ell`. -/
noncomputable def goodCoeff (_hR : 2 ≤ R) :
    Fin R → (Fin (Nat.clog p R) → ZMod p) :=
  fun i => (tupleEquivFinPow (p := p) (Nat.clog p R)).symm
    (Fin.castLE (Nat.le_pow_clog prime_one_lt R) i)

/-- The `i`-th good node: its coefficient tuple read in the chosen basis. -/
noncomputable def goodNode (hR : 2 ≤ R) :
    Fin R → GaloisField p (Nat.clog p R) :=
  fun i => coeffEquiv (p := p) hR (goodCoeff (p := p) hR i)

theorem goodCoeff_injective (hR : 2 ≤ R) :
    Function.Injective (goodCoeff (p := p) hR) := by
  intro a b hab
  apply Fin.ext
  have h := congrArg (tupleEquivFinPow (p := p) (Nat.clog p R)) hab
  simp only [goodCoeff, Equiv.apply_symm_apply] at h
  have hv := congrArg Fin.val h
  simpa using hv

theorem goodNode_injective (hR : 2 ≤ R) :
    Function.Injective (goodNode (p := p) hR) :=
  (coeffEquiv (p := p) hR).injective.comp (goodCoeff_injective (p := p) hR)

theorem goodNode_eq_sum (hR : 2 ≤ R) (i : Fin R) :
    goodNode (p := p) hR i = ∑ j, goodCoeff (p := p) hR i j • goodBasis (p := p) hR j := by
  simp [goodNode, coeffEquiv_apply]

theorem coeffEquiv_bijective (hR : 2 ≤ R) :
    Function.Bijective (coeffEquiv (p := p) hR) :=
  (coeffEquiv (p := p) hR).bijective

/-- Main statement: for prime `p` and `R ≥ 2`, with `ell = Nat.clog p R`, the
field `GaloisField p ell` has `p ^ ell` elements, `R ≤ p ^ ell ≤ p * R`, and
the first `R` coefficient tuples (in a chosen `ZMod p`-basis) give `R`
distinct good nodes in the field. -/
theorem nativeGoodNodes (hR : 2 ≤ R) :
    let ell := Nat.clog p R
    let B := goodBasis (p := p) hR
    let coeff := goodCoeff (p := p) hR
    let node := goodNode (p := p) hR
    Nat.card (GaloisField p ell) = p ^ ell ∧
      R ≤ p ^ ell ∧
      p ^ ell ≤ p * R ∧
      Function.Injective coeff ∧
      Function.Injective node ∧
      Function.Bijective (coeffEquiv (p := p) hR) ∧
      (∀ i, node i = ∑ j, coeff i j • B j) := by
  intro ell B coeff node
  exact ⟨galoisField_card (p := p) hR,
    (pow_clog_bounds (p := p) hR).1, (pow_clog_bounds (p := p) hR).2,
    goodCoeff_injective (p := p) hR, goodNode_injective (p := p) hR,
    coeffEquiv_bijective (p := p) hR, fun i => goodNode_eq_sum (p := p) hR i⟩

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeGoodNodes
#print axioms AdaptiveTape.NativeGood.galoisField_card
#print axioms AdaptiveTape.NativeGood.pow_clog_bounds
#print axioms AdaptiveTape.NativeGood.goodNode_injective
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

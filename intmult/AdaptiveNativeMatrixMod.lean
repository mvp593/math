/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! Ties actual `cyclotomicCoord` phase entries to polynomial reduction:
for `q = cyclotomicRoot h p` in `AdjoinRoot (cyclotomic h (ZMod p))`,
the `j`-th power-basis coordinate of `q ^ i` is the `X ^ j`
coefficient of `X ^ i %ₘ cyclotomic h (ZMod p)`.
(Chapters 03–04: phase entries are read off in this power basis.)
No downstream or WalshVisit imports. -/

namespace AdaptiveTape.NativeMatrix

open Polynomial
open AdaptiveTape.NativeCycle

variable {p h : ℕ} [Fact p.Prime]

/-- Main identity, proved directly via the `AdjoinRoot.powerBasis'`
power basis (the basis underlying `cyclotomicCoord`): the `j`-th
`cyclotomicCoord` coordinate of `q ^ i` equals the coefficient of
`X ^ j` in `X ^ i %ₘ cyclotomic h (ZMod p)`. -/
theorem cyclotomicCoord_pow_apply_coeff (hp : 0 < h) (i : ℕ)
    (j : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ i) j =
      ((X : (ZMod p)[X]) ^ i %ₘ (cyclotomic h (ZMod p))).coeff (j : ℕ) := by
  have hroot : (cyclotomicRoot h p) ^ i =
      AdjoinRoot.mk (cyclotomic h (ZMod p)) ((X : (ZMod p)[X]) ^ i) := by
    show (AdjoinRoot.root (cyclotomic h (ZMod p))) ^ i = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
  have hkey : cyclotomicCoord hp ((cyclotomicRoot h p) ^ i) j =
      (AdjoinRoot.modByMonicHom (cyclotomic.monic h (ZMod p))
        (AdjoinRoot.mk (cyclotomic h (ZMod p)) ((X : (ZMod p)[X]) ^ i))).coeff
        (j : ℕ) := by
    rw [hroot]
    simp only [cyclotomicCoord, cyclotomicBasis, Module.Basis.equivFun_apply,
      Module.Basis.repr_reindex_apply]
    exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun _ _ _
  rw [hkey, AdjoinRoot.modByMonicHom_mk]

/-- The identity agrees with the upstream power-basis lemma
`cyclotomicCoord_root_pow_nat_apply` from `AdaptiveNativeCycleCoord`. -/
theorem cyclotomicCoord_pow_apply_coeff_of_upstream (hp : 0 < h) (i : ℕ)
    (j : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ i) j =
      ((X : (ZMod p)[X]) ^ i %ₘ (cyclotomic h (ZMod p))).coeff (j : ℕ) :=
  cyclotomicCoord_root_pow_nat_apply hp i j

/-- Function form: the full coordinate vector of `q ^ i` is the list of
coefficients of the reduced polynomial `X ^ i %ₘ cyclotomic h (ZMod p)`. -/
theorem cyclotomicCoord_pow_eq_coeff_fun (hp : 0 < h) (i : ℕ) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ i) =
      fun j : Fin h.totient =>
        ((X : (ZMod p)[X]) ^ i %ₘ (cyclotomic h (ZMod p))).coeff (j : ℕ) := by
  funext j
  exact cyclotomicCoord_pow_apply_coeff hp i j

/-- Phase-entry form used by phase matrices: for a shift `a` and basis
index `k`, the `j`-th coordinate of `q ^ (a + k)` is the coefficient of
`X ^ j` in `X ^ (a + k) %ₘ cyclotomic h (ZMod p)`. -/
theorem cyclotomicCoord_pow_add_apply_coeff (hp : 0 < h) (a : ℕ)
    (k j : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ (a + (k : ℕ))) j =
      ((X : (ZMod p)[X]) ^ (a + (k : ℕ)) %ₘ
        (cyclotomic h (ZMod p))).coeff (j : ℕ) :=
  cyclotomicCoord_pow_apply_coeff hp (a + (k : ℕ)) j

#print axioms cyclotomicCoord_pow_apply_coeff
#print axioms cyclotomicCoord_pow_apply_coeff_of_upstream
#print axioms cyclotomicCoord_pow_eq_coeff_fun
#print axioms cyclotomicCoord_pow_add_apply_coeff

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-! Explicit power-basis coordinates on `A = AdjoinRoot (cyclotomic h (ZMod p))`. -/

namespace AdaptiveTape.NativeCycle

open Polynomial

noncomputable section Coord

variable {p h : ℕ} [Fact p.Prime]

/-- The root `q` in the cyclotomic quotient over `ZMod p`. -/
abbrev cyclotomicRoot (h : ℕ) (p : ℕ) [Fact p.Prime] :
    AdjoinRoot (cyclotomic h (ZMod p)) :=
  AdjoinRoot.root (cyclotomic h (ZMod p))

/-- Power basis indexed by `Fin h.totient`. -/
noncomputable def cyclotomicBasis (h p : ℕ) [Fact p.Prime] :
    Module.Basis (Fin h.totient) (ZMod p) (AdjoinRoot (cyclotomic h (ZMod p))) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic h (ZMod p))).basis.reindex
    (finCongr (natDegree_cyclotomic h (ZMod p)))

/-- The `i`-th power-basis vector is `q^i`. -/
theorem cyclotomicBasis_apply (h p : ℕ) [Fact p.Prime] (i : Fin h.totient) :
    cyclotomicBasis h p i = (cyclotomicRoot h p) ^ (i : ℕ) := by
  have h1 : cyclotomicBasis h p i =
      (AdjoinRoot.powerBasis' (cyclotomic.monic h (ZMod p))).gen ^
        (((finCongr (natDegree_cyclotomic h (ZMod p))).symm i) : ℕ) := by
    unfold cyclotomicBasis
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  rw [h1, AdjoinRoot.powerBasis'_gen]
  simp [cyclotomicRoot]

/-- Explicit `ZMod p`-linear coordinate equivalence via the power basis. -/
noncomputable def cyclotomicCoord (_hp : 0 < h) :
    AdjoinRoot (cyclotomic h (ZMod p)) ≃ₗ[ZMod p] (Fin h.totient → ZMod p) :=
  (cyclotomicBasis h p).equivFun

/-- `q^i` (`i < φ(h)`) has coordinates `Pi.single i 1`. -/
theorem cyclotomicCoord_root_pow (hp : 0 < h) (i : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ (i : ℕ)) = Pi.single i 1 := by
  funext j
  rw [← cyclotomicBasis_apply h p i]
  simp [cyclotomicCoord, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Entrywise form. -/
theorem cyclotomicCoord_root_pow_apply (hp : 0 < h) (i j : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ (i : ℕ)) j = if j = i then 1 else 0 := by
  rw [cyclotomicCoord_root_pow hp i]
  simp [Pi.single_apply]

/-- Inverse on unit coordinates. -/
theorem cyclotomicCoord_symm_single (hp : 0 < h) (i : Fin h.totient) :
    (cyclotomicCoord hp).symm (Pi.single i 1) = (cyclotomicRoot h p) ^ (i : ℕ) := by
  rw [← cyclotomicCoord_root_pow hp i]
  simp

/-- Arbitrary power: coordinates are coefficients of `X^n %ₘ cyclotomic h (ZMod p)`. -/
theorem cyclotomicCoord_root_pow_nat_apply (hp : 0 < h) (n : ℕ) (j : Fin h.totient) :
    cyclotomicCoord hp ((cyclotomicRoot h p) ^ n) j =
      ((X : (ZMod p)[X]) ^ n %ₘ (cyclotomic h (ZMod p))).coeff (j : ℕ) := by
  have hroot : (cyclotomicRoot h p) ^ n =
      AdjoinRoot.mk (cyclotomic h (ZMod p)) ((X : (ZMod p)[X]) ^ n) := by
    show (AdjoinRoot.root (cyclotomic h (ZMod p))) ^ n = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
  have hkey : cyclotomicCoord hp ((cyclotomicRoot h p) ^ n) j =
      (AdjoinRoot.modByMonicHom (cyclotomic.monic h (ZMod p))
        (AdjoinRoot.mk (cyclotomic h (ZMod p)) ((X : (ZMod p)[X]) ^ n))).coeff (j : ℕ) := by
    rw [hroot]
    simp only [cyclotomicCoord, cyclotomicBasis, Module.Basis.equivFun_apply,
      Module.Basis.repr_reindex_apply]
    exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun _ _ _
  rw [hkey, AdjoinRoot.modByMonicHom_mk]

/-- Existence form. -/
theorem cyclotomicCoord_exists (hp : 0 < h) :
    Nonempty (AdjoinRoot (cyclotomic h (ZMod p)) ≃ₗ[ZMod p]
      (Fin h.totient → ZMod p)) :=
  ⟨cyclotomicCoord hp⟩

end Coord

#print axioms cyclotomicCoord_root_pow
#print axioms cyclotomicCoord_root_pow_nat_apply
#print axioms cyclotomicCoord_exists

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

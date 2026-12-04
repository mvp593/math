/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticHilbertClassFieldReciprocity
import ClassFieldTheory.AlgebraicNumberTheory.Completion.ExtensionIndex
import ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
import ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.IdealToCompletion
import ClassFieldTheory.AlgebraicNumberTheory.SUnit.GaloisAction
import ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Core
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticUnramifiedPrimeArtin
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldOverOriginalBase
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorFrobenius
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldMaximalSubextension
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldPrimeSplitting
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldUnramifiedMaximality
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldMaximalSubextension
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldOverOriginalBase
import ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealDecompositionLaw
import ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertSplitting
import ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
import ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.NormalClosure
import ClassFieldTheory.AlgebraicNumberTheory.SUnit.Herbrand
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Frobenius
import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnramifiedFrobenius
import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeSplitsCompletely
import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsBigHilbertClassField
import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsSmallHilbertClassField
import ClassFieldTheory.AlgebraicNumberTheory.NumberField.MathlibUnramifiedInterface

set_option autoImplicit false

/-!
# Frobenius and Hilbert class fields implementation

This module supplies the implementation proofs for the compact public
statements in `ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields`.

The prime element exposed below is the arithmetic-normalized prime Artin
element.  Its residue action identifies it with Mathlib's arithmetic
Frobenius at every unramified finite prime.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

open NumberField IsDedekindDomain
open LocalFieldTheory
open scoped ValuativeRel

section PrimeArtin

open scoped Pointwise
open AlgebraicNumberTheory.Valuations

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- Convert Mathlib's ideal-theoretic unramifiedness of a base prime into the
chosen-completion formulation used by the current Artin implementation. -/
private theorem chosenFinitePlaceIsUnramified_of_isUnramifiedIn
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    _root_.ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := K) (L := L) v w
  have hW : W.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  exact hunram W.asIdeal inferInstance hW

/-- The arithmetic-normalized prime Artin element is the inverse of the
geometric-normalized prime Artin element.  This fixes the relation between the
two reciprocity conventions. -/
theorem arithmeticPrimeArtin_eq_inverse
    (v : HeightOneSpectrum (𝓞 K)) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
      (GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin
          (K := K) (L := L) v)⁻¹ :=
  GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_inv
    (K := K) (L := L) v

/-- The arithmetic prime Artin element preserves the chosen prime above the
base prime.  This is the decomposition-group part of its Frobenius property;
the residue-field congruence is a separate comparison. -/
theorem arithmeticPrimeArtin_stabilizes_chosenPrime
    (v : HeightOneSpectrum (𝓞 K)) :
    let w := chosenFinitePlaceExtension (L := L) v
    let W := finitePlaceExtensionCentre (K := K) (L := L) v w
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      MulAction.stabilizer (L ≃ₐ[K] L) W.asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let σ := GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
    (K := K) (L := L) v
  have hgeo :
      GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin
          (K := K) (L := L) v ∈
        finitePlaceDecompositionGroup (K := K) (L := L) v := by
    rw [GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin_eq_chosenFinitePlaceArtin]
    rw [← GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_range]
    exact ⟨FiniteIdeleGroup.chosenLocalOrderSection v 1, rfl⟩
  have hσ : σ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v := by
    change GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      finitePlaceDecompositionGroup (K := K) (L := L) v
    rw [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_inv]
    exact Subgroup.inv_mem _ hgeo
  have hσinv : σ⁻¹ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v :=
    Subgroup.inv_mem _ hσ
  have hw :
      absoluteValueExtensionConjugate
          (HeightOneSpectrum.adicAbv K v) w σ⁻¹ = w :=
    (mem_finitePlaceDecompositionGroup_iff v σ⁻¹).mp hσinv
  have hW : finitePlaceEquiv K L σ W = W := by
    have hcentre := finitePlaceExtensionCentre_conjugate
      (K := K) (L := L) v w σ⁻¹
    rw [hw] at hcentre
    simpa only [inv_inv] using hcentre.symm
  have hIdeal := congrArg HeightOneSpectrum.asIdeal hW
  have hIdeal' :
      W.asIdeal.map
          (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv = W.asIdeal := by
    simpa only [finitePlaceEquiv_asIdeal] using hIdeal
  change σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) W.asIdeal
  rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_def]
  exact hIdeal'

/-- In an abelian extension, the arithmetic prime Artin element preserves
every prime above the base prime, not only the chosen one. -/
theorem arithmeticPrimeArtin_stabilizes_prime
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := by
  let W := finitePlaceExtensionCentre (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)
  have hWover : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver (K := K) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  obtain ⟨τ, hτ⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq
      (𝓞 K) (𝓞 L) (L ≃ₐ[K] L)
      W.asIdeal w.asIdeal (hWover.over.symm.trans hw.over)
  have hW := arithmeticPrimeArtin_stabilizes_chosenPrime
    (K := K) (L := L) v
  rw [MulAction.mem_stabilizer_iff] at hW ⊢
  rw [hτ]
  calc
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v • (τ • W.asIdeal) =
        τ • (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v • W.asIdeal) := by
      simp only [← mul_smul]
      exact congrArg (fun γ : L ≃ₐ[K] L => γ • W.asIdeal)
        (IsMulCommutative.is_comm.comm
          (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) v) τ)
    _ = τ • W.asIdeal := by rw [hW]

/-- At an ideal-theoretically unramified finite prime, the order of the
arithmetic-normalized prime Artin element is the common inertia degree of the
prime ideals above the base prime. -/
theorem orderOf_arithmeticPrimeArtin_eq_inertiaDegree
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    orderOf
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  calc
    orderOf
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
        _root_.finitePlaceLocalDegree (K := K) (L := L) v :=
      GlobalClassFieldTheory.GlobalClassFields.orderOf_arithmeticFinitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
          (K := K) (L := L) v hunram)
    _ = Ideal.inertiaDegIn v.asIdeal (𝓞 L) :=
      GlobalClassFieldTheory.IdealClassFieldTheory.finitePlaceLocalDegree_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
          (K := K) (L := L) v hunram)

/-- At an ideal-theoretically unramified finite prime, the arithmetic-normalized prime
Artin element is trivial exactly when the finite place actually splits
completely. -/
theorem arithmeticPrimeArtin_eq_one_iff_splitsCompletely
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v :=
  GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (K := K) (L := L) v
    (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
      (K := K) (L := L) v hunram)

end PrimeArtin

section ArithmeticFrobenius

open scoped Pointwise

/-- Mathlib's arithmetic Frobenius has order equal to the residue degree
at an unramified prime.  The proof compares its residue action with the
finite-field Frobenius and uses the decomposition-group cardinality. -/
theorem orderOf_arithmeticFrobeniusAt_eq_inertiaDegree
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    orderOf (arithmeticFrobeniusAt (K := K) w) =
      w.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let P : Ideal (𝓞 K) := v.asIdeal
  let Q : Ideal (𝓞 L) := w.asIdeal
  let G := L ≃ₐ[K] L
  let g : G := arithmeticFrobeniusAt (K := K) w
  let : Q.LiesOver P := hw
  let : Algebra.IsUnramifiedAt (𝓞 K) Q := hunram
  let : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  let : Finite ((𝓞 K) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Finite ((𝓞 L) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  have hF : IsArithFrobAt (𝓞 K) g Q := by
    change IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) G Q) Q
    exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  let gs : MulAction.stabilizer G Q := ⟨g, hF.mem_stabilizer⟩
  have hImage :
      Ideal.Quotient.stabilizerHom Q P G gs =
        FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hF.mk_apply y
    have hQP : Q.under (𝓞 K) = P := hw.over.symm
    rw [hQP, Nat.card_eq_fintype_card] at h
    exact h
  have hImageOrder :
      orderOf (Ideal.Quotient.stabilizerHom Q P G gs) =
        Q.inertiaDeg (𝓞 K) := by
    rw [hImage, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm
  have hCard : Nat.card (MulAction.stabilizer G Q) =
      Q.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (G := G) P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg P Q G,
      Ideal.ramificationIdx_eq_one Q (𝓞 K), one_mul]
  have hUpper : orderOf gs ∣ Q.inertiaDeg (𝓞 K) := by
    rw [← hCard]
    exact orderOf_dvd_natCard gs
  have hLower : Q.inertiaDeg (𝓞 K) ∣ orderOf gs := by
    rw [← hImageOrder]
    exact orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) gs
  change orderOf g = Q.inertiaDeg (𝓞 K)
  exact (Subgroup.orderOf_coe gs).trans (Nat.dvd_antisymm hUpper hLower)

end ArithmeticFrobenius

/-- In an abelian extension, Mathlib's chosen arithmetic Frobenius is
independent of the prime above a fixed base prime.  Mathlib chooses
conjugate lifts, and conjugacy is equality in the abelian Galois group. -/
theorem arithmeticFrobeniusAt_eq_of_liesOver
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w w' : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hw' : w'.asIdeal.LiesOver v.asIdeal) :
    arithmeticFrobeniusAt (K := K) w =
      arithmeticFrobeniusAt (K := K) w' := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp
    (isConj_arithFrobAt (𝓞 K) (L ≃ₐ[K] L)
      w.asIdeal w'.asIdeal (hw.over.symm.trans hw'.over))
  calc
    arithmeticFrobeniusAt (K := K) w =
        τ * arithmeticFrobeniusAt (K := K) w * τ⁻¹ := by
      rw [IsMulCommutative.is_comm.comm τ
        (arithmeticFrobeniusAt (K := K) w), mul_assoc,
        mul_inv_cancel, mul_one]
    _ = arithmeticFrobeniusAt (K := K) w' := hτ

/-- At an unramified finite prime, the arithmetic-normalized prime Artin
element is Mathlib's arithmetic Frobenius, independently of the chosen prime
above the base prime. -/
theorem arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v =
      arithmeticFrobeniusAt (K := K) w := by
  classical
  let w₀ := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w₀
  let P : Ideal (𝓞 K) := v.asIdeal
  let Q : Ideal (𝓞 L) := W.asIdeal
  let G := L ≃ₐ[K] L
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let : Algebra C E :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinLocalizedAlgebra v w₀
  have hW : Q.LiesOver P :=
    finitePlaceExtensionCentre_liesOver (K := K) (L := L) v w₀
  let : Q.LiesOver P := hW
  let : w.asIdeal.LiesOver P := hw
  let : Finite G := IsGaloisGroup.finite G K L
  let : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  have hEw : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff).mpr hunram
  have hEQ : Q.ramificationIdx (𝓞 K) =
      w.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_eq_of_isGaloisGroup P Q w.asIdeal G
  have hunramQ : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    (Ideal.ramificationIdx_eq_one_iff).mp (hEQ.trans hEw)
  have hChosen : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v :=
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v hunramQ
  let : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension C E := hChosen
  let vK := HeightOneSpectrum.adicAbv K v
  let eD : HilbertRamification.absoluteValueDecompositionGroup K w₀.1 ≃*
      (E ≃ₐ[C] E) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK (RayClass.adicAbv_isNontrivial v) w₀
  let f : E ≃ₐ[C] E := arithmeticFrobeniusOfUnramifiedValuation C E
  let δ : HilbertRamification.absoluteValueDecompositionGroup K w₀.1 :=
    eD.symm f
  have heDδ : eD δ = f := eD.apply_symm_apply f
  have hδ : (δ : G) =
      GlobalClassFieldTheory.GlobalClassFields.chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hChosen := by
    change (eD.symm f : G) =
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w₀ f
    rfl
  let e : (𝓞 L ⧸ Q) ≃+* 𝓀[E] :=
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
  have hCard : Nat.card 𝓀[C] =
      Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    rw [finitePlaceCompletion_residueField_card (K := K) v,
      hW.over.symm]
  have hResidue (x : 𝓞 L) :
      Ideal.Quotient.mk Q
          (NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x) =
        (Ideal.Quotient.mk Q x) ^
          Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    apply e.injective
    calc
      e (Ideal.Quotient.mk Q
          (NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x)) =
          LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
            (eD δ) (e (Ideal.Quotient.mk Q x)) :=
        chosenFinitePlaceLocalizedResidueEquiv_equivariant
          (K := K) (L := L) v δ x
      _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
            f (e (Ideal.Quotient.mk Q x)) := by
        simp only [heDδ]
      _ = (e (Ideal.Quotient.mk Q x)) ^ Nat.card 𝓀[C] :=
        galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
          C E (e (Ideal.Quotient.mk Q x))
      _ = e ((Ideal.Quotient.mk Q x) ^
            Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) := by
        exact (congrArg
          (fun n : ℕ => (e (Ideal.Quotient.mk Q x)) ^ n) hCard).trans
          (map_pow e (Ideal.Quotient.mk Q x) _).symm
  have hArith : IsArithFrobAt (𝓞 K) (δ : G) Q := by
    intro x
    change NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x -
        x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q
    rw [← Ideal.Quotient.eq, map_pow]
    exact hResidue x
  have hMath : IsArithFrobAt (𝓞 K)
      (arithmeticFrobeniusAt (K := K) W) Q := by
    change IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) G Q) Q
    exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  have hInertiaCard : Nat.card (Q.inertia G) = 1 := by
    calc
      Nat.card (Q.inertia G) = P.ramificationIdxIn (𝓞 L) :=
        Ideal.card_inertia_eq_ramificationIdxIn (G := G) P Q
      _ = Q.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdxIn_eq_ramificationIdx P Q G
      _ = 1 := hEQ.trans hEw
  have hInertiaBot : Q.inertia G = ⊥ :=
    (Subgroup.eq_bot_iff_card (Q.inertia G)).mpr hInertiaCard
  have hDiff : (δ : G) * (arithmeticFrobeniusAt (K := K) W)⁻¹ ∈
      Q.inertia G := hArith.mul_inv_mem_inertia hMath
  have hDiffEq : (δ : G) * (arithmeticFrobeniusAt (K := K) W)⁻¹ = 1 := by
    simpa only [hInertiaBot, Subgroup.mem_bot] using hDiff
  have hδEq : (δ : G) = arithmeticFrobeniusAt (K := K) W :=
    mul_inv_eq_one.mp hDiffEq
  calc
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v =
        GlobalClassFieldTheory.GlobalClassFields.chosenFinitePlaceArithmeticFrobenius
          (K := K) (L := L) v hChosen :=
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hChosen
    _ = (δ : G) := hδ.symm
    _ = arithmeticFrobeniusAt (K := K) W := hδEq
    _ = arithmeticFrobeniusAt (K := K) w :=
      arithmeticFrobeniusAt_eq_of_liesOver
        (K := K) (L := L) v W w hW hw

/-- Ideal-theoretic complete splitting at every prime above a finite place
agrees with the decomposition-group definition used by the existing library. -/
theorem finitePrimeSplitsCompletely_iff_original
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K L v ↔
      _root_.FinitePlaceSplitsCompletely (K := K) (L := L) v := by
  let : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let := _root_.finitePlaceMulAction K L
  have hlocal (W : HeightOneSpectrum (𝓞 L))
      (hW : W.asIdeal.LiesOver v.asIdeal) :
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) =
        W.asIdeal.ramificationIdx (𝓞 K) *
          W.asIdeal.inertiaDeg (𝓞 K) := by
    let : W.asIdeal.LiesOver v.asIdeal := hW
    calc
      _ = _root_.finiteLogPlaceLocalDegree K L W :=
        _root_.finitePlace_stabilizer_card_eq_localDegree K L W
      _ = v.asIdeal.ramificationIdxIn (𝓞 L) *
          v.asIdeal.inertiaDegIn (𝓞 L) := by
        unfold _root_.finiteLogPlaceLocalDegree
        rw [hW.over.symm]
      _ = _ := by
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal W.asIdeal (L ≃ₐ[K] L),
          Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal W.asIdeal (L ≃ₐ[K] L)]
  constructor
  · intro h
    let w := _root_.chosenFinitePlaceExtension (L := L) v
    let W := _root_.finitePlaceExtensionCentre (K := K) (L := L) v w
    have hW : W.asIdeal.LiesOver v.asIdeal :=
      _root_.finitePlaceExtensionCentre_liesOver (K := K) (L := L) v w
    have hb := h W hW
    have hCard : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) = 1 := by
      rw [hlocal W hW, hb.1, hb.2]
    have hBot : MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr hCard
    have hBelow : _root_.finitePlaceBelow (K := K) W = v :=
      _root_.finitePlaceBelow_finitePlaceExtensionCentre (K := K) (L := L) v w
    exact (_root_.finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v W hBelow).mpr hBot
  · intro h W hW
    have hBelow : _root_.finitePlaceBelow (K := K) W = v := by
      apply HeightOneSpectrum.ext
      exact hW.over.symm
    have hBot := (_root_.finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v W hBelow).mp h
    have hCard : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) = 1 :=
      (Subgroup.eq_bot_iff_card _).mp hBot
    rw [hlocal W hW] at hCard
    have he : W.asIdeal.ramificationIdx (𝓞 K) ∣ 1 :=
      ⟨W.asIdeal.inertiaDeg (𝓞 K), hCard.symm⟩
    have hf : W.asIdeal.inertiaDeg (𝓞 K) ∣ 1 :=
      ⟨W.asIdeal.ramificationIdx (𝓞 K), by
        simpa only [mul_comm] using hCard.symm⟩
    exact ⟨Nat.dvd_one.mp he, Nat.dvd_one.mp hf⟩

end ClassFieldTheory.GlobalClassFieldComparison

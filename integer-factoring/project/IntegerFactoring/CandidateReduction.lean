/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateBinaryIrreducible
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

namespace IntegerFactoring

open Polynomial

/-- The executable CRT produces the same canonical representative as
Mathlib's CRT, which is used in the rank theorem's field constructor. -/
theorem combineCandidateResidues_eq_chineseRemainder {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hco : n.Coprime m) (a b : Nat)
    (slots : List Bool) (hslots : m < 2 ^ slots.length) :
    combineCandidateResidues n m a b slots = (Nat.chineseRemainder hco a b).val := by
  obtain ⟨hleft, hright⟩ := combineCandidateResidues_divisibilities (a := a) (b := b)
    hn hm hco.gcd_eq_one slots hslots
  have hx := (combineCandidateResidues_bounds (a := a) (b := b)
    hn hm hco.gcd_eq_one slots hslots).1
  have hmod := Nat.chineseRemainder_modEq_unique hco
    (Nat.modEq_iff_dvd.mpr hleft).symm (Nat.modEq_iff_dvd.mpr hright).symm
  exact hmod.eq_of_lt_of_lt hx (Nat.chineseRemainder_lt_mul hco a b hn.ne' hm.ne')

/-- Either Bézout calculation selects the same nonnegative correction,
even when their integer coefficients differ. -/
theorem candidateCorrection_eq_gcdA {step n : Nat} (hco : step.Coprime n)
    (slots : List Bool) (hslots : n < 2 ^ slots.length) (y : Int) :
    (((binaryBezout step n slots).1 * y) % Int.ofNat n).toNat =
      ((Nat.gcdA step n * y) % Int.ofNat n).toNat := by
  let u := (binaryBezout step n slots).1
  let v := (binaryBezout step n slots).2
  let a := Nat.gcdA step n
  let b := Nat.gcdB step n
  have hu : (1 : Int) = Int.ofNat step * u + Int.ofNat n * v := by
    have he := binaryBezout_spec step n slots hslots
    rw [hco.gcd_eq_one] at he
    exact he
  have ha : (1 : Int) = Int.ofNat step * a + Int.ofNat n * b := by
    have he := Nat.gcd_eq_gcd_ab step n
    rw [hco.gcd_eq_one] at he
    exact he
  have hdiv : Int.ofNat n ∣ a - u := by
    refine ⟨a * v - u * b, ?_⟩
    calc
      a - u = a * (Int.ofNat step * u + Int.ofNat n * v) -
          u * (Int.ofNat step * a + Int.ofNat n * b) := by simp only [← hu, ← ha, mul_one]
      _ = Int.ofNat n * (a * v - u * b) := by ring
  have hmod : u ≡ a [ZMOD Int.ofNat n] := Int.modEq_iff_dvd.mpr hdiv
  exact congrArg Int.toNat (hmod.mul (Int.ModEq.refl y)).eq

/-- Interpret a coefficient list in increasing degree order. -/
noncomputable def polynomialOfCoefficients {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: cs => C a + X * polynomialOfCoefficients cs

theorem polynomialOfCoefficients_coeff {R : Type*} [Semiring R] (cs : List R) (j : Nat) :
    (polynomialOfCoefficients cs).coeff j = cs[j]?.getD 0 := by
  induction cs generalizing j with
  | nil => simp [polynomialOfCoefficients]
  | cons c cs ih =>
    cases j with
    | zero => simp [polynomialOfCoefficients]
    | succ j =>
      rw [polynomialOfCoefficients, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero j), zero_add, coeff_X_mul]
      exact ih j

theorem polynomialOfCoefficients_eval (cs : List Int) (x : Int) :
    (polynomialOfCoefficients cs).eval x = polynomialValue x cs := by
  induction cs with
  | nil => simp [polynomialOfCoefficients, polynomialValue]
  | cons c cs ih =>
    change (C c + X * polynomialOfCoefficients cs).eval x = c + x * polynomialValue x cs
    rw [eval_add, eval_C, eval_mul, eval_X, ih]

/-- A primitive polynomial inherits irreducibility from any reduction
that preserves its degree. -/
private theorem primitive_irreducible_of_reduction {K : Type*} [Field K] (φ : Int →+* K)
    {f : Polynomial Int} (hp : f.IsPrimitive) (hi : Irreducible (f.map φ))
    (hd : (f.map φ).natDegree = f.natDegree) : Irreducible f := by
  refine ⟨fun hu => hi.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro a b hprod
  have hmap : f.map φ = a.map φ * b.map φ := by rw [hprod, Polynomial.map_mul]
  have ha : a.map φ ≠ 0 := fun ha => hi.ne_zero (by rw [hmap, ha, zero_mul])
  have hb : b.map φ ≠ 0 := fun hb => hi.ne_zero (by rw [hmap, hb, mul_zero])
  have hnonzero (c : Polynomial Int) (hc : c.map φ ≠ 0) : c ≠ 0 := fun hz => hc (by simp [hz])
  have hsum := congrArg natDegree hmap
  rw [hd, natDegree_mul ha hb] at hsum
  have hsum' := congrArg natDegree hprod
  rw [natDegree_mul (hnonzero a ha) (hnonzero b hb)] at hsum'
  have haDeg : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have hbDeg : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  have hunit (c : Polynomial Int) (hc : c ∣ f) (hz : c.natDegree = 0) : IsUnit c := by
    have he := eq_C_of_natDegree_eq_zero hz
    rw [he] at hc ⊢
    exact isUnit_C.mpr (hp _ hc)
  rcases hi.isUnit_or_isUnit hmap with hu | hu
  · have hz := natDegree_eq_zero_of_isUnit hu
    exact Or.inl (hunit a (hprod ▸ dvd_mul_right a b) (by omega))
  · have hz := natDegree_eq_zero_of_isUnit hu
    exact Or.inr (hunit b (hprod ▸ dvd_mul_left b a) (by omega))

/-- The coefficient content is a unit over the rationals. Removing it lets
Gauss's lemma transfer irreducibility from a degree-preserving reduction. -/
theorem rational_irreducible_of_binaryReduction {f : Polynomial Int}
    (hi : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (hd : (f.map (Int.castRingHom (ZMod 2))).natDegree = f.natDegree) :
    Irreducible (f.map (Int.castRingHom Rat)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcontent (R : Type) [CommRing R] :
      f.map (Int.castRingHom R) = C (f.content : R) * f.primPart.map (Int.castRingHom R) := by
    calc
      _ = (C f.content * f.primPart).map (Int.castRingHom R) :=
        congrArg (Polynomial.map (Int.castRingHom R)) f.eq_C_content_mul_primPart
      _ = _ := by rw [Polynomial.map_mul, map_C]; rfl
  have h2 : (f.content : ZMod 2) ≠ 0 := by
    intro hz
    exact hi.ne_zero (by rw [hcontent, hz, map_zero, zero_mul])
  have hz : f.content ≠ 0 := fun h => h2 (by simp [h])
  have hq : (f.content : Rat) ≠ 0 := by exact_mod_cast hz
  have h2Unit : IsUnit (f.content : ZMod 2) := h2.isUnit
  have hredIrred : Irreducible (f.primPart.map (Int.castRingHom (ZMod 2))) :=
    (irreducible_isUnit_mul (isUnit_C.mpr h2Unit)).mp (hcontent (ZMod 2) ▸ hi)
  have hredDegree : (f.primPart.map (Int.castRingHom (ZMod 2))).natDegree = f.primPart.natDegree := by
    rw [f.natDegree_primPart, ← hd, hcontent (ZMod 2), natDegree_C_mul h2]
  rw [hcontent Rat, irreducible_isUnit_mul (isUnit_C.mpr hq.isUnit)]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp
    (primitive_irreducible_of_reduction _ f.isPrimitive_primPart hredIrred hredDegree)

/-- Each corrected and perturbed polynomial has degree `degree` and reduces
to the same binary polynomial selected before CRT rounding. -/
theorem candidatePolynomialsFromResidues_binaryReduction
    {n base degree gridScale primorial target leading mask : Nat} {slots : List Bool}
    (hd : 3 ≤ degree) (hp : 0 < primorial / 2) (hq : 0 < target) (hP : 2 * (primorial / 2) = primorial)
    (hcop : (2 : Nat).gcd (primorial / 2) = 1) (hcoq : primorial.gcd target = 1)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length)
    (hlead : (leading : ZMod 2) = 1) (left right : List Int) (p : Perturbation) (second : Bool) :
    let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
    let f := polynomialOfCoefficients (if second then out.2 else out.1)
    f.natDegree = degree ∧ f.map (Int.castRingHom (ZMod 2)) = binaryPolynomial degree mask := by
  let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
  let cs := if second then out.2 else out.1
  let f := polynomialOfCoefficients cs
  change f.natDegree = degree ∧ f.map (Int.castRingHom (ZMod 2)) = _
  obtain ⟨hlen, hleading⟩ := candidatePolynomialsFromResidues_shape (n := n) (base := base) (gridScale := gridScale)
    (primorial := primorial) (target := target) (leading := leading) (mask := mask) hd slots left right p second
  change cs.length = degree + 1 at hlen
  change cs[degree]? = _ at hleading
  have hreduce : f.map (Int.castRingHom (ZMod 2)) = binaryPolynomial degree mask := by
    ext j
    rw [coeff_map, polynomialOfCoefficients_coeff]
    change (cs[j]?.getD 0 : ZMod 2) = _
    rcases lt_trichotomy j degree with hj | rfl | hj
    · have hc := (candidatePolynomialsFromResidues_coefficient_classes (n := n) (base := base)
        (gridScale := gridScale) (leading := leading) (mask := mask) hp hq hP hcop hcoq hs₁ hs₂ hj
        left right p second).1
      change (2 : Int) ∣ cs[j]?.getD 0 - Int.ofNat (binaryCoefficient mask j) at hc
      rw [binaryPolynomial_coeff_lt _ hj]
      simpa only [Int.cast_natCast, Int.ofNat_eq_natCast] using
        ((ZMod.intCast_eq_intCast_iff_dvd_sub (Int.ofNat (binaryCoefficient mask j)) (cs[j]?.getD 0) 2).mpr hc).symm
    · have hmon := (binaryPolynomial_monic j mask).coeff_natDegree
      rw [binaryPolynomial_natDegree] at hmon
      simpa [hleading, Int.ofNat_eq_natCast, hlead] using hmon.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [binaryPolynomial_natDegree]),
        List.getElem?_eq_none (show cs.length ≤ j by omega)]
      simp
  have habove : f.natDegree ≤ degree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [polynomialOfCoefficients_coeff, List.getElem?_eq_none (show cs.length ≤ j by omega)]
    rfl
  have hbelow : degree ≤ f.natDegree := by
    rw [← binaryPolynomial_natDegree degree mask, ← hreduce]
    exact natDegree_map_le
  exact ⟨Nat.le_antisymm habove hbelow, hreduce⟩

theorem candidatePolynomialsFromResidues_targetReduction
    {n base degree gridScale primorial target leading mask : Nat} {slots : List Bool}
    (hd : 3 ≤ degree) (hp : 0 < primorial / 2) (hq : 0 < target) (hP : 2 * (primorial / 2) = primorial)
    (hcop : (2 : Nat).gcd (primorial / 2) = 1) (hcoq : primorial.gcd target = 1)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length)
    (left right : List Int) (p : Perturbation) (second : Bool)
    (hlen : (if second then right else left).length = degree + 1)
    (hlead : (if second then right else left)[degree]? = some (Int.ofNat leading)) :
    let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
    let φ := Int.castRingHom (ZMod target)
    (polynomialOfCoefficients (if second then out.2 else out.1)).map φ =
      (polynomialOfCoefficients (if second then right else left)).map φ := by
  let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
  let cs := if second then out.2 else out.1
  let ls := if second then right else left
  obtain ⟨hout, houtLead⟩ := candidatePolynomialsFromResidues_shape (n := n) (base := base) (gridScale := gridScale)
    (primorial := primorial) (target := target) (leading := leading) (mask := mask) hd slots left right p second
  change cs.length = degree + 1 at hout
  change cs[degree]? = _ at houtLead
  change ls.length = degree + 1 at hlen
  change ls[degree]? = _ at hlead
  ext j
  simp only [coeff_map, polynomialOfCoefficients_coeff]
  change (cs[j]?.getD 0 : ZMod target) = (ls[j]?.getD 0 : ZMod target)
  rcases lt_trichotomy j degree with hj | rfl | hj
  · have hc := (candidatePolynomialsFromResidues_coefficient_classes (n := n) (base := base)
      (gridScale := gridScale) (leading := leading) (mask := mask) hp hq hP hcop hcoq hs₁ hs₂ hj
      left right p second).2.2
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (ls[j]?.getD 0) (cs[j]?.getD 0) target).mpr hc).symm
  · rw [houtLead, hlead]
  · rw [List.getElem?_eq_none (show cs.length ≤ j by omega),
      List.getElem?_eq_none (show ls.length ≤ j by omega)]

theorem constructCandidatePolynomials_rationalFields
    {n base degree gridScale primorial target leading : Nat} {slots : List Bool}
    {p : Perturbation} {out : List Int × List Int}
    (hd : 3 ≤ degree) (hp : 0 < primorial / 2) (hq : 0 < target) (hP : 2 * (primorial / 2) = primorial)
    (hcop : (2 : Nat).gcd (primorial / 2) = 1) (hcoq : primorial.gcd target = 1)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length)
    (hlead : (leading : ZMod 2) = 1)
    (hout : constructCandidatePolynomials n base degree gridScale primorial target leading slots p = some out)
    (second : Bool) :
    let f := polynomialOfCoefficients (if second then out.2 else out.1)
    f.natDegree = degree ∧ Irreducible (f.map (Int.castRingHom Rat)) := by
  obtain ⟨mask, hm, _, hirred⟩ := candidateBinaryMask_exists_irreducible (by omega : 0 < degree)
  cases hl : candidateLocalPolynomials degree target base leading with
  | none => simp [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind] at hout
  | some pair =>
    have he : candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots
        pair.1 pair.2 p = out := by
      simpa [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind, Pure.pure] using hout
    obtain ⟨hdeg, hred⟩ := candidatePolynomialsFromResidues_binaryReduction (n := n) (base := base)
      (gridScale := gridScale) hd hp hq hP hcop hcoq hs₁ hs₂ hlead (mask := mask) pair.1 pair.2 p second
    rw [he] at hdeg hred
    exact ⟨hdeg, rational_irreducible_of_binaryReduction (hred ▸ hirred) (by
      rw [hred, binaryPolynomial_natDegree, hdeg])⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

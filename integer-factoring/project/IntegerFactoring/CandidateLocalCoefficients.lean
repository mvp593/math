/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PreliminaryCoefficients

namespace IntegerFactoring

def binaryCoefficient (mask i : Nat) : Nat := (mask.testBit i).toNat

def binaryProductCoefficient (left right i : Nat) : Nat :=
  ((List.range (i + 1)).foldr (fun j s =>
    binaryCoefficient left j * binaryCoefficient right (i - j) + s) 0) % 2

/-- Enumerate all positive-degree pairs of monic binary factors of the
desired total degree. Each mask records only coefficients below the lead. -/
def binaryFactorCandidates (degree : Nat) : List (Nat × Nat × Nat) :=
  (List.range' 1 (degree - 1)).flatMap fun k =>
    (cartesian (List.range (2 ^ k)) (List.range (2 ^ (degree - k)))).map (fun p => (k, p.1, p.2))

private theorem binaryFactorCandidates_blockLength (degree k : Nat) (hk : k ≤ degree) :
    ((cartesian (List.range (2 ^ k)) (List.range (2 ^ (degree - k)))).map
      (fun p => (k, p.1, p.2))).length = 2 ^ degree := by
  rw [List.length_map, length_cartesian, List.length_range, List.length_range, ← Nat.pow_add,
    Nat.add_sub_cancel' hk]

theorem binaryFactorCandidates_length (degree : Nat) :
    (binaryFactorCandidates degree).length = (degree - 1) * 2 ^ degree := by
  have h (ks : List Nat) (hk : ∀ k ∈ ks, k ≤ degree) :
      (ks.flatMap (fun k => (cartesian (List.range (2 ^ k)) (List.range (2 ^ (degree - k)))).map
        (fun p => (k, p.1, p.2)))).length = ks.length * 2 ^ degree := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, binaryFactorCandidates_blockLength _ _ (hk _ (.head _)),
        ih (fun j hj => hk j (List.mem_cons_of_mem _ hj)), List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [binaryFactorCandidates, h, List.length_range']
  intro k hk
  have hlt := (List.mem_range'_1.mp hk).2
  omega

theorem binaryFactorCandidates_mem {degree k a b : Nat} :
    (k, a, b) ∈ binaryFactorCandidates degree ↔
      0 < k ∧ k < degree ∧ a < 2 ^ k ∧ b < 2 ^ (degree - k) := by
  simp only [binaryFactorCandidates, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨⟨x, y⟩, hxy, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    obtain ⟨ha, hb⟩ := mem_cartesian.mp hxy
    have hj' := List.mem_range'_1.mp hj
    exact ⟨by omega, by omega, List.mem_range.mp ha, List.mem_range.mp hb⟩
  · rintro ⟨hk, hd, ha, hb⟩
    exact ⟨k, List.mem_range'_1.mpr ⟨by omega, by omega⟩,
      List.mem_map.mpr ⟨(a, b), mem_cartesian.mpr ⟨List.mem_range.mpr ha, List.mem_range.mpr hb⟩, rfl⟩⟩

def binaryFactorMatches (degree mask : Nat) (p : Nat × Nat × Nat) : Bool :=
  (List.range degree).all fun i =>
    binaryProductCoefficient (2 ^ p.1 + p.2.1) (2 ^ (degree - p.1) + p.2.2) i == binaryCoefficient mask i

def hasCandidateBinaryFactor (degree mask : Nat) : Bool :=
  (binaryFactorCandidates degree).any (binaryFactorMatches degree mask)

/-- Share one ordered factor-pair list across the mask scan. -/
def candidateBinaryMask (degree : Nat) : Option Nat :=
  let factors := binaryFactorCandidates degree
  (List.range (2 ^ degree)).find? fun mask => !(factors.any (binaryFactorMatches degree mask))

theorem candidateBinaryMask_spec {degree mask : Nat} (h : candidateBinaryMask degree = some mask) :
    mask < 2 ^ degree ∧ hasCandidateBinaryFactor degree mask = false := by
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by
    have good := List.find?_some
      (p := fun a => !(hasCandidateBinaryFactor degree a)) h
    cases hs : hasCandidateBinaryFactor degree mask <;> simp_all⟩

theorem candidateBinaryMask_exists {degree witness : Nat} (hw : witness < 2 ^ degree)
    (h : hasCandidateBinaryFactor degree witness = false) : ∃ mask, candidateBinaryMask degree = some mask := by
  cases hm : candidateBinaryMask degree with
  | none =>
    have hn := List.find?_eq_none.mp hm witness (List.mem_range.mpr hw)
    exact (hn (show (!hasCandidateBinaryFactor degree witness) = true by rw [h]; rfl)).elim
  | some mask => exact ⟨mask, rfl⟩

/-- Distinct residues for the split local polynomial, skipping the common
root. The local irreducibility argument uses the other polynomial. -/
def candidateLocalRoots (degree ell base : Nat) : List Nat :=
  ((List.range ell).filter (fun j => j != base % ell)).take degree

def candidateShiftImage (degree ell : Nat) : List Nat :=
  (List.range ell).map fun a => ((Int.ofNat (a ^ degree % ell) - Int.ofNat a) % Int.ofNat ell).toNat

def candidateMissingShift (degree ell : Nat) : Option Nat :=
  let values := candidateShiftImage degree ell
  (List.range ell).find? fun c => !values.contains c

theorem candidateMissingShift_spec {degree ell c : Nat} (h : candidateMissingShift degree ell = some c) :
    c < ell ∧ ∀ a < ell, ((Int.ofNat (a ^ degree % ell) - Int.ofNat a) % Int.ofNat ell).toNat ≠ c := by
  have hm : c ∈ List.range ell := List.mem_of_find?_eq_some h
  have hnone : c ∉ candidateShiftImage degree ell := by simpa using List.find?_some h
  refine ⟨List.mem_range.mp hm, fun a ha he => hnone ?_⟩
  exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, he⟩

def candidateShiftCoefficients (degree leading shift : Nat) : List Int :=
  (List.range (degree + 1)).map fun j =>
    if j = degree then Int.ofNat leading else if j = 0 then -Int.ofNat leading * Int.ofNat shift
    else if j = 1 then -Int.ofNat leading else 0

/-- The first local polynomial splits at the selected distinct points. The
second, for degrees at least two, uses a shift absent from the image of
`X^degree - X`. -/
def candidateLocalPolynomials (degree ell base leading : Nat) : Option (List Int × List Int) :=
  (candidateMissingShift degree ell).map fun shift =>
    let left := (linearProduct 1 ((candidateLocalRoots degree ell base).map Int.ofNat)).map (Int.ofNat leading * ·)
    (left, candidateShiftCoefficients degree leading shift)

/-- Choose the mask and complete the local CRT inputs before correction. -/
def constructCandidatePolynomials (n base degree gridScale primorial target leading : Nat)
    (slots : List Bool) (p : Perturbation) : Option (List Int × List Int) := do
  let mask ← candidateBinaryMask degree
  let (left, right) ← candidateLocalPolynomials degree target base leading
  pure (candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p)

theorem constructCandidatePolynomials_root {n base degree gridScale primorial target leading : Nat}
    {slots : List Bool} {p : Perturbation} {out : List Int × List Int} (hn : 0 < n) (hb : 0 < base)
    (hco : (primorial * target).gcd n = 1) (hslots : n < 2 ^ slots.length) (hfit : n ≤ base ^ degree)
    (h : constructCandidatePolynomials n base degree gridScale primorial target leading slots p = some out) :
    (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.1) ∧
      (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.2) := by
  cases hm : candidateBinaryMask degree with
  | none => simp [constructCandidatePolynomials, hm, Bind.bind, Option.bind] at h
  | some mask =>
    cases hl : candidateLocalPolynomials degree target base leading with
    | none => simp [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind] at h
    | some pair =>
      have he : candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots
          pair.1 pair.2 p = out := by
        simpa [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind, Pure.pure] using h
      rw [← he]
      exact candidatePolynomialsFromResidues_root hn hb hco slots hslots hfit pair.1 pair.2 p

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

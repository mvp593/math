/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import RankTransfer
import IntegerFactoring.HelmertAccuracy
import IntegerFactoring.RootAlignment
import Cogentic.GramCandidate

namespace IntegerFactoring

open Cogentic
open scoped BigOperators

private theorem normalized_eq_realValue (width : Nat) (coeffs : List Int) (z : ℝ) :
    RootLogs.normalized width coeffs z = polynomialRealValue ((width : ℝ) * z) coeffs := by
  induction coeffs with
  | nil => rfl
  | cons a cs ih =>
    change (a : ℝ) + ((width : ℝ) * z) * RootLogs.normalized width cs z =
      (a : ℝ) + ((width : ℝ) * z) * polynomialRealValue ((width : ℝ) * z) cs
    rw [ih]

private theorem upstreamBracket_scaled {degree width radiusBits : Nat} {s : Marking.Input}
    (hd : 0 < degree) (hdegree : s.degree = degree)
    (hradius : (19 * s.K₁.log2 + 19) / 20 = radiusBits)
    (side : Bool) (j : Fin degree) :
    let q := candidateInitialBracket degree width side j.val radiusBits
    let upstream := RootLogs.bracket s side (Fin.cast hdegree.symm j)
    (q.1 : ℚ) / q.2.2 = (width : ℚ) * upstream.left ∧
      (q.2.1 : ℚ) / q.2.2 = (width : ℚ) * upstream.right := by
  have hrad : (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ) = (1 / 2 : ℚ) ^ radiusBits := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  obtain ⟨_, _, hlo, hhi⟩ := candidateInitialBracket_endpoints hd width side j.val radiusBits
  constructor
  · simpa only [RootLogs.bracket, candidateCenter, hdegree, hradius, hrad, Nat.cast_mul, Nat.cast_ofNat,
      Fin.val_cast] using hlo
  · simpa only [RootLogs.bracket, candidateCenter, hdegree, hradius, hrad, Nat.cast_mul, Nat.cast_ofNat,
      Fin.val_cast] using hhi

private theorem upstreamBracketBits_eq (bits : Nat) :
    (19 * (Fixed.K₁ bits).log2 + 19) / 20 = factoringBracketBits bits := by
  have hguard : Fixed.K₁ bits = factoringGuard bits := by
    simp only [Fixed.K₁, Fixed.h, Fixed.z, upstreamDegree_eq, factoringGuard, factoringHeight, factoringLog]
  rw [hguard]
  unfold factoringGuard factoringBracketBits
  rw [Nat.log2_two_pow]
  omega

private theorem upstreamWidths_eq (bits : Nat) : Fixed.A bits = factoringWidth bits := by
  simp only [Fixed.A, Fixed.h, Fixed.z, upstreamDegree_eq, factoringWidth, factoringHeight, factoringLog]

/-- Convert upstream bracket membership and normalized vanishing into the
physical roots required by the executable precision proof. -/
theorem upstreamPhysicalRoots_in_candidateBrackets {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) (side : Bool) :
    let bits := factoringLog n
    let s := TryPair.fixedInput n target (Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2)
    let hdegree : s.degree = factoringDegree bits := upstreamDegree_eq bits
    ∀ x : Fin s.degree → ℝ,
      (∀ j, let b := RootLogs.bracket s side j
        x j ∈ Set.Icc (b.left : ℝ) (b.right : ℝ) ∧ RootLogs.normalized s.A (s.coeffs side) (x j) = 0) →
      ∀ j : Fin (factoringDegree bits),
        let r := (s.A : ℝ) * x (Fin.cast hdegree.symm j)
        r ∈ dyadicBracketInterval (candidateInitialBracket (factoringDegree bits) (factoringWidth bits)
          side j.val (factoringBracketBits bits)) ∧
        polynomialRealValue r (if side then fields.2 else fields.1) = 0 := by
  intro bits s hdegree x hx j r
  let d := factoringDegree bits
  let w := factoringWidth bits
  let b := factoringBracketBits bits
  have hwidth : s.A = w := upstreamWidths_eq bits
  have hrad : (19 * s.K₁.log2 + 19) / 20 = b := upstreamBracketBits_eq bits
  have hpair : fields = (s.first, s.second) :=
    factoringCandidateFields_eq_upstream hn hlarge htarget hout
  have hcs : (if side then fields.2 else fields.1) = s.coeffs side := by
    cases side <;> simp [hpair, Marking.Input.coeffs]
  obtain ⟨hmem, hz⟩ := hx (Fin.cast hdegree.symm j)
  have hd : 0 < d := factoringDegree_pos (by simp [bits, factoringLog])
  obtain ⟨hlo, hhi⟩ := upstreamBracket_scaled (width := w) hd hdegree hrad side j
  let u := RootLogs.bracket s side (Fin.cast hdegree.symm j)
  let q := candidateInitialBracket d w side j.val b
  have hlo' : (q.1 : ℝ) / q.2.2 = (s.A : ℝ) * (u.left : ℝ) := by
    rw [hwidth]
    exact_mod_cast hlo
  have hhi' : (q.2.1 : ℝ) / q.2.2 = (s.A : ℝ) * (u.right : ℝ) := by
    rw [hwidth]
    exact_mod_cast hhi
  refine ⟨?_, ?_⟩
  · change r ∈ dyadicBracketInterval q
    unfold dyadicBracketInterval
    rw [hlo', hhi']
    exact ⟨mul_le_mul_of_nonneg_left hmem.1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left hmem.2 (Nat.cast_nonneg _)⟩
  · rw [hcs]
    exact (normalized_eq_realValue s.A (s.coeffs side) _).symm.trans hz

/-- At each index, the executable's refined bracket uses the physical
root corresponding to the normalized root in the upstream rank witness. -/
theorem factoringRefines_upstreamRoots {n target : Nat} {p : Perturbation} {fields : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields))
    (side : Bool) (slots : List Bool) :
    let bits := factoringLog n
    let s := TryPair.fixedInput n target (Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2)
    let hdegree : s.degree = factoringDegree bits := upstreamDegree_eq bits
    let cs := if side then fields.2 else fields.1
    ∀ x : Fin s.degree → ℝ,
      (∀ j, let b := RootLogs.bracket s side j
        x j ∈ Set.Icc (b.left : ℝ) (b.right : ℝ) ∧ RootLogs.normalized s.A (s.coeffs side) (x j) = 0) →
      ∃ out, factoringRefinedBrackets n cs side slots = some out ∧
        ∀ j : Fin (factoringDegree bits), ∃ q, out[j.val]? = some q ∧
          refineRootBracket cs slots (candidateInitialBracket (factoringDegree bits) (factoringWidth bits)
            side j.val (factoringBracketBits bits)) = some q ∧
          (s.A : ℝ) * x (Fin.cast hdegree.symm j) ∈ dyadicBracketInterval q ∧
          ∀ a : Int,
            |((markRootDistance a q).1 : ℝ) / (markRootDistance a q).2 -
              (|(a : ℝ) - (s.A : ℝ) * x (Fin.cast hdegree.symm j)|)| ≤
                let q₀ := candidateInitialBracket (factoringDegree bits) (factoringWidth bits) side j.val
                  (factoringBracketBits bits)
                ((q₀.2.1 : ℝ) - (q₀.1 : ℝ)) / (2 * (2 : ℝ) ^ slots.length * (q₀.2.2 : ℝ)) := by
  intro bits s hdegree cs x hx
  obtain ⟨_, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn hlarge htarget hout
  apply factoringRefinedBrackets_prescribed hn hlarge htarget hbox hfields side slots
    (fun j => (s.A : ℝ) * x (Fin.cast hdegree.symm j))
  exact upstreamPhysicalRoots_in_candidateBrackets hn hlarge htarget hout side x hx

/-- A real matrix entry in the upstream rank witness equals the Helmert
coordinate of the corresponding physical root distances. -/
theorem bracketMarkMatrix_eq_physical (s : Marking.Input) (rel : Marking.Relations)
    (x : Bool → Fin s.degree → ℝ) (hA : 0 < s.A) (hd : 2 ≤ s.degree)
    (i : Fin (2 * s.degree - 2)) (j : Fin rel.marks.length)
    (hne : ∀ side k, (rel.marks.get j : ℝ) / s.A - x side k ≠ 0) :
    let side := decide (s.degree - 1 ≤ i.val)
    let r k := if h : k < s.degree then x side ⟨k, h⟩ else 0
    bracketMarkMatrix s rel x i j =
      realHelmertCoordinate (fun k => Real.log |(rel.marks.get j : ℝ) - (s.A : ℝ) * r k|)
        (i.val % (s.degree - 1) + 1) := by
  intro side r
  let k := i.val % (s.degree - 1) + 1
  have hk : k < s.degree := by
    have hmod := Nat.mod_lt i.val (by omega : 0 < s.degree - 1)
    dsimp [k]
    omega
  have hr (l : Nat) (hl : l ≤ k) :
      r l = x side ⟨l, hl.trans_lt hk⟩ := dif_pos (hl.trans_lt hk)
  have hl (l : Nat) (hle : l ≤ k) : Construction.markLogAt x (rel.marks.get j) s.A side l =
      Real.log |(rel.marks.get j : ℝ) / s.A - r l| := by
    rw [Construction.markLogAt, dif_pos (hle.trans_lt hk), hr l hle]
  have hsum : (∑ l ∈ Finset.range k, Construction.markLogAt x (rel.marks.get j) s.A side l) =
      ∑ l ∈ Finset.range k, Real.log |(rel.marks.get j : ℝ) / s.A - r l| := by
    apply Finset.sum_congr rfl
    intro l h
    exact hl l (Finset.mem_range.mp h).le
  have hnzero (l : Nat) (hle : l ≤ k) : (rel.marks.get j : ℝ) / s.A - r l ≠ 0 := by
    rw [hr l hle]
    exact hne _ _
  calc
    _ = realHelmertCoordinate (fun l => Real.log |(rel.marks.get j : ℝ) / s.A - r l|) k := by
      change helmertCoordinate (Construction.markLogAt x (rel.marks.get j) s.A side) k = _
      simp only [helmertCoordinate, realHelmertCoordinate, hsum, hl k le_rfl]
    _ = _ := (realHelmertCoordinate_log_scale s.A (by exact_mod_cast hA)
      (rel.marks.get j) r k hnzero).symm

/-- The exact entry seen by the local scheduled solver is the upstream
rank entry for the same retained mark and prescribed root indices. -/
theorem exactCandidateLogEntry_eq_upstream (s : Marking.Input) (rel : Marking.Relations)
    (x : Bool → Fin s.degree → ℝ) (hA : 0 < s.A) (hd : 2 ≤ s.degree)
    (row : Fin (2 * s.degree - 2)) (j : Fin rel.marks.length)
    (hne : ∀ side k, (rel.marks.get j : ℝ) / s.A - x side k ≠ 0) :
    exactCandidateLogEntry (fun side k => (s.A : ℝ) * x side k)
      (Int.ofNat (rel.marks.get j)) row.val = bracketMarkMatrix s rel x row j := by
  rw [bracketMarkMatrix_eq_physical s rel x hA hd row j hne]
  let side := decide (s.degree - 1 ≤ row.val)
  let localRoot (k : Nat) := if h : k < s.degree then (s.A : ℝ) * x side ⟨k, h⟩ else 0
  let upstreamRoot (k : Nat) := if h : k < s.degree then x side ⟨k, h⟩ else 0
  have he (k : Nat) : localRoot k = (s.A : ℝ) * upstreamRoot k := by
    by_cases h : k < s.degree <;> simp [localRoot, upstreamRoot, h]
  simp only [exactCandidateLogEntry, Int.ofNat_eq_natCast, Int.cast_natCast]
  change realHelmertCoordinate (fun k => Real.log |(rel.marks.get j : ℝ) - localRoot k|) _ =
    realHelmertCoordinate (fun k => Real.log |(rel.marks.get j : ℝ) - (s.A : ℝ) * upstreamRoot k|) _
  simp only [he]

/-- Align rows and marks when the local degree is presented through its
executable definition. The casts preserve both original indices. -/
theorem candidateLogEntries_eq_upstream {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {degree dim : Nat}
    (hdegree : s.degree = degree) (hdim : dim = 2 * s.degree - 2)
    (hw : marks.length = rel.marks.length) (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat)
    (x : Bool → Fin s.degree → ℝ) (hA : 0 < s.A) (hd : 2 ≤ s.degree)
    (hne : ∀ (j : Fin rel.marks.length) side k, (rel.marks.get j : ℝ) / s.A - x side k ≠ 0)
    (i : Fin dim) (j : Fin marks.length) :
    exactCandidateLogEntry (fun side k => (s.A : ℝ) * x side (Fin.cast hdegree.symm k)) marks[j].1 i.val =
      bracketMarkMatrix s rel x (Fin.cast hdim i) (Fin.cast hw j) := by
  subst degree
  have hmark : marks[j].1 = Int.ofNat (rel.marks.get (Fin.cast hw j)) := by
    have h := congrArg (fun l : List Int => l[j.val]?) hpos
    simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,
      List.getElem?_eq_getElem (Fin.cast hw j).isLt, Option.map_some, Option.some.injEq] at h
    have hj : j.val < rel.marks.length := hw ▸ j.isLt
    rw [List.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  rw [hmark]
  exact exactCandidateLogEntry_eq_upstream s rel x hA hd (Fin.cast hdim i) (Fin.cast hw j) (hne _)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

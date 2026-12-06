/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateBrackets
import IntegerFactoring.CandidateGrid
import IntegerFactoring.CandidateLogSystem
import IntegerFactoring.DyadicRootAccuracy
import Mathlib.Algebra.Polynomial.Roots

namespace IntegerFactoring

open Polynomial

noncomputable def dyadicBracketInterval (q : DyadicBracket) : Set ℝ :=
  Set.Icc ((q.1 : ℝ) / q.2.2) ((q.2.1 : ℝ) / q.2.2)

theorem polynomialRealValue_eq_eval (x : ℝ) (coeffs : List Int) :
    polynomialRealValue x coeffs =
      ((polynomialOfCoefficients coeffs).map (Int.castRingHom ℝ)).eval x := by
  induction coeffs with
  | nil => simp [polynomialRealValue, polynomialOfCoefficients]
  | cons a cs ih =>
    change (a : ℝ) + x * polynomialRealValue x cs =
      ((C a + X * polynomialOfCoefficients cs).map (Int.castRingHom ℝ)).eval x
    rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      eval_add, eval_C, eval_mul, eval_X, ih] <;> rfl

private theorem isolatedPolynomialRoot_eq {degree : Nat} {p : Polynomial ℝ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ degree)
    (intervals : Fin degree → Set ℝ) (roots : Fin degree → ℝ)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (intervals i) (intervals j))
    (hroot : ∀ i, roots i ∈ intervals i ∧ p.IsRoot (roots i))
    {i : Fin degree} {x : ℝ} (hx : x ∈ intervals i) (hz : p.IsRoot x) :
    x = roots i := by
  classical
  have hi : Function.Injective roots := by
    intro j k he
    by_contra hne
    have hk : roots j ∈ intervals k := by rw [he]; exact (hroot k).1
    exact Set.disjoint_left.mp (hdisjoint j k hne) (hroot j).1 hk
  let known := Finset.univ.image roots
  have hsubset : known ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot j).2)
  have hcard : known.card = degree := by
    change (Finset.univ.image roots).card = degree
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have hall : known = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsubset
    (((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hdegree)).trans_eq hcard.symm)
  have hm : x ∈ known := by
    rw [hall]
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
  by_cases h : j = i
  · rw [h]
  · exact (Set.disjoint_left.mp (hdisjoint j i h) (hroot j).1 hx).elim

/-- An ordered family of roots in disjoint coarse brackets identifies the
root in every refined bracket, even when the bisection finds an exact root. -/
theorem prescribedRoot_mem_refinedBracket {degree : Nat} {coeffs : List Int}
    (hne : polynomialOfCoefficients coeffs ≠ 0) (hdegree : (polynomialOfCoefficients coeffs).natDegree ≤ degree)
    (initial : Fin degree → DyadicBracket) (roots : Fin degree → ℝ)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (dyadicBracketInterval (initial i)) (dyadicBracketInterval (initial j)))
    (hroot : ∀ i, roots i ∈ dyadicBracketInterval (initial i) ∧ polynomialRealValue (roots i) coeffs = 0)
    (i : Fin degree) (hvalid : validBracket coeffs (initial i))
    {slots : List Bool} {out : DyadicBracket}
    (h : refineRootBracket coeffs slots (initial i) = some out) :
    roots i ∈ dyadicBracketInterval out := by
  let p := (polynomialOfCoefficients coeffs).map (Int.castRingHom ℝ)
  let intervals (j : Fin degree) := dyadicBracketInterval (initial j)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))).mpr hne
  have hd : p.natDegree ≤ degree := natDegree_map_le.trans hdegree
  have hx (y : ℝ) (hy : polynomialRealValue y coeffs = 0) : p.IsRoot y :=
    (polynomialRealValue_eq_eval y coeffs).symm.trans hy
  obtain ⟨y, hy, hz⟩ := validBracket_has_root (refineRootBracket_spec h).1
  have hy' : y ∈ intervals i := refineRootBracket_subset hvalid h hy
  have he : y = roots i := isolatedPolynomialRoot_eq hp hd intervals roots
    hdisjoint (fun j => ⟨(hroot j).1, hx _ (hroot j).2⟩) hy' (hx _ hz)
  rw [← he]
  exact hy

theorem candidateInitialBracket_intervals_disjoint {degree width radiusBits : Nat}
    (hd : 0 < degree) (hw : 0 < width)
    (hradius : (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ) < 1 / ((4 * degree : Nat) : ℚ))
    (second : Bool) {i j : Nat} (hij : i ≠ j) :
    Disjoint (dyadicBracketInterval (candidateInitialBracket degree width second i radiusBits))
      (dyadicBracketInterval (candidateInitialBracket degree width second j radiusBits)) := by
  have ordered {a b : Nat} (hab : a < b) :
      Disjoint (dyadicBracketInterval (candidateInitialBracket degree width second a radiusBits))
        (dyadicBracketInterval (candidateInitialBracket degree width second b radiusBits)) := by
    let qa := candidateInitialBracket degree width second a radiusBits
    let qb := candidateInitialBracket degree width second b radiusBits
    have hr : (qa.2.1 : ℚ) / qa.2.2 < (qb.1 : ℚ) / qb.2.2 :=
      candidateInitialBrackets_separated hd hw hab hradius second
    have hreal : (qa.2.1 : ℝ) / qa.2.2 < (qb.1 : ℝ) / qb.2.2 := by
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
        (Rat.cast_lt (K := ℝ)).mpr hr
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact (not_lt_of_ge (hb.1.trans ha.2)) hreal
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

theorem candidateInitialBracket_real_endpoints {degree : Nat} (hd : 0 < degree)
    (width : Nat) (side : Bool) (i radiusBits : Nat) :
    let q := candidateInitialBracket degree width side i radiusBits
    let c := (candidateCenter degree side i : ℝ)
    let g := 1 / (2 : ℝ) ^ radiusBits
    (q.1 : ℝ) / q.2.2 = (width : ℝ) * (c - g) ∧
      (q.2.1 : ℝ) / q.2.2 = (width : ℝ) * (c + g) := by
  intro q
  obtain ⟨_, _, hlo, hhi⟩ := candidateInitialBracket_endpoints hd width side i radiusBits
  let c := ((candidateCenter degree side i : ℚ) : ℝ)
  let g := (1 : ℝ) / (2 : ℝ) ^ radiusBits
  have hl : (q.1 : ℝ) / q.2.2 = (width : ℝ) * (c - g) := by
    have hreal := congrArg (fun z : ℚ => (z : ℝ)) hlo
    push_cast at hreal
    simpa only [q, c, g, Nat.cast_pow, Nat.cast_ofNat] using hreal
  have hu : (q.2.1 : ℝ) / q.2.2 = (width : ℝ) * (c + g) := by
    have hreal := congrArg (fun z : ℚ => (z : ℝ)) hhi
    push_cast at hreal
    simpa only [q, c, g, Nat.cast_pow, Nat.cast_ofNat] using hreal
  exact ⟨hl, hu⟩

/-- The physical bracket radius is the width times the normalized dyadic radius. -/
theorem candidateInitialBracket_real_radius {degree : Nat} (hd : 0 < degree)
    (width : Nat) (side : Bool) (i radiusBits : Nat) :
    let q := candidateInitialBracket degree width side i radiusBits
    ((q.2.1 : ℝ) - (q.1 : ℝ)) / (2 * (q.2.2 : ℝ)) = (width : ℝ) / (2 : ℝ) ^ radiusBits := by
  intro q
  obtain ⟨hl, hu⟩ := candidateInitialBracket_real_endpoints hd width side i radiusBits
  let c := (candidateCenter degree side i : ℝ)
  let g := 1 / (2 : ℝ) ^ radiusBits
  rw [div_mul_eq_div_div_swap, sub_div, hu, hl]
  ring

theorem factoringInitialBracket_radius_eq (bits : Nat) (hb : 0 < bits) (side : Bool) (i : Nat) :
    let q := candidateInitialBracket (factoringDegree bits) (factoringWidth bits) side i (factoringBracketBits bits)
    ((q.2.1 : ℝ) - (q.1 : ℝ)) / (2 * (q.2.2 : ℝ)) = (2 : ℝ) ^ (9905 * factoringHeight bits) := by
  intro q
  rw [candidateInitialBracket_real_radius (factoringDegree_pos hb)]
  change (↑((2 : Nat) ^ (10000 * factoringHeight bits)) : ℝ) / (2 : ℝ) ^ factoringBracketBits bits = _
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [show 10000 * factoringHeight bits = 9905 * factoringHeight bits + 95 * factoringHeight bits by omega,
    pow_add, factoringBracketBits, mul_div_cancel_right₀ _ (by positivity)]

/-- A retained grid point and any point of the coarse root bracket are
separated in physical coordinates. Both also lie in the physical width. -/
theorem factoringGrid_bracket_distance {bits a : Nat} (hd : 2 ≤ factoringDegree bits)
    (ha : a ≤ factoringWidth bits)
    (hgrid : inCandidateGrid (factoringDegree bits) (factoringWidth bits)
      (candidateInverseGridWidth bits) a = true)
    (side : Bool) (i : Fin (factoringDegree bits)) {r : ℝ}
    (hr : r ∈ dyadicBracketInterval (candidateInitialBracket (factoringDegree bits)
      (factoringWidth bits) side i.val (factoringBracketBits bits))) :
    2 ≤ |(a : ℝ) - r| ∧ |(a : ℝ) - r| ≤ (2 : ℝ) ^ (10000 * factoringHeight bits) := by
  let d := factoringDegree bits
  let h := factoringHeight bits
  let width := factoringWidth bits
  let w : ℝ := width
  let c := (candidateCenter d side i.val : ℝ)
  let g := 1 / (2 : ℝ) ^ (3 * h)
  let δ := 1 / (2 : ℝ) ^ (95 * h)
  let q := candidateInitialBracket d width side i.val (factoringBracketBits bits)
  have hbits : 0 < bits :=
    (show 0 < d from by omega).trans_le (factoringDegree_le_bits bits)
  have hh : 0 < h := Nat.mul_pos (by omega : 0 < d) (by simp [factoringLog])
  have hwNat : 0 < width := Nat.two_pow_pos _
  have hw : 0 < w := by dsimp only [w]; exact_mod_cast hwNat
  obtain ⟨hlo, hhi⟩ := candidateInitialBracket_real_endpoints (by omega : 0 < d)
    width side i.val (factoringBracketBits bits)
  have hcoarse : c - δ ≤ r / w ∧ r / w ≤ c + δ := by
    change ((q.1 : ℝ) / q.2.2 ≤ r) ∧ (r ≤ (q.2.1 : ℝ) / q.2.2) at hr
    rw [hlo, hhi] at hr
    refine ⟨(le_div_iff₀ hw).mpr ?_, (div_le_iff₀ hw).mpr ?_⟩
    · simpa only [c, δ, w, factoringBracketBits, mul_comm] using hr.1
    · simpa only [c, δ, w, factoringBracketBits, mul_comm] using hr.2
  have hgridSep : g ≤ |(a : ℝ) / w - c| := by
    have hq := inCandidateGrid_separated (by omega : 0 < d) hwNat
      (candidateInverseGridWidth_room bits hd) hgrid side i.isLt
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hcast
    simpa only [candidateInverseGridWidth, Nat.cast_pow, Nat.cast_ofNat, g, w, width, c, h] using hcast
  have hhalf : δ ≤ g / 2 := by
    dsimp only [δ, g]
    rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hnear : |r / w - c| ≤ δ :=
    abs_le.mpr ⟨by linarith only [hcoarse.1], by linarith only [hcoarse.2]⟩
  have hnormalized : g / 2 ≤ |(a : ℝ) / w - r / w| := by
    have ht := abs_sub_le ((a : ℝ) / w) (r / w) c
    linarith only [ht, hgridSep, hnear, hhalf]
  have hphysical : |(a : ℝ) - r| = w * |(a : ℝ) / w - r / w| := by
    calc
      _ = |w * ((a : ℝ) / w - r / w)| := by
        congr 1
        field_simp [hw.ne']
        <;> ring
      _ = _ := by rw [abs_mul, abs_of_pos hw]
  have hgap : (4 : ℝ) ≤ w * g := by
    change 4 ≤ (↑((2 : Nat) ^ (10000 * h)) : ℝ) * (1 / (2 : ℝ) ^ (3 * h))
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have ht := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 + 3 * h ≤ 10000 * h by omega)
    simpa only [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] using ht
  have hrange : 0 ≤ c - δ ∧ c + δ ≤ 1 := by
    have hq := candidateCenter_bracket_range side i.isLt
      (show 0 ≤ (1 : ℚ) / ((2 ^ factoringBracketBits bits : Nat) : ℚ) by positivity)
      (factoringBracket_radius_lt hbits).le
    have hlo' := (Rat.cast_le (K := ℝ)).mpr hq.1
    have hhi' := (Rat.cast_le (K := ℝ)).mpr hq.2
    push_cast at hlo' hhi'
    exact ⟨by simpa only [Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
        Nat.cast_pow, Nat.cast_ofNat, c, δ, d, h, factoringBracketBits] using hlo',
      by simpa only [Rat.cast_one, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
        Nat.cast_pow, Nat.cast_ofNat, c, δ, d, h, factoringBracketBits] using hhi'⟩
  have hlr : 0 ≤ r := by
    simpa only [zero_mul] using (le_div_iff₀ hw).mp (hrange.1.trans hcoarse.1)
  have hur : r ≤ w := (div_le_one hw).mp (hcoarse.2.trans hrange.2)
  have ha' : (a : ℝ) ≤ w := by dsimp only [w, width]; exact_mod_cast ha
  have ha₀ : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  constructor
  · have ht := mul_le_mul_of_nonneg_left hnormalized hw.le
    rw [← hphysical, ← mul_div_assoc] at ht
    linarith only [ht, hgap]
  · have ht : |(a : ℝ) - r| ≤ w :=
      abs_le.mpr ⟨by linarith only [hur, ha₀], by linarith only [ha', hlr]⟩
    simpa only [w, width, factoringWidth, Nat.cast_pow, Nat.cast_ofNat] using ht

/-- The executable bisection keeps the prescribed root at its original
index. The bound uses the exact denominator growth of the bracket. -/
theorem factoringRefinedBrackets_prescribed {n target : Nat}
    {p : Perturbation} {fields : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (hfields : factoringCandidateFields n target p = some fields)
    (second : Bool) (slots : List Bool)
    (roots : Fin (factoringDegree (factoringLog n)) → ℝ) :
    let bits := factoringLog n
    let cs := if second then fields.2 else fields.1
    let initial (j : Fin (factoringDegree bits)) :=
      candidateInitialBracket (factoringDegree bits) (factoringWidth bits) second j.val (factoringBracketBits bits)
    (∀ j, roots j ∈ dyadicBracketInterval (initial j) ∧ polynomialRealValue (roots j) cs = 0) →
    ∃ out, factoringRefinedBrackets n cs second slots = some out ∧
      ∀ j, ∃ q, out[j.val]? = some q ∧ refineRootBracket cs slots (initial j) = some q ∧
        roots j ∈ dyadicBracketInterval q ∧
        ∀ a : Int, |((markRootDistance a q).1 : ℝ) / (markRootDistance a q).2 - (|(a : ℝ) - roots j|)| ≤
          (((initial j).2.1 : ℝ) - ((initial j).1 : ℝ)) /
            (2 * (2 : ℝ) ^ slots.length * ((initial j).2.2 : ℝ)) := by
  dsimp only
  intro hroot
  let bits := factoringLog n
  let d := factoringDegree bits
  let cs := if second then fields.2 else fields.1
  let initial (j : Fin d) := candidateInitialBracket d (factoringWidth bits) second j.val (factoringBracketBits bits)
  let qs := candidateInitialBrackets d (factoringWidth bits) second (factoringBracketBits bits)
  have hb : 0 < bits := by simp [bits, factoringLog]
  have hd : 0 < d := factoringDegree_pos hb
  have hv : ∀ q ∈ qs, validBracket cs q :=
    factoringCandidateFields_initialBrackets_valid hn hlarge htarget hbox hfields second
  obtain ⟨hdegree, _⟩ := factoringCandidateFields_rationalFields (by omega) htarget hfields second
  have hne : polynomialOfCoefficients cs ≠ 0 := by
    intro hz
    change (polynomialOfCoefficients cs).natDegree = d at hdegree
    rw [hz, natDegree_zero] at hdegree
    exact hd.ne' hdegree.symm
  have hdisjoint (i j : Fin d) (hij : i ≠ j) :
      Disjoint (dyadicBracketInterval (initial i)) (dyadicBracketInterval (initial j)) :=
    candidateInitialBracket_intervals_disjoint hd (Nat.two_pow_pos _) (factoringBracket_radius_lt hb)
      second (fun he => hij (Fin.ext he))
  let out := qs.map (refineDyadicBracket cs slots)
  refine ⟨out, refineRootBrackets_of_valid slots qs hv, fun j => ?_⟩
  let q := refineDyadicBracket cs slots (initial j)
  have hq : validBracket cs (initial j) := hv _
    (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
  have hq' : refineRootBracket cs slots (initial j) = some q := refineRootBracket_of_valid slots hq
  have hx := prescribedRoot_mem_refinedBracket hne hdegree.le initial roots hdisjoint hroot j hq hq'
  refine ⟨q, ?_, hq', hx, fun a => refinedRootDistance_error_at hq' a hx⟩
  have hj : j.val < d := j.isLt
  simp only [out, qs, candidateInitialBrackets, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, q, initial]

noncomputable def exactCandidateLogEntry {degree : Nat} (roots : Bool → Fin degree → ℝ)
    (mark : Int) (row : Nat) : ℝ :=
  let count := degree - 1
  let side := decide (count ≤ row)
  let root (j : Nat) := if h : j < degree then roots side ⟨j, h⟩ else 0
  realHelmertCoordinate (fun j => Real.log |(mark : ℝ) - root j|) (row % count + 1)

/-- The fixed grid gives a uniform size bound on the exact observation
before the affine coefficients are applied. -/
theorem exactCandidateLogEntry_abs_le {n sieve a : Nat}
    (hd : 2 ≤ factoringDegree (factoringLog n)) (ha : a ∈ candidateMarkPoints n sieve)
    (roots : Bool → Fin (factoringDegree (factoringLog n)) → ℝ)
    (hroot : ∀ side j, roots side j ∈ dyadicBracketInterval (candidateInitialBracket
      (factoringDegree (factoringLog n)) (factoringWidth (factoringLog n)) side j.val
      (factoringBracketBits (factoringLog n))))
    (row : Nat) :
    |exactCandidateLogEntry roots (Int.ofNat a) row| ≤ 2 * (10000 * (factoringHeight (factoringLog n) : ℝ)) := by
  let bits := factoringLog n
  let degree := factoringDegree bits
  let count := degree - 1
  let side := decide (count ≤ row)
  let k := row % count + 1
  let upper := 10000 * factoringHeight bits
  change 2 ≤ degree at hd
  have hk : k < degree := by
    have hpos : 0 < count := by
      dsimp only [count]
      omega
    have hmod := Nat.mod_lt row hpos
    dsimp only [k, count] at hmod ⊢
    omega
  obtain ⟨hwidth, hgrid, _⟩ := mem_candidateMarkPoints.mp ha
  have hh : (upper : ℝ) = 10000 * (factoringHeight bits : ℝ) := by simp [upper, Nat.cast_mul]
  rw [← hh]
  apply realHelmertCoordinate_abs_le _ k (Nat.succ_pos _) (Nat.cast_nonneg _)
  intro j hj
  let ix : Fin degree := ⟨j, hj.trans_lt hk⟩
  have hd' := factoringGrid_bracket_distance hd hwidth.2 hgrid side ix (hroot side ix)
  have hlo : 1 / (2 : ℝ) ^ (0 : Nat) ≤ |(a : ℝ) - roots side ix| := by
    simpa only [pow_zero, div_one] using (show (1 : ℝ) ≤ 2 by norm_num).trans hd'.1
  have hlog := abs_log_le_of_dyadic_envelope (lower := 0) (upper := upper) hlo hd'.2
  have hjdegree : j < factoringDegree (factoringLog n) := hj.trans_lt hk
  simpa only [degree, side, count, ix, bits, Nat.zero_le, max_eq_right, dif_pos, Int.ofNat_eq_natCast,
    Int.cast_natCast, hjdegree] using hlog

/-- For the genuine guarded candidate, the numerical stage succeeds at the
fixed schedule and approximates the Helmert coordinates of the prescribed roots. -/
theorem candidateArchimedeanColumns_at_precision {n target : Nat} {perturbation : Perturbation}
    {fields : List Int × List Int} {marks : List RelationColumn} {finiteRows : List RelationEquation}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : perturbation ∈ factoringCoefficientBox (factoringLog n))
    (hfields : factoringCandidateFields n target perturbation = some fields)
    (hmarks : candidateMarkedRows n target fields = some (marks, finiteRows)) (precision : Nat)
    (roots : Bool → Fin (factoringDegree (factoringLog n)) → ℝ) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    let count := degree - 1
    (∀ side (j : Fin degree),
      roots side j ∈ dyadicBracketInterval (candidateInitialBracket degree (factoringWidth bits)
          side j.val (factoringBracketBits bits)) ∧
        polynomialRealValue (roots side j) (if side then fields.2 else fields.1) = 0) →
    ∃ cols, candidateArchimedeanColumns n fields marks (candidateRootRefinementSlots bits precision)
        (candidateLogSeriesTerms bits precision) (precision + 4) (candidateLogWeightBits bits precision) =
          some cols ∧
      ∀ i (hi : i < marks.length), ∃ col, cols[i]? = some col ∧
        ∀ row < 2 * count, ∃ y : Int,
          col[row]? = some y ∧
          |(y : ℝ) / (2 : ℝ) ^ (precision + 4) - exactCandidateLogEntry roots marks[i].1 row| ≤
            1 / (2 : ℝ) ^ precision := by
  intro bits degree count hroot
  let r (side : Bool) (j : Nat) := if h : j < degree then roots side ⟨j, h⟩ else 0
  let slots := candidateRootRefinementSlots bits precision
  let initialRadiusBits := 9905 * factoringHeight bits
  let upperBits := 10000 * factoringHeight bits
  have hb : 0 < bits := by simp [bits, factoringLog]
  obtain ⟨left, hleft, hL⟩ := factoringRefinedBrackets_prescribed hn hlarge htarget hbox hfields false slots
    (roots false) (hroot false)
  obtain ⟨right, hright, hR⟩ := factoringRefinedBrackets_prescribed hn hlarge htarget hbox hfields true slots
    (roots true) (hroot true)
  have hleft' : factoringRefinedBrackets n fields.1 false slots = some left := hleft
  have hright' : factoringRefinedBrackets n fields.2 true slots = some right := hright
  have hll : left.length = degree := factoringRefinedBrackets_length hleft
  have hrl : right.length = degree := factoringRefinedBrackets_length hright
  have hdeg : left.length ≤ 2 ^ degree.size := hll.symm ▸ (Nat.lt_size_self degree).le
  have hbracket (side : Bool) (j : Fin degree) :
      let brackets := if side then right else left
      let initial := candidateInitialBracket degree (factoringWidth bits) side j.val (factoringBracketBits bits)
      ∃ q, brackets[j.val]? = some q ∧
        refineRootBracket (if side then fields.2 else fields.1) slots initial = some q ∧
        roots side j ∈ dyadicBracketInterval q := by
    cases side
    · obtain ⟨q, hq, href, hmem, _⟩ := hL j
      exact ⟨q, hq, href, hmem⟩
    · obtain ⟨q, hq, href, hmem, _⟩ := hR j
      exact ⟨q, hq, href, hmem⟩
  have hslot : slots.length = initialRadiusBits + (0 + (precision + 5)) := by
    simp [slots, candidateRootRefinementSlots, initialRadiusBits]
  obtain ⟨cols, hcols, hacc⟩ := projectedLogColumns_dyadic_budget marks left right r precision 0 upperBits
    degree.size (hll.trans hrl.symm) hdeg (by
      intro i hi side brackets x j hj pair
      have hdLen : brackets.length = degree := by
        cases side
        · exact hll
        · exact hrl
      let k : Fin degree := ⟨j, hdLen ▸ hj⟩
      obtain ⟨q, hq, href, hmem⟩ := hbracket side k
      have hget : brackets[j] = q :=
        Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hq)
      have hRoots : r side j = roots side k := dif_pos k.isLt
      have hm := List.getElem_mem (l := marks) hi
      have hm' : marks[i] ∈ candidateRelationColumns n (candidateSieveModulus n fields) fields
          (candidateFactorBase n (candidateSieveModulus n fields)) :=
        Eq.mp (congrArg (fun xs => marks[i] ∈ xs) (candidateMarkedRows_data hmarks).1) hm
      obtain ⟨mark, hmark, hx⟩ := candidateRelationColumns_markPoint hm'
      obtain ⟨hbound, hgrid, _⟩ := mem_candidateMarkPoints.mp hmark
      have hd' : 2 ≤ degree := by
        dsimp only [degree, bits]
        omega
      have hdist := factoringGrid_bracket_distance hd' hbound.2 hgrid side k (hroot side k).1
      have hqpos : 0 < q.2.2 := (refineRootBracket_spec href).1.1
      have hnear := refinedRootDistance_fits_projection_budget href x hmem precision initialRadiusBits 0
        (factoringInitialBracket_radius_eq bits hb side j).le hslot
      have hden : (markRootDistance x q).2 = 2 * q.2.2 := rfl
      dsimp only [pair]
      change (0 < (markRootDistance x brackets[j]).2) ∧ _
      rw [hget, hRoots]
      refine ⟨by rw [hden]; exact Nat.mul_pos (by decide) hqpos, ?_, hnear, ?_⟩
      · simp only [pow_zero, div_one, mul_one]
        change 2 ≤ |(marks[i].1 : ℝ) - roots side k|
        rw [hx, Int.ofNat_eq_natCast, Int.cast_natCast]
        exact hdist.1
      · change |(marks[i].1 : ℝ) - roots side k| ≤ _
        rw [hx, Int.ofNat_eq_natCast, Int.cast_natCast]
        exact hdist.2)
  refine ⟨cols, ?_, ?_⟩
  · unfold candidateArchimedeanColumns
    rw [hleft']
    change (factoringRefinedBrackets n fields.2 true slots >>= fun rs =>
      projectedLogColumns marks left rs (candidateLogSeriesTerms bits precision) (precision + 4)
        (candidateLogWeightBits bits precision)) = some cols
    rw [hright']
    change projectedLogColumns marks left right (candidateLogSeriesTerms bits precision) (precision + 4)
      (candidateLogWeightBits bits precision) = some cols
    simpa only [candidateLogSeriesTerms, candidateLogWeightBits, Nat.zero_le, max_eq_right, upperBits,
      degree, Option.bind_some, Nat.add_assoc, show 1 + 2 = 3 by decide] using hcols
  · simpa only [hll, r, exactCandidateLogEntry] using hacc

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

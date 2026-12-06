/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateGeometry
import IntegerFactoring.CandidateLocalCoefficientAccuracy
import IntegerFactoring.CandidateReduction
import IntegerFactoring.FactoringParameters
import IntegerFactoring.RootLogObservations

namespace IntegerFactoring

private theorem candidateCenter_mul {degree : Nat} (hd : 0 < degree) (second : Bool) (j : Nat) :
    candidateCenter degree second j * ((4 * degree : Nat) : ℚ) =
      ((2 * j + if second then 2 else 1 : Nat) : ℚ) :=
  div_mul_cancel₀ _ (by positivity)

theorem candidateCenter_gap {degree i j : Nat} (hd : 0 < degree) (hij : i < j) (second : Bool) :
    2 / ((4 * degree : Nat) : ℚ) ≤ candidateCenter degree second j - candidateCenter degree second i := by
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < ((4 * degree : Nat) : ℚ))).mpr
  rw [sub_mul, candidateCenter_mul hd, candidateCenter_mul hd]
  have hnat : (2 * i + if second then 2 else 1 : Nat) + 2 ≤ (2 * j + if second then 2 else 1 : Nat) := by omega
  have hq : ((2 * i + if second then 2 else 1 : Nat) : ℚ) + 2 ≤
      ((2 * j + if second then 2 else 1 : Nat) : ℚ) := by exact_mod_cast hnat
  linarith

private theorem prod_map_range (f : Nat → ℚ) (n : Nat) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, Finset.prod_range_succ]

def idealCandidateValue (degree : Nat) (second : Bool) (z : ℚ) : ℚ :=
  ((List.range degree).map (fun i => z - candidateCenter degree second i)).prod

/-- Each template bracket contains one center. Every other factor stays
away from zero at both endpoints. -/
theorem idealCandidateValue_bracket {degree j : Nat} (second : Bool) (hj : j < degree) {δ : ℚ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / ((4 * degree : Nat) : ℚ)) :
    let c := candidateCenter degree second j
    let a := idealCandidateValue degree second (c - δ)
    let b := idealCandidateValue degree second (c + δ)
    let margin := δ * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1)
    a * b < 0 ∧ margin ≤ |a| ∧ margin ≤ |b| := by
  let s := (Finset.range degree).erase j
  let c := candidateCenter degree second j
  let L := fun i => c - δ - candidateCenter degree second i
  let R := fun i => c + δ - candidateCenter degree second i
  let v := 1 / ((4 * degree : Nat) : ℚ)
  have hd : 0 < degree := by omega
  have hv : 0 < v := by dsimp [v]; positivity
  have hgap : 2 / ((4 * degree : Nat) : ℚ) = 2 * v := by dsimp [v]; ring
  have each (i : Nat) (hi : i ∈ s) : 0 < L i * R i ∧ v ≤ |L i| ∧ v ≤ |R i| := by
    have hne := (Finset.mem_erase.mp hi).1
    change δ ≤ v at hsmall
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := candidateCenter_gap hd hlt second
      rw [hgap] at h
      have hL : v ≤ L i := by dsimp [L, c]; linarith
      have hR : v ≤ R i := by dsimp [R, c]; linarith
      exact ⟨mul_pos (hv.trans_le hL) (hv.trans_le hR), hL.trans (le_abs_self _), hR.trans (le_abs_self _)⟩
    · have h := candidateCenter_gap hd hgt second
      rw [hgap] at h
      have hL : v ≤ -L i := by dsimp [L, c]; linarith
      have hR : v ≤ -R i := by dsimp [R, c]; linarith
      exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), hL.trans (neg_le_abs _), hR.trans (neg_le_abs _)⟩
  have hjmem := Finset.mem_range.mpr hj
  have hleft : idealCandidateValue degree second (c - δ) = (∏ i ∈ s, L i) * (-δ) := by
    rw [idealCandidateValue, prod_map_range]
    change (∏ i ∈ Finset.range degree, L i) = _
    rw [← Finset.prod_erase_mul _ _ hjmem]
    simp [s, L, c]
  have hright : idealCandidateValue degree second (c + δ) = (∏ i ∈ s, R i) * δ := by
    rw [idealCandidateValue, prod_map_range]
    change (∏ i ∈ Finset.range degree, R i) = _
    rw [← Finset.prod_erase_mul _ _ hjmem]
    simp [s, R, c]
  have hp : 0 < (∏ i ∈ s, L i) * (∏ i ∈ s, R i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_pos (fun i hi => (each i hi).1)
  have hcard : s.card = degree - 1 := by simp [s, hjmem, Finset.card_erase_of_mem]
  have hmag (f : Nat → ℚ) (hf : ∀ i ∈ s, v ≤ |f i|) : v ^ (degree - 1) ≤ |∏ i ∈ s, f i| := by
    rw [Finset.abs_prod]
    simpa [hcard] using Finset.prod_le_prod₀ (fun _ _ => hv.le) hf
  change idealCandidateValue degree second (c - δ) * idealCandidateValue degree second (c + δ) < 0 ∧ _
  rw [hleft, hright]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ((∏ i ∈ s, L i) * (∏ i ∈ s, R i)) * -(δ ^ 2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hp (neg_neg_of_pos (pow_pos hδ _))
  · rw [abs_mul, abs_neg, abs_of_pos hδ]
    simpa [v, mul_comm] using mul_le_mul_of_nonneg_left (hmag L fun i hi => (each i hi).2.1) hδ.le
  · rw [abs_mul, abs_of_pos hδ]
    simpa [v, mul_comm] using mul_le_mul_of_nonneg_left (hmag R fun i hi => (each i hi).2.2) hδ.le

theorem candidateCenter_bracket_range {degree j : Nat} (second : Bool) (hj : j < degree)
    {δ : ℚ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / ((4 * degree : Nat) : ℚ)) :
    let c := candidateCenter degree second j
    0 ≤ c - δ ∧ c + δ ≤ 1 := by
  have hd : 0 < degree := by omega
  have hscale : (0 : ℚ) < ((4 * degree : Nat) : ℚ) := by positivity
  have hprod := (le_div_iff₀ hscale).mp hsmall
  have hcenter := candidateCenter_mul hd second j
  have hlo : (1 : ℚ) ≤ ((2 * j + if second then 2 else 1 : Nat) : ℚ) := by
    exact_mod_cast (show 1 ≤ (2 * j + if second then 2 else 1 : Nat) by cases second <;> simp <;> omega)
  have hhi : ((2 * j + if second then 2 else 1 : Nat) : ℚ) + 1 ≤ ((4 * degree : Nat) : ℚ) := by
    exact_mod_cast (show (2 * j + if second then 2 else 1 : Nat) + 1 ≤ 4 * degree by
      cases second <;> simp <;> omega)
  dsimp only
  constructor
  · apply (mul_nonneg_iff_of_pos_right hscale).mp
    rw [sub_mul, hcenter]
    linarith
  · apply (mul_le_mul_iff_of_pos_right hscale).mp
    rw [add_mul, one_mul, hcenter]
    linarith

theorem candidateBracket_signs {degree j : Nat} (second : Bool) (hj : j < degree)
    {δ amplitude error : ℚ} (hδ : 0 < δ) (hsmall : δ ≤ 1 / ((4 * degree : Nat) : ℚ))
    (ha : 0 < amplitude)
    (he : error < amplitude * (δ * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1)))
    (value : ℚ → ℚ)
    (happrox : ∀ z, |z| ≤ 1 → |value z - amplitude * idealCandidateValue degree second z| ≤ error) :
    let center := candidateCenter degree second j
    value (center - δ) * value (center + δ) < 0 := by
  let center := candidateCenter degree second j
  let left := idealCandidateValue degree second (center - δ)
  let right := idealCandidateValue degree second (center + δ)
  obtain ⟨hs, hL, hR⟩ := idealCandidateValue_bracket second hj hδ hsmall
  obtain ⟨hlo, hhi⟩ := candidateCenter_bracket_range second hj hδ.le hsmall
  have hlr : center - δ ≤ center + δ := by linarith
  have hzL : |center - δ| ≤ 1 := by rw [abs_of_nonneg hlo]; exact hlr.trans hhi
  have hzR : |center + δ| ≤ 1 := by rw [abs_of_nonneg (hlo.trans hlr)]; exact hhi
  have hclose (z t : ℚ) (ht : t = idealCandidateValue degree second z)
      (hz : |z| ≤ 1)
      (hm : δ * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1) ≤ |t|) :
      |value z - amplitude * t| < amplitude * |t| := by
    subst t
    exact (happrox z hz).trans_lt (he.trans_le (mul_le_mul_of_nonneg_left hm ha.le))
  have hpos (z t : ℚ) (ht : 0 < t) (hc : |value z - amplitude * t| < amplitude * |t|) : 0 < value z := by
    rw [abs_of_pos ht] at hc
    have h := (abs_lt.mp hc).1
    linarith
  have hneg (z t : ℚ) (ht : t < 0) (hc : |value z - amplitude * t| < amplitude * |t|) : value z < 0 := by
    rw [abs_of_neg ht, mul_neg] at hc
    have h := (abs_lt.mp hc).2
    linarith
  change left * right < 0 at hs
  rcases mul_neg_iff.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact mul_neg_of_pos_of_neg (hpos _ _ hl (hclose _ _ rfl hzL hL)) (hneg _ _ hr (hclose _ _ rfl hzR hR))
  · exact mul_neg_of_neg_of_pos (hneg _ _ hl (hclose _ _ rfl hzL hL)) (hpos _ _ hr (hclose _ _ rfl hzR hR))

theorem candidateInitialBracket_endpoints {degree : Nat} (hd : 0 < degree)
    (width : Nat) (second : Bool) (j radiusBits : Nat) :
    let q := candidateInitialBracket degree width second j radiusBits
    let c := candidateCenter degree second j
    let δ := (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ)
    0 < q.2.2 ∧ q.1 ≤ q.2.1 ∧ (q.1 : ℚ) / q.2.2 = width * (c - δ) ∧
      (q.2.1 : ℚ) / q.2.2 = width * (c + δ) := by
  let s := 4 * degree
  let t := (2 : Nat) ^ radiusBits
  let a := 2 * j + if second then 2 else 1
  have hs : 0 < s := by dsimp [s]; omega
  have ht : 0 < t := Nat.two_pow_pos _
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  refine ⟨Nat.mul_pos hs ht, ?_, ?_, ?_⟩
  · change Int.ofNat width * (Int.ofNat (a * t) - Int.ofNat s) ≤
      Int.ofNat width * (Int.ofNat (a * t) + Int.ofNat s)
    simp only [Int.ofNat_eq_natCast]
    exact Int.mul_le_mul_of_nonneg_left (by have := Int.natCast_nonneg s; omega) (Int.natCast_nonneg width)
  · change ((Int.ofNat width * (Int.ofNat (a * t) - Int.ofNat s) : Int) : ℚ) /
      ((s * t : Nat) : ℚ) = (width : ℚ) * ((a : ℚ) / s - (1 : ℚ) / t)
    simp only [Int.ofNat_eq_natCast]
    push_cast
    field_simp [hs'.ne', ht'.ne']
    <;> ring
  · change ((Int.ofNat width * (Int.ofNat (a * t) + Int.ofNat s) : Int) : ℚ) /
      ((s * t : Nat) : ℚ) = (width : ℚ) * ((a : ℚ) / s + (1 : ℚ) / t)
    simp only [Int.ofNat_eq_natCast]
    push_cast
    field_simp [hs'.ne', ht'.ne']
    <;> ring

theorem candidateInitialBrackets_separated {degree width radiusBits i j : Nat}
    (hd : 0 < degree) (hw : 0 < width) (hij : i < j)
    (hsmall : (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ) < 1 / ((4 * degree : Nat) : ℚ))
    (second : Bool) :
    let qi := candidateInitialBracket degree width second i radiusBits
    let qj := candidateInitialBracket degree width second j radiusBits
    (qi.2.1 : ℚ) / qi.2.2 < (qj.1 : ℚ) / qj.2.2 := by
  obtain ⟨_, _, _, hi⟩ := candidateInitialBracket_endpoints hd width second i radiusBits
  obtain ⟨_, _, hj, _⟩ := candidateInitialBracket_endpoints hd width second j radiusBits
  dsimp only at hi hj ⊢
  rw [hi, hj]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hgap : 2 * (1 / ((4 * degree : Nat) : ℚ)) ≤ candidateCenter degree second j - candidateCenter degree second i := by
    simpa only [div_eq_mul_inv, one_mul] using candidateCenter_gap hd hij second
  linarith

private theorem clearedValue_rationalHorner (x : Int) (den : Nat) (cs : List Int) (hd : 0 < den) :
    (clearedValue x den cs : ℚ) =
      (den : ℚ) ^ cs.length * rationalHorner ((x : ℚ) / den) (cs.map (fun a : Int => (a : ℚ))) := by
  have hden : (den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  induction cs with
  | nil => simp [clearedValue, clearedHorner, rationalHorner]
  | cons a rest ih =>
    rw [clearedValue_cons]
    change ((a * Int.ofNat (den ^ (rest.length + 1)) + x * clearedValue x den rest : Int) : ℚ) =
      (den : ℚ) ^ (rest.length + 1) *
        ((a : ℚ) + ((x : ℚ) / den) * rationalHorner ((x : ℚ) / den) (rest.map (fun b : Int => (b : ℚ))))
    simp only [Int.ofNat_eq_natCast]
    push_cast
    rw [ih, pow_succ]
    field_simp [hden]
    <;> ring

theorem perturbedCandidatePolynomial_validBracket
    {degree width primorial target leading mask n base u v j radiusBits : Nat}
    (hd : 2 ≤ degree) (hj : j < degree) (hw : 0 < width) (hl : 0 < leading)
    (hs : 0 < primorial * target) (hb : 0 < base)
    (hsmall : (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ) ≤ 1 / ((4 * degree : Nat) : ℚ))
    (hmargin :
      (degree : ℚ) * (((primorial * target : Nat) : ℚ) * (base : ℚ)) * (width : ℚ) ^ (degree - 1) +
        ((primorial * target : Nat) : ℚ) * ((width : ℚ) + base) * ((u : ℚ) + (v : ℚ) * width) <
      (leading : ℚ) * (width : ℚ) ^ degree *
        ((1 / ((2 ^ radiusBits : Nat) : ℚ)) * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1)))
    (second : Bool) (slots : List Bool) (localCoeffs : List Int) :
    let step := primorial * target
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let cs := correctedCandidatePolynomial n base step leading slots pre
    validBracket (perturbCandidatePolynomial step base u v cs)
      (candidateInitialBracket degree width second j radiusBits) := by
  let step := primorial * target
  let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
  let cs := correctedCandidatePolynomial n base step leading slots pre
  let out := perturbCandidatePolynomial step base u v cs
  let q := candidateInitialBracket degree width second j radiusBits
  let δ := (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ)
  let value := fun z : ℚ => rationalHorner ((width : ℚ) * z) (out.map (fun a : Int => (a : ℚ)))
  have hwq : (1 : ℚ) ≤ width := by exact_mod_cast hw
  have hlt := candidateBracket_signs second hj (δ := δ) (by dsimp [δ]; positivity)
    hsmall (by positivity) hmargin value (by
      intro z hz
      have hx : |(width : ℚ) * z| ≤ width := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg width)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg width)
      have h := perturbedCandidatePolynomial_eval_error (mask := mask) (n := n) (leading := leading) (width := width)
        (u := u) (v := v) hd hs hb second slots localCoeffs ((width : ℚ) * z) width hx hwq
      dsimp only at h
      rw [candidateTemplate_rationalHorner (by omega : 0 < degree)] at h
      exact h)
  obtain ⟨hden, horder, hlo, hhi⟩ := candidateInitialBracket_endpoints (by omega : 0 < degree) width second j radiusBits
  have hcL := clearedValue_rationalHorner q.1 q.2.2 out hden
  have hcR := clearedValue_rationalHorner q.2.1 q.2.2 out hden
  change (q.1 : ℚ) / q.2.2 = _ at hlo
  change (q.2.1 : ℚ) / q.2.2 = _ at hhi
  rw [hlo] at hcL
  rw [hhi] at hcR
  have hp : (0 : ℚ) < (q.2.2 : ℚ) ^ out.length := by
    exact pow_pos (by exact_mod_cast hden) _
  change value (candidateCenter degree second j - δ) * value (candidateCenter degree second j + δ) < 0 at hlt
  change validBracket out q
  refine ⟨hden, horder, Or.inr ?_⟩
  rcases mul_neg_iff.mp hlt with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · exact Or.inr ⟨by exact_mod_cast (hcL.symm ▸ mul_pos hp hpos),
      by exact_mod_cast (hcR.symm ▸ mul_neg_of_pos_of_neg hp hneg)⟩
  · exact Or.inl ⟨by exact_mod_cast (hcL.symm ▸ mul_neg_of_pos_of_neg hp hneg),
      by exact_mod_cast (hcR.symm ▸ mul_pos hp hpos)⟩

/-- A uniform margin certifies the entire ordered list and lets bisection
proceed for every root of this candidate field. -/
theorem perturbedCandidatePolynomial_refineBrackets
    {degree width primorial target leading mask n base u v radiusBits : Nat}
    (hd : 2 ≤ degree) (hw : 0 < width) (hl : 0 < leading)
    (hs : 0 < primorial * target) (hb : 0 < base)
    (hsmall : (1 : ℚ) / ((2 ^ radiusBits : Nat) : ℚ) ≤ 1 / ((4 * degree : Nat) : ℚ))
    (hmargin :
      (degree : ℚ) * (((primorial * target : Nat) : ℚ) * (base : ℚ)) * (width : ℚ) ^ (degree - 1) +
        ((primorial * target : Nat) : ℚ) * ((width : ℚ) + base) * ((u : ℚ) + (v : ℚ) * width) <
      (leading : ℚ) * (width : ℚ) ^ degree *
        ((1 / ((2 ^ radiusBits : Nat) : ℚ)) * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1)))
    (second : Bool) (slots refineSlots : List Bool) (localCoeffs : List Int) :
    let step := primorial * target
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let cs := correctedCandidatePolynomial n base step leading slots pre
    let out := perturbCandidatePolynomial step base u v cs
    let qs := candidateInitialBrackets degree width second radiusBits
    refineRootBrackets out refineSlots qs = some (qs.map (refineDyadicBracket out refineSlots)) := by
  dsimp only
  apply refineRootBrackets_of_valid
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact perturbedCandidatePolynomial_validBracket (mask := mask) (n := n)
    hd (List.mem_range.mp hj) hw hl hs hb hsmall hmargin second slots localCoeffs

/-- The search schedule can discharge the analytic margin using integer
bounds on its coefficient box, amplitude, and bracket precision. -/
theorem candidateBracket_margin_of_caps
    {degree width step base leading u v radiusBits budget guard : Nat}
    (hd : 0 < degree) (hw : 0 < width) (hl : 0 < leading)
    (hdegree : degree * width ^ (degree - 1) ≤ budget)
    (hbase : 4 * width ≤ base) (hbox : u + v * width ≤ 4 * budget)
    (hamplitude : 6 * guard * step * base * budget ≤ leading * width ^ degree)
    (hprecision : 2 ^ radiusBits * (4 * degree) ^ (degree - 1) < guard) :
    (degree : ℚ) * ((step : ℚ) * (base : ℚ)) * (width : ℚ) ^ (degree - 1) +
        (step : ℚ) * ((width : ℚ) + base) * ((u : ℚ) + (v : ℚ) * width) <
      (leading : ℚ) * (width : ℚ) ^ degree *
        ((1 / ((2 ^ radiusBits : Nat) : ℚ)) * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1)) := by
  let W := (width : ℚ)
  let S := (step : ℚ)
  let B := (base : ℚ)
  let U := (budget : ℚ)
  let K := (guard : ℚ)
  let A := (leading : ℚ) * W ^ degree
  have hK : 0 < K := by
    have hp : 0 < guard := Nat.zero_lt_of_lt hprecision
    dsimp only [K]
    exact_mod_cast hp
  have hA : 0 < A := by dsimp [A, W]; positivity
  have hdeg : (degree : ℚ) * W ^ (degree - 1) ≤ U := by dsimp only [W, U]; exact_mod_cast hdegree
  have hb : 4 * W ≤ B := by dsimp only [W, B]; exact_mod_cast hbase
  have hb' : W + B ≤ 5 * B / 4 := by linarith
  have hbox' : (u : ℚ) + (v : ℚ) * W ≤ 4 * U := by dsimp only [W, U]; exact_mod_cast hbox
  have hround : (degree : ℚ) * (S * B) * W ^ (degree - 1) ≤ S * B * U := by
    calc
      _ = S * B * ((degree : ℚ) * W ^ (degree - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdeg (by positivity)
  have hpert : S * (W + B) * ((u : ℚ) + (v : ℚ) * W) ≤ 5 * (S * B * U) := by
    calc
      _ ≤ S * (5 * B / 4) * (4 * U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb' (by positivity)) hbox' (by positivity) (by positivity)
      _ = _ := by ring
  have hc : 6 * (S * B * U) ≤ A / K := by
    apply (le_div_iff₀ hK).mpr
    have h : (6 : ℚ) * K * S * B * U ≤ A := by dsimp only [K, S, B, U, A, W]; exact_mod_cast hamplitude
    convert h using 1 <;> ring
  have hden : (0 : ℚ) < ((2 ^ radiusBits : Nat) : ℚ) * ((4 * degree : Nat) : ℚ) ^ (degree - 1) := by
    positivity
  have hs : ((2 ^ radiusBits : Nat) : ℚ) * ((4 * degree : Nat) : ℚ) ^ (degree - 1) < K := by
    dsimp only [K]
    exact_mod_cast hprecision
  have hr : 1 / K < (1 / ((2 ^ radiusBits : Nat) : ℚ)) * (1 / ((4 * degree : Nat) : ℚ)) ^ (degree - 1) := by
    rw [one_div_pow, one_div_mul_one_div]
    exact one_div_lt_one_div_of_lt hden hs
  change (degree : ℚ) * (S * B) * W ^ (degree - 1) + S * (W + B) * ((u : ℚ) + (v : ℚ) * W) < _
  calc
    _ ≤ S * B * U + 5 * (S * B * U) := add_le_add hround hpert
    _ = 6 * (S * B * U) := by ring
    _ ≤ A / K := hc
    _ < _ := by simpa [div_eq_mul_inv, one_div] using mul_lt_mul_of_pos_left hr hA

theorem factoringBracket_radius_lt {bits : Nat} (hb : 0 < bits) :
    (1 : ℚ) / ((2 ^ factoringBracketBits bits : Nat) : ℚ) <
      1 / ((4 * factoringDegree bits : Nat) : ℚ) := by
  have hpos : (0 : ℚ) < ((4 * factoringDegree bits : Nat) : ℚ) := by
    have := factoringDegree_pos hb
    positivity
  have hlt : ((4 * factoringDegree bits : Nat) : ℚ) < ((2 ^ factoringBracketBits bits : Nat) : ℚ) := by
    exact_mod_cast (factoringBracket_scale hb).1
  exact one_div_lt_one_div_of_lt hpos hlt

/-- The integer size caps certify every initial bracket of a constructed field. -/
theorem factoringInitialBrackets_valid_of_caps
    {n primorial target leading mask u v budget : Nat}
    (hd : 2 ≤ factoringDegree (factoringLog n)) (hstep : 0 < primorial * target)
    (hleading : 0 < leading)
    (hcaps : let bits := factoringLog n
      let degree := factoringDegree bits
      let width := factoringWidth bits
      let base := factoringRootBase n
      degree * width ^ (degree - 1) ≤ budget ∧
        4 * width ≤ base ∧ u + v * width ≤ 4 * budget ∧
        6 * factoringGuard bits * (primorial * target) * base * budget ≤ leading * width ^ degree)
    (second : Bool) (slots : List Bool) (localCoeffs : List Int) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    let width := factoringWidth bits
    let base := factoringRootBase n
    let step := primorial * target
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let cs := correctedCandidatePolynomial n base step leading slots pre
    let out := perturbCandidatePolynomial step base u v cs
    ∀ q ∈ candidateInitialBrackets degree width second (factoringBracketBits bits), validBracket out q := by
  let bits := factoringLog n
  let degree := factoringDegree bits
  let width := factoringWidth bits
  let base := factoringRootBase n
  have hbits : 0 < bits := by simp [bits, factoringLog]
  have hw : 0 < width := Nat.two_pow_pos _
  have hb : 0 < base := by simp [base, factoringRootBase]
  obtain ⟨he, hbase, hbox, hamp⟩ := hcaps
  have hdpos : 0 < degree := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have hm := candidateBracket_margin_of_caps (radiusBits := factoringBracketBits bits)
    hdpos hw hleading he hbase hbox hamp (factoringBracket_scale hbits).2
  dsimp only
  intro q hq
  unfold candidateInitialBrackets at hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact perturbedCandidatePolynomial_validBracket (n := n) (mask := mask) hd (List.mem_range.mp hj)
    hw hleading hstep hb (factoringBracket_radius_lt hbits).le hm second slots localCoeffs

theorem factoringCandidateFields_exists {n target : Nat} (p : Perturbation)
    (htarget : target ∈ factoringTargetPrimes (factoringLog n)) :
    ∃ fields, factoringCandidateFields n target p = some fields := by
  unfold factoringCandidateFields
  apply constructCandidatePolynomials_exists
  · exact factoringDegree_pos (by simp [factoringLog])
  · exact (mem_factoringTargetPrimes.mp htarget).1

theorem factoringCandidateFields_rationalFields
    {n target : Nat} {p : Perturbation} {fields : List Int × List Int}
    (hd : 3 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hfields : factoringCandidateFields n target p = some fields) (second : Bool) :
    let f := polynomialOfCoefficients (if second then fields.2 else fields.1)
    f.natDegree = factoringDegree (factoringLog n) ∧ Irreducible (f.map (Int.castRingHom Rat)) := by
  have hb : 0 < factoringLog n := by simp [factoringLog]
  have htwo : 2 ≤ factoringDegree (factoringLog n) := by omega
  have hP := factoringPrimorial_even htwo
  have hco := (factoringTarget_coprime_primorial hb htarget).symm
  have hodd := Nat.coprime_two_left.mpr (factoringPrimorial_half_odd htwo)
  have hlead := ZMod.natCast_eq_one_iff_odd.mpr (factoringLeadingCoefficient_odd htwo)
  obtain ⟨_, hslotsP, hslotsT⟩ := factoringCandidateSlots_bounds n target
  unfold factoringCandidateFields at hfields
  exact constructCandidatePolynomials_rationalFields hd (factoringPrimorial_half_pos htwo)
    (mem_factoringTargetPrimes.mp htarget).1.pos hP hodd hco hslotsP hslotsT hlead hfields second

/-- For the large-degree branch, each constructed field has valid coarse brackets. -/
theorem factoringCandidateFields_initialBrackets_valid
    {n target : Nat} {p : Perturbation} {out : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (hout : factoringCandidateFields n target p = some out)
    (second : Bool) :
    let bits := factoringLog n
    ∀ q ∈ candidateInitialBrackets (factoringDegree bits) (factoringWidth bits) second (factoringBracketBits bits),
      validBracket (if second then out.2 else out.1) q := by
  let bits := factoringLog n
  let degree := factoringDegree bits
  let width := factoringWidth bits
  let base := factoringRootBase n
  let P := factoringPrimorial degree
  let leading := factoringLeadingCoefficient n
  let slots := factoringCandidateSlots n target
  change constructCandidatePolynomials n base degree width P target leading slots p = some out at hout
  cases hm : candidateBinaryMask degree with
  | none => simp [constructCandidatePolynomials, hm, Bind.bind, Option.bind] at hout
  | some mask =>
    cases hl : candidateLocalPolynomials degree target base leading with
    | none => simp [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind] at hout
    | some localCoeffs =>
      have he : candidatePolynomialsFromResidues n base degree width P target leading mask slots
          localCoeffs.1 localCoeffs.2 p = out := by
        simpa [constructCandidatePolynomials, hm, hl, Bind.bind, Option.bind, Pure.pure] using hout
      rw [← he]
      have hd : 2 ≤ degree := by change 10004 ≤ degree at hlarge; omega
      have hstep : 0 < P * target :=
        Nat.mul_pos (factoringPrimorial_pos degree) (mem_factoringTargetPrimes.mp htarget).1.pos
      have hleading : 0 < leading := factoringLeadingCoefficient_pos hd
      have hbudget := factoringBracketBudget_eval bits
      have hbase := factoringWidth_four_le_rootBase hn hlarge
      have hamp := factoringLeadingCoefficient_target_amplitude hd htarget
      cases second
      · exact factoringInitialBrackets_valid_of_caps (mask := mask) hd hstep hleading
          ⟨hbudget, hbase, factoringCoefficientBox_side_bound hbox false, hamp⟩ false slots localCoeffs.1
      · exact factoringInitialBrackets_valid_of_caps (mask := mask) hd hstep hleading
          ⟨hbudget, hbase, factoringCoefficientBox_side_bound hbox true, hamp⟩ true slots localCoeffs.2

/-- Bisection returns one refined bracket for each degree of the field. -/
theorem factoringCandidateFields_refineBrackets
    {n target : Nat} {p : Perturbation} {out : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (hout : factoringCandidateFields n target p = some out)
    (second : Bool) (precision : List Bool) :
    ∃ brackets, factoringRefinedBrackets n (if second then out.2 else out.1) second precision = some brackets ∧
      brackets.length = factoringDegree (factoringLog n) := by
  have hv := factoringCandidateFields_initialBrackets_valid hn hlarge htarget hbox hout second
  unfold factoringRefinedBrackets
  exact ⟨_, refineRootBrackets_of_valid precision _ hv, by simp⟩

theorem factoringCandidateFieldsOrDivisor_exists {n target : Nat} (p : Perturbation)
    (htarget : target ∈ factoringTargetPrimes (factoringLog n)) :
    ∃ out, factoringCandidateFieldsOrDivisor n target p = some out := by
  cases hg : properGcd n (factoringCRTModulus n target) with
  | some d => exact ⟨.inl d, by simp [factoringCandidateFieldsOrDivisor, hg]⟩
  | none =>
    obtain ⟨fields, hf⟩ := factoringCandidateFields_exists p htarget
    exact ⟨.inr fields, by simp [factoringCandidateFieldsOrDivisor, hg, hf]⟩

/-- A field result from the fixed candidate stage supplies the common
modular root, rational irreducibility, and the real-root brackets. -/
theorem factoringCandidateFieldsOrDivisor_fields_spec
    {n target : Nat} {p : Perturbation} {fields : List Int × List Int}
    (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (h : factoringCandidateFieldsOrDivisor n target p = some (.inr fields))
    (second : Bool) (precision : List Bool) :
    let d := factoringDegree (factoringLog n)
    let cs := if second then fields.2 else fields.1
    let f := polynomialOfCoefficients cs
    (Int.ofNat n ∣ f.eval (Int.ofNat (factoringRootBase n))) ∧
      f.natDegree = d ∧ Irreducible (f.map (Int.castRingHom Rat)) ∧
      ∃ brackets, factoringRefinedBrackets n cs second precision = some brackets ∧ brackets.length = d := by
  obtain ⟨hcop, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn hlarge htarget h
  have hroot := factoringCandidateFields_root hn hcop hfields
  obtain ⟨hd, hirred⟩ := factoringCandidateFields_rationalFields (by omega) htarget hfields second
  refine ⟨?_, hd, hirred, factoringCandidateFields_refineBrackets hn hlarge htarget hbox hfields second precision⟩
  rw [polynomialOfCoefficients_eval]
  cases second
  · exact hroot.1
  · exact hroot.2

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

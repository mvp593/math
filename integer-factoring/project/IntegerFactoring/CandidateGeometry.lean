/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PreliminaryCoefficientAccuracy

namespace IntegerFactoring

/-- The rational template below the leading coefficient, using the exact
integer numerator list consumed by the rounding code. -/
def candidateTemplateLow (degree width leading : Nat) (second : Bool) : List ℚ :=
  (List.range degree).map fun j =>
    ((Int.ofNat leading * (targetTemplateNumerators degree width second)[j]?.getD 0 : Int) : ℚ) /
      ((4 * degree : Nat) ^ degree : Nat)

theorem preliminaryCandidateCoefficients_error {degree width primorial target leading mask j : Nat}
    (hs : 0 < primorial * target) (hj : j < degree) (second : Bool) (slots : List Bool) (localCoeffs : List Int) :
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let ideal := candidateTemplateLow degree width leading second
    |(pre[j]?.getD 0 : ℚ) - ideal[j]?.getD 0| ≤ ((primorial * target : Nat) : ℚ) / 2 := by
  simp only [preliminaryCandidateCoefficients, candidateTemplateLow, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  unfold preliminaryCandidateCoefficient
  exact nearestResidue_error hs (Nat.pow_pos (by omega)) _ _

theorem correctLowCoefficients_error {base : Nat} (hb : 0 < base) (step t : Nat) (low : List Int) (j : Nat) :
    |((correctLowCoefficients base step t low)[j]?.getD 0 : ℚ) - (low[j]?.getD 0 : ℚ)| ≤
      (step : ℚ) * ((base - 1 : Nat) : ℚ) := by
  induction low generalizing t j with
  | nil => simp [correctLowCoefficients, mul_nonneg]
  | cons a low ih =>
    cases j with
    | zero =>
      change |((a - Int.ofNat step * Int.ofNat (t % base) : Int) : ℚ) - (a : ℚ)| ≤ _
      simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have hprod : 0 ≤ (step : ℚ) * ((t % base : Nat) : ℚ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hprod]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show t % base ≤ base - 1 by
        have := Nat.mod_lt t hb
        omega)) (Nat.cast_nonneg step)
    | succ j => exact ih (t / base) j

def rationalHorner (x : ℚ) (cs : List ℚ) (seed : ℚ := 0) : ℚ :=
  cs.foldr (fun a tail => a + x * tail) seed

/-- A common final accumulator cancels from the difference. The exponent is
the highest degree among the differing coefficients. -/
private theorem rationalHorner_error (x M E : ℚ) (hx : |x| ≤ M) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (cs ds : List ℚ) (hlen : cs.length = ds.length)
    (hcoeff : ∀ j < cs.length, |cs[j]?.getD 0 - ds[j]?.getD 0| ≤ E) (seed : ℚ) :
    |rationalHorner x cs seed - rationalHorner x ds seed| ≤
      (cs.length : ℚ) * E * M ^ (cs.length - 1) := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [rationalHorner]
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases ds with
    | nil => simp at hlen
    | cons b bs =>
      have hab : |a - b| ≤ E := hcoeff 0 (by simp)
      have htail : |rationalHorner x as seed - rationalHorner x bs seed| ≤
          (as.length : ℚ) * E * M ^ (as.length - 1) := by
        apply ih bs (by simpa using hlen)
        intro j hj
        exact hcoeff (j + 1) (by simpa using hj)
      cases as with
      | nil =>
        have hbs : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
        subst bs
        change |a + x * seed - (b + x * seed)| ≤ _
        rw [show a + x * seed - (b + x * seed) = a - b by ring]
        simpa using hab
      | cons c rest =>
        let k := (c :: rest).length
        have hk : 0 < k := by simp [k]
        let diff := rationalHorner x (c :: rest) seed - rationalHorner x bs seed
        change |a + x * rationalHorner x (c :: rest) seed - (b + x * rationalHorner x bs seed)| ≤ _
        have hdecomp : a + x * rationalHorner x (c :: rest) seed -
            (b + x * rationalHorner x bs seed) = (a - b) + x * diff := by dsimp [diff]; ring
        rw [hdecomp]
        have hpow : 1 ≤ M ^ k := one_le_pow₀ hM
        have htail' : |diff| ≤ (k : ℚ) * E * M ^ (k - 1) := htail
        have hmul := mul_le_mul hx htail' (abs_nonneg _) (by linarith : 0 ≤ M)
        rw [← mul_assoc M, mul_comm M ((k : ℚ) * E), mul_assoc, ← pow_succ', Nat.sub_add_cancel hk] at hmul
        have hout : |a - b| + |x| * |diff| ≤ E * M ^ k + ((k : ℚ) * E) * M ^ k :=
          add_le_add (hab.trans (le_mul_of_one_le_right hE hpow)) hmul
        change _ ≤ ((k + 1 : Nat) : ℚ) * E * M ^ k
        calc
          |a - b + x * diff| ≤ |a - b| + |x| * |diff| := by simpa only [abs_mul] using abs_add_le (a - b) (x * diff)
          _ ≤ E * M ^ k + ((k : ℚ) * E) * M ^ k := hout
          _ = _ := by push_cast; ring

/-- The unperturbed polynomial differs from the rational template by at most
one base digit times the CRT modulus per low coefficient. -/
theorem correctedCandidatePolynomial_eval_error
    {degree width primorial target leading mask n base : Nat}
    (hs : 0 < primorial * target) (hb : 0 < base) (second : Bool) (slots : List Bool) (localCoeffs : List Int)
    (x M : ℚ) (hx : |x| ≤ M) (hM : 1 ≤ M) :
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let cs := correctedCandidatePolynomial n base (primorial * target) leading slots pre
    let ideal := candidateTemplateLow degree width leading second ++ [(leading : ℚ)]
    |rationalHorner x (cs.map (fun a : Int => (a : ℚ))) - rationalHorner x ideal| ≤
      (degree : ℚ) * (((primorial * target : Nat) : ℚ) * (base : ℚ)) * M ^ (degree - 1) := by
  let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
  let step := primorial * target
  let y := polynomialValue (Int.ofNat base) (pre ++ [Int.ofNat leading])
  let t := (((binaryBezout step n slots).1 * y) % Int.ofNat n).toNat
  let low := correctLowCoefficients base step t pre
  let actual := low.map (fun a : Int => (a : ℚ))
  let ideal := candidateTemplateLow degree width leading second
  have hpre : pre.length = degree := preliminaryCandidateCoefficients_length ..
  have hlen : actual.length = degree := by
    simp only [actual, List.length_map, low, correctLowCoefficients_length, hpre]
  have hi : ideal.length = degree := by simp [ideal, candidateTemplateLow]
  have hcoeff (j : Nat) (hj : j < actual.length) :
      |actual[j]?.getD 0 - ideal[j]?.getD 0| ≤ (step : ℚ) * (base : ℚ) := by
    have hj' : j < degree := hlen ▸ hj
    have hcast : actual[j]?.getD 0 = (low[j]?.getD 0 : ℚ) := by
      simp only [actual, List.getElem?_map]
      cases low[j]? <;> simp
    rw [hcast]
    have hround := preliminaryCandidateCoefficients_error (width := width) (leading := leading)
      (mask := mask) hs hj' second slots localCoeffs
    have hcorr := correctLowCoefficients_error hb step t pre j
    have hbase : ((base - 1 : Nat) : ℚ) + 1 = (base : ℚ) := by exact_mod_cast (show base - 1 + 1 = base by omega)
    have hhalf : (step : ℚ) / 2 ≤ step := by linarith [Nat.cast_nonneg (α := ℚ) step]
    calc
      _ ≤ |(low[j]?.getD 0 : ℚ) - (pre[j]?.getD 0 : ℚ)| + |(pre[j]?.getD 0 : ℚ) - ideal[j]?.getD 0| :=
        abs_sub_le _ _ _
      _ ≤ (step : ℚ) * ((base - 1 : Nat) : ℚ) + step := add_le_add hcorr (hround.trans hhalf)
      _ = _ := by rw [← hbase]; ring
  have h := rationalHorner_error x M ((step : ℚ) * base) hx hM (by positivity)
    actual ideal (hlen.trans hi.symm) hcoeff (leading : ℚ)
  change |rationalHorner x ((low ++ [Int.ofNat leading]).map (fun a : Int => (a : ℚ))) -
    rationalHorner x (ideal ++ [(leading : ℚ)])| ≤ _
  simpa only [List.map_append, List.map_singleton, Int.ofNat_eq_natCast, Int.cast_natCast, rationalHorner,
    List.foldr_append, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, hlen] using h

theorem perturbCandidatePolynomial_rationalHorner (step base u v : Nat) (cs : List Int)
    (hlen : 3 ≤ cs.length) (x : ℚ) :
    rationalHorner x ((perturbCandidatePolynomial step base u v cs).map (fun a : Int => (a : ℚ))) =
      rationalHorner x (cs.map (fun a : Int => (a : ℚ))) +
        (step : ℚ) * (x - base) * ((u : ℚ) + (v : ℚ) * x) := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hlen
  · omega
  · omega
  · omega
  · simp only [perturbCandidatePolynomial, List.map_cons, rationalHorner, List.foldr_cons]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring

private theorem rationalHorner_multiplyLinear (scale root prev : Int) (cs : List Int) (x : ℚ) :
    rationalHorner x ((multiplyLinear scale root prev cs).map (fun a : Int => (a : ℚ))) =
      (scale : ℚ) * (prev : ℚ) + ((scale : ℚ) * x - (root : ℚ)) *
        rationalHorner x (cs.map (fun a : Int => (a : ℚ))) := by
  induction cs generalizing prev with
  | nil => simp [multiplyLinear, rationalHorner]
  | cons a cs ih =>
    change ((scale * prev - root * a : Int) : ℚ) +
      x * rationalHorner x ((multiplyLinear scale root a cs).map (fun z : Int => (z : ℚ))) =
      (scale : ℚ) * prev + ((scale : ℚ) * x - root) *
        ((a : ℚ) + x * rationalHorner x (cs.map (fun z : Int => (z : ℚ))))
    rw [ih]
    push_cast
    ring

private theorem rationalHorner_linearProduct (scale : Int) (roots : List Int) (x : ℚ) :
    rationalHorner x ((linearProduct scale roots).map (fun a : Int => (a : ℚ))) =
      (roots.map (fun r : Int => (scale : ℚ) * x - (r : ℚ))).prod := by
  have h (seed : List Int) :
      rationalHorner x ((roots.foldl (fun cs r => multiplyLinear scale r 0 cs) seed).map
        (fun a : Int => (a : ℚ))) =
      (roots.map (fun r : Int => (scale : ℚ) * x - (r : ℚ))).prod *
        rationalHorner x (seed.map (fun a : Int => (a : ℚ))) := by
    induction roots generalizing seed with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, ih, rationalHorner_multiplyLinear, Int.cast_zero, mul_zero, zero_add,
        List.map_cons, List.prod_cons]
      ac_rfl
  simpa [linearProduct, rationalHorner] using h [1]

private theorem rationalHorner_scale (x f : ℚ) (cs : List ℚ) :
    rationalHorner x (cs.map (f * ·)) = f * rationalHorner x cs := by
  induction cs with
  | nil => simp [rationalHorner]
  | cons a cs ih =>
    change f * a + x * rationalHorner x (cs.map (f * ·)) =
      f * (a + x * rationalHorner x cs)
    rw [ih]
    ring

/-- The normalized center used for the j-th template root. -/
def candidateCenter (degree : Nat) (second : Bool) (j : Nat) : ℚ :=
  ((2 * j + if second then 2 else 1 : Nat) : ℚ) / ((4 * degree : Nat) : ℚ)

/-- The rational template is the desired product evaluated at the input scale. -/
theorem candidateTemplate_rationalHorner {degree : Nat} (hd : 0 < degree) (width leading : Nat)
    (second : Bool) (z : ℚ) :
    rationalHorner ((width : ℚ) * z) (candidateTemplateLow degree width leading second ++ [(leading : ℚ)]) =
      (leading : ℚ) * (width : ℚ) ^ degree *
        ((List.range degree).map (fun j => z - candidateCenter degree second j)).prod := by
  let scale := 4 * degree
  let roots := (List.range degree).map (fun j => Int.ofNat (width * (2 * j + if second then 2 else 1)))
  let ints := targetTemplateNumerators degree width second
  have hroots : roots.length = degree := by simp [roots]
  obtain ⟨hlen, hlast⟩ := linearProduct_shape (Int.ofNat scale) roots
  rw [hroots] at hlen hlast
  change ints.length = degree + 1 at hlen
  change ints[degree]? = _ at hlast
  have hscale : (0 : ℚ) < scale := by dsimp [scale]; positivity
  let f := (leading : ℚ) / ((scale : ℚ) ^ degree)
  have hlist : candidateTemplateLow degree width leading second ++ [(leading : ℚ)] =
      (ints.map (fun a : Int => (a : ℚ))).map (f * ·) := by
    apply List.ext_getElem?
    intro j
    rcases lt_trichotomy j degree with hj | heq | hj
    · have hj' : j < (candidateTemplateLow degree width leading second).length := by
        simpa [candidateTemplateLow] using hj
      rw [List.getElem?_append_left hj']
      simp only [candidateTemplateLow, List.getElem?_map, List.getElem?_range hj, Option.map_some]
      change some (((Int.ofNat leading * ints[j]?.getD 0 : Int) : ℚ) / ((scale ^ degree : Nat) : ℚ)) = _
      cases he : ints[j]? with
      | none => exact (Nat.not_le_of_gt (by omega : j < ints.length) (List.getElem?_eq_none_iff.mp he)).elim
      | some a =>
        simp only [Option.getD_some, Option.map_some, Option.some.injEq, f, Int.ofNat_eq_natCast]
        push_cast
        ring
    · subst j
      have hpre : (candidateTemplateLow degree width leading second).length = degree := by simp [candidateTemplateLow]
      rw [List.getElem?_append_right hpre.le, hpre, Nat.sub_self]
      simp only [List.getElem?_cons_zero, List.getElem?_map, hlast, Option.map_some, Option.some.injEq, f,
        Int.ofNat_eq_natCast]
      push_cast
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hscale.ne')).symm
    · have hpre : (candidateTemplateLow degree width leading second).length = degree := by simp [candidateTemplateLow]
      rw [List.getElem?_eq_none (by simpa [hpre] using hj), List.getElem?_eq_none (by simpa [hlen] using hj)]
  rw [hlist, rationalHorner_scale]
  change f * rationalHorner _ ((linearProduct (Int.ofNat scale) roots).map (fun a : Int => (a : ℚ))) = _
  rw [rationalHorner_linearProduct]
  have hfactor (j : Nat) :
      (Int.ofNat scale : ℚ) * ((width : ℚ) * z) -
          (Int.ofNat (width * (2 * j + if second then 2 else 1)) : ℚ) =
        ((scale : ℚ) * (width : ℚ)) * (z - candidateCenter degree second j) := by
    simp only [candidateCenter, ← show scale = 4 * degree from rfl, Int.ofNat_eq_natCast]
    push_cast
    field_simp [hscale.ne']
    <;> ring
  have hprod (js : List Nat) :
      (js.map (fun j => ((scale : ℚ) * (width : ℚ)) * (z - candidateCenter degree second j))).prod =
        ((scale : ℚ) * (width : ℚ)) ^ js.length *
          (js.map (fun j => z - candidateCenter degree second j)).prod := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
      ac_rfl
  simp only [roots, List.map_map]
  change f * ((List.range degree).map (fun j => (Int.ofNat scale : ℚ) * ((width : ℚ) * z) -
    (Int.ofNat (width * (2 * j + if second then 2 else 1)) : ℚ))).prod = _
  simp only [hfactor, hprod, List.length_range, f, mul_pow]
  field_simp [pow_ne_zero _ hscale.ne']
  <;> ring

set_option maxHeartbeats 600000 in
/-- Evaluation error for a corrected and perturbed candidate at points
whose absolute value is at most M. -/
theorem perturbedCandidatePolynomial_eval_error
    {degree width primorial target leading mask n base u v : Nat}
    (hd : 2 ≤ degree) (hs : 0 < primorial * target) (hb : 0 < base)
    (second : Bool) (slots : List Bool) (localCoeffs : List Int)
    (x M : ℚ) (hx : |x| ≤ M) (hM : 1 ≤ M) :
    let step := primorial * target
    let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
    let cs := correctedCandidatePolynomial n base step leading slots pre
    let out := perturbCandidatePolynomial step base u v cs
    let ideal := candidateTemplateLow degree width leading second ++ [(leading : ℚ)]
    |rationalHorner x (out.map (fun a : Int => (a : ℚ))) - rationalHorner x ideal| ≤
      (degree : ℚ) * ((step : ℚ) * (base : ℚ)) * M ^ (degree - 1) +
        (step : ℚ) * (M + base) * ((u : ℚ) + (v : ℚ) * M) := by
  let step := primorial * target
  let pre := preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs
  let cs := correctedCandidatePolynomial n base step leading slots pre
  let ideal := candidateTemplateLow degree width leading second ++ [(leading : ℚ)]
  change |rationalHorner x ((perturbCandidatePolynomial step base u v cs).map (fun a : Int => (a : ℚ))) -
    rationalHorner x ideal| ≤ _
  have hlen : 3 ≤ cs.length := by
    have he : cs.length = degree + 1 := by
      simp only [cs, correctedCandidatePolynomial, List.length_append, List.length_singleton,
        correctLowCoefficients_length, pre, preliminaryCandidateCoefficients_length]
    omega
  rw [perturbCandidatePolynomial_rationalHorner _ _ _ _ _ hlen]
  have hcorr := correctedCandidatePolynomial_eval_error (n := n) (mask := mask) (degree := degree) (width := width)
    (leading := leading) hs hb second slots localCoeffs x M hx hM
  have h1 : |x - (base : ℚ)| ≤ M + base := by
    have h : |x - (base : ℚ)| ≤ |x| + (base : ℚ) := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) base)] using
        abs_add_le x (-(base : ℚ))
    exact h.trans (add_le_add hx (le_refl _))
  have h2 : |(u : ℚ) + (v : ℚ) * x| ≤ (u : ℚ) + (v : ℚ) * M := by
    calc
      _ ≤ |(u : ℚ)| + |(v : ℚ) * x| := abs_add_le _ _
      _ = (u : ℚ) + (v : ℚ) * |x| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u), abs_of_nonneg (Nat.cast_nonneg v)]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg v))
  have hpert : |(step : ℚ) * (x - base) * ((u : ℚ) + (v : ℚ) * x)| ≤
      (step : ℚ) * (M + base) * ((u : ℚ) + (v : ℚ) * M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg step)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg step)) h2 (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg step) (by linarith [Nat.cast_nonneg (α := ℚ) base]))
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hcorr hpert)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

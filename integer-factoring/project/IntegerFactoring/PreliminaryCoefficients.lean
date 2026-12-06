/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateConstruction
import IntegerFactoring.DyadicLogs

namespace IntegerFactoring

/-- Multiply an ascending coefficient list by `scale * X - root`. The
carry is the preceding coefficient of the old polynomial. -/
def multiplyLinear (scale root : Int) : Int → List Int → List Int
  | prev, [] => [scale * prev]
  | prev, a :: rest => (scale * prev - root * a) :: multiplyLinear scale root a rest

theorem multiplyLinear_value (scale root x prev : Int) (xs : List Int) :
    polynomialValue x (multiplyLinear scale root prev xs) =
      scale * prev + (scale * x - root) * polynomialValue x xs := by
  induction xs generalizing prev with
  | nil => simp [multiplyLinear, polynomialValue]
  | cons a as ih =>
    change scale * prev - root * a + x * polynomialValue x (multiplyLinear scale root a as) =
      scale * prev + (scale * x - root) * (a + x * polynomialValue x as)
    rw [ih]
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
    have ha : x * (scale * a) = scale * x * a := by ac_rfl
    have hb : x * (scale * x * polynomialValue x as) = scale * x * (x * polynomialValue x as) := by ac_rfl
    have hc : x * (root * polynomialValue x as) = root * (x * polynomialValue x as) := by ac_rfl
    rw [ha, hb, hc]
    omega

theorem multiplyLinear_length (scale root prev : Int) (xs : List Int) :
    (multiplyLinear scale root prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons a as ih => simp [multiplyLinear, ih]

theorem multiplyLinear_height (scale root prev : Int) (xs : List Int) (A B : Nat)
    (hs : scale.natAbs ≤ A) (hr : root.natAbs ≤ A) (hp : prev.natAbs ≤ B)
    (hx : ∀ a ∈ xs, a.natAbs ≤ B) :
    ∀ c ∈ multiplyLinear scale root prev xs, c.natAbs ≤ (2 * A) * B := by
  induction xs generalizing prev with
  | nil =>
    intro c hc
    have he : c = scale * prev := by simpa [multiplyLinear] using hc
    rw [he, Int.natAbs_mul, Nat.two_mul, Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul hs hp) (Nat.le_add_right _ _)
  | cons a as ih =>
    intro c hc
    rw [multiplyLinear] at hc
    have ha := hx a (List.mem_cons.mpr (Or.inl rfl))
    rcases List.mem_cons.mp hc with rfl | hm
    · have hh := Int.natAbs_sub_le (scale * prev) (root * a)
      rw [Int.natAbs_mul, Int.natAbs_mul] at hh
      rw [Nat.two_mul, Nat.add_mul]
      exact Nat.le_trans hh (Nat.add_le_add (Nat.mul_le_mul hs hp) (Nat.mul_le_mul hr ha))
    · exact ih a ha (fun z hz => hx z (List.mem_cons_of_mem _ hz)) c hm

def linearProduct (scale : Int) (roots : List Int) : List Int :=
  roots.foldl (fun xs root => multiplyLinear scale root 0 xs) [1]

theorem linearProduct_value (scale x : Int) (roots : List Int) :
    polynomialValue x (linearProduct scale roots) =
      roots.foldl (fun acc root => (scale * x - root) * acc) 1 := by
  have h (xs : List Int) : polynomialValue x (roots.foldl (fun cs root => multiplyLinear scale root 0 cs) xs) =
      roots.foldl (fun acc root => (scale * x - root) * acc) (polynomialValue x xs) := by
    induction roots generalizing xs with
    | nil => rfl
    | cons root rs ih =>
      simp only [List.foldl_cons, ih, multiplyLinear_value, Int.mul_zero, Int.zero_add]
  simpa [linearProduct, polynomialValue] using h [1]

private theorem multiplyLinear_getLast? (scale root prev : Int) (xs : List Int) {a : Int}
    (ha : xs.getLast? = some a) : (multiplyLinear scale root prev xs).getLast? = some (scale * a) := by
  induction xs generalizing prev with
  | nil => simp at ha
  | cons b xs ih =>
    cases xs with
    | nil =>
      have he : b = a := by simpa using ha
      simp [multiplyLinear, he]
    | cons c cs =>
      have hn : multiplyLinear scale root b (c :: cs) ≠ [] := by simp [multiplyLinear]
      rw [multiplyLinear, List.getLast?_cons_of_ne_nil hn]
      exact ih b (by simpa using ha)

theorem linearProduct_shape (scale : Int) (roots : List Int) :
    (linearProduct scale roots).length = roots.length + 1 ∧
      (linearProduct scale roots)[roots.length]? = some (scale ^ roots.length) := by
  have go (seed : List Int) (a : Int) (hs : seed.getLast? = some a) :
      let out := roots.foldl (fun cs root => multiplyLinear scale root 0 cs) seed
      out.length = roots.length + seed.length ∧ out.getLast? = some (scale ^ roots.length * a) := by
    induction roots generalizing seed a with
    | nil => exact ⟨by simp, by simpa using hs⟩
    | cons r rs ih =>
      obtain ⟨hlen, hlast⟩ := ih _ _ (multiplyLinear_getLast? scale r 0 seed hs)
      rw [multiplyLinear_length] at hlen
      exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
        by simpa only [List.foldl_cons, List.length_cons, Int.pow_succ, Int.mul_assoc] using hlast⟩
  obtain ⟨hlen, hlast⟩ := go [1] 1 rfl
  change (linearProduct scale roots).length = roots.length + 1 at hlen
  change (linearProduct scale roots).getLast? = some (scale ^ roots.length * 1) at hlast
  rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, Int.mul_one] at hlast
  exact ⟨hlen, hlast⟩

theorem linearProduct_monic_shape (roots : List Int) :
    (linearProduct 1 roots).length = roots.length + 1 ∧
      (linearProduct 1 roots)[roots.length]? = some 1 := by
  simpa only [Int.one_pow] using linearProduct_shape 1 roots

theorem linearProduct_bounds (scale : Int) (roots : List Int) (A : Nat)
    (hs : scale.natAbs ≤ A) (hr : ∀ r ∈ roots, r.natAbs ≤ A) :
    (linearProduct scale roots).length = roots.length + 1 ∧
      ∀ c ∈ linearProduct scale roots, c.natAbs ≤ (2 * A) ^ roots.length := by
  have foldBounds (seed : List Int) (B : Nat) (hb : ∀ c ∈ seed, c.natAbs ≤ B) :
      let out := roots.foldl (fun xs r => multiplyLinear scale r 0 xs) seed
      out.length = roots.length + seed.length ∧ ∀ c ∈ out, c.natAbs ≤ (2 * A) ^ roots.length * B := by
    induction roots generalizing seed B with
    | nil => simpa only [List.foldl_nil, List.length_nil, Nat.zero_add, Nat.pow_zero, Nat.one_mul] using
        And.intro (rfl : seed.length = seed.length) hb
    | cons r rs ih =>
      have ha := hr r (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨hlen, hsize⟩ := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
        (multiplyLinear scale r 0 seed) ((2 * A) * B) (multiplyLinear_height scale r 0 seed A B hs ha (Nat.zero_le _) hb)
      refine ⟨?_, ?_⟩
      · rw [multiplyLinear_length] at hlen
        simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
      · simpa only [List.foldl_cons, List.length_cons, Nat.pow_succ, Nat.mul_assoc] using hsize
  have seedBound : ∀ c ∈ ([1] : List Int), c.natAbs ≤ 1 := by
    intro c hc
    have he : c = 1 := by simpa using hc
    subst c
    decide
  simpa only [linearProduct, List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] using
    foldBounds [1] 1 seedBound

/-- The integer numerator of the target polynomial. Its common coefficient
denominator is `(4 * degree)^degree`. -/
def targetTemplateNumerators (degree width : Nat) (second : Bool) : List Int :=
  linearProduct (Int.ofNat (4 * degree))
    ((List.range degree).map fun j => Int.ofNat (width * (2 * j + if second then 2 else 1)))

/-- Round a rational numerator over a positive denominator to the nearest
integer in the residue class modulo `step`, breaking ties upwards. -/
def nearestResidue (step residue : Nat) (num : Int) (den : Nat) : Int :=
  Int.ofNat residue + Int.ofNat step * floorDivNat
    (2 * (num - Int.ofNat residue * Int.ofNat den) + Int.ofNat (step * den)) (2 * step * den)

theorem nearestResidue_class (step residue : Nat) (num : Int) (den : Nat) :
    Int.ofNat step ∣ nearestResidue step residue num den - Int.ofNat residue := by
  let q := floorDivNat (2 * (num - Int.ofNat residue * Int.ofNat den) + Int.ofNat (step * den)) (2 * step * den)
  refine ⟨q, ?_⟩
  change Int.ofNat residue + Int.ofNat step * q - Int.ofNat residue = Int.ofNat step * q
  omega

/-- Combine two residue constraints using a bounded extended-Euclid call. -/
def combineCandidateResidues (n m a b : Nat) (slots : List Bool) : Nat :=
  let a₀ := a % n
  let u := (binaryBezout n m slots).1
  let t := ((u * (Int.ofNat b - Int.ofNat a₀)) % Int.ofNat m).toNat
  a₀ + n * t

theorem combineCandidateResidues_bounds {n m a b : Nat} (hn : 0 < n) (hm : 0 < m)
    (hco : n.gcd m = 1) (slots : List Bool) (hslots : m < 2 ^ slots.length) :
    let x := combineCandidateResidues n m a b slots
    x < n * m ∧ Int.ofNat n ∣ Int.ofNat x - Int.ofNat (a % n) ∧ Int.ofNat m ∣ Int.ofNat x - Int.ofNat b := by
  let a₀ := a % n
  let u := (binaryBezout n m slots).1
  let v := (binaryBezout n m slots).2
  let delta := Int.ofNat b - Int.ofNat a₀
  let t := ((u * delta) % Int.ofNat m).toNat
  have hm' : 0 < Int.ofNat m := Int.ofNat_lt.mpr hm
  have ht : Int.ofNat t = (u * delta) % Int.ofNat m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hm'))
  have htm' : Int.ofNat t < Int.ofNat m := by rw [ht]; exact Int.emod_lt_of_pos _ hm'
  have htm : t < m := Int.ofNat_lt.mp htm'
  change a₀ + n * t < n * m ∧ Int.ofNat n ∣ Int.ofNat (a₀ + n * t) - Int.ofNat a₀ ∧
    Int.ofNat m ∣ Int.ofNat (a₀ + n * t) - Int.ofNat b
  refine ⟨?_, ?_, ?_⟩
  · have hh : n * (t + 1) ≤ n * m := Nat.mul_le_mul_left _ htm
    rw [Nat.mul_succ] at hh
    have ha := Nat.mod_lt a hn
    dsimp only [a₀]
    omega
  · refine ⟨Int.ofNat t, ?_⟩
    change Int.ofNat a₀ + Int.ofNat n * Int.ofNat t - Int.ofNat a₀ = _
    omega
  · have hu : 1 = Int.ofNat n * u + Int.ofNat m * v := by
      have he := binaryBezout_spec n m slots hslots
      rw [hco] at he
      exact he
    let q := (u * delta) / Int.ofNat m
    have hdiv : Int.ofNat t = u * delta - Int.ofNat m * q := by rw [ht, Int.emod_def]
    have hmul : 1 * delta = (Int.ofNat n * u + Int.ofNat m * v) * delta := congrArg (· * delta) hu
    rw [Int.one_mul, Int.add_mul] at hmul
    refine ⟨-(v * delta + Int.ofNat n * q), ?_⟩
    change Int.ofNat a₀ + Int.ofNat n * Int.ofNat t - Int.ofNat b = _
    rw [hdiv, Int.mul_sub, ← Int.mul_assoc (Int.ofNat n) u delta, Int.mul_neg, Int.mul_add,
      ← Int.mul_assoc (Int.ofNat m) v delta]
    have he : Int.ofNat n * (Int.ofNat m * q) = Int.ofNat m * (Int.ofNat n * q) := by ac_rfl
    rw [he]
    dsimp only [delta] at hmul ⊢
    omega

private theorem dvd_sub_trans {k a b c : Int} (hab : k ∣ a - b) (hbc : k ∣ b - c) : k ∣ a - c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, ?_⟩
  rw [Int.mul_add, ← hu, ← hv]
  omega

private theorem modulo_difference_dvd (a n : Nat) : Int.ofNat n ∣ Int.ofNat (a % n) - Int.ofNat a := by
  have h : Int.ofNat (a % n) + Int.ofNat n * Int.ofNat (a / n) = Int.ofNat a :=
    congrArg Int.ofNat (Nat.mod_add_div a n)
  refine ⟨-Int.ofNat (a / n), ?_⟩
  rw [Int.mul_neg]
  omega

theorem combineCandidateResidues_divisibilities {n m a b : Nat} (hn : 0 < n) (hm : 0 < m)
    (hco : n.gcd m = 1) (slots : List Bool) (hslots : m < 2 ^ slots.length) :
    let x := Int.ofNat (combineCandidateResidues n m a b slots)
    (Int.ofNat n ∣ x - Int.ofNat a) ∧ (Int.ofNat m ∣ x - Int.ofNat b) := by
  obtain ⟨_, h₁, h₂⟩ := combineCandidateResidues_bounds (a := a) (b := b) hn hm hco slots hslots
  exact ⟨dvd_sub_trans h₁ (modulo_difference_dvd a n), h₂⟩

def preliminaryCandidateCoefficient (primorial target mask j : Nat) (slots : List Bool)
    (desired num : Int) (den : Nat) : Int :=
  let a := combineCandidateResidues 2 (primorial / 2) (mask.testBit j).toNat (if j = 0 then 1 else 0) slots
  let b := (desired % Int.ofNat target).toNat
  let residue := combineCandidateResidues primorial target a b slots
  nearestResidue (primorial * target) residue num den

/-- The rounded coefficient satisfies all three arithmetic constraints,
including the prescribed local target-prime coefficient. -/
theorem preliminaryCandidateCoefficient_classes {primorial target mask j : Nat} {slots : List Bool}
    {desired num : Int} {den : Nat} (hp : 0 < primorial / 2) (hq : 0 < target)
    (hP : 2 * (primorial / 2) = primorial) (hcop : (2 : Nat).gcd (primorial / 2) = 1)
    (hcoq : primorial.gcd target = 1) (hslots₁ : primorial / 2 < 2 ^ slots.length)
    (hslots₂ : target < 2 ^ slots.length) :
    let c := preliminaryCandidateCoefficient primorial target mask j slots desired num den
    ((2 : Int) ∣ c - Int.ofNat (mask.testBit j).toNat) ∧
      (Int.ofNat (primorial / 2) ∣ c - Int.ofNat (if j = 0 then 1 else 0)) ∧
      (Int.ofNat target ∣ c - desired) := by
  let a := combineCandidateResidues 2 (primorial / 2) (mask.testBit j).toNat (if j = 0 then 1 else 0) slots
  let b := (desired % Int.ofNat target).toNat
  let residue := combineCandidateResidues primorial target a b slots
  let c := nearestResidue (primorial * target) residue num den
  have hprim : 0 < primorial := by omega
  obtain ⟨ha₁, ha₂⟩ := combineCandidateResidues_divisibilities (a := (mask.testBit j).toNat)
    (b := if j = 0 then 1 else 0) (by decide) hp hcop slots hslots₁
  obtain ⟨hr₁, hr₂⟩ := combineCandidateResidues_divisibilities (a := a) (b := b) hprim hq hcoq slots hslots₂
  have hc := nearestResidue_class (primorial * target) residue num den
  have hcp : Int.ofNat primorial ∣ c - Int.ofNat residue :=
    Int.dvd_trans ⟨Int.ofNat target, rfl⟩ hc
  have hcq : Int.ofNat target ∣ c - Int.ofNat residue :=
    Int.dvd_trans ⟨Int.ofNat primorial, Int.mul_comm _ _⟩ hc
  have hca := dvd_sub_trans hcp hr₁
  have hcb := dvd_sub_trans hcq hr₂
  have hp₁ : (2 : Int) ∣ Int.ofNat primorial := ⟨Int.ofNat (primorial / 2), (congrArg Int.ofNat hP).symm⟩
  have hp₂ : Int.ofNat (primorial / 2) ∣ Int.ofNat primorial := by
    refine ⟨2, ?_⟩
    rw [← Int.mul_comm]
    exact (congrArg Int.ofNat hP).symm
  have hb : Int.ofNat target ∣ Int.ofNat b - desired := by
    have hz : (0 : Int) < Int.ofNat target := Int.ofNat_lt.mpr hq
    have hb' : Int.ofNat b = desired % Int.ofNat target := Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hz))
    refine ⟨-(desired / Int.ofNat target), ?_⟩
    rw [hb', Int.emod_def, Int.mul_neg]
    omega
  exact ⟨dvd_sub_trans (Int.dvd_trans hp₁ hca) ha₁,
    dvd_sub_trans (Int.dvd_trans hp₂ hca) ha₂, dvd_sub_trans hcb hb⟩

/-- The common modulus is `primorial * target`. Select each low coefficient
from its binary factor constraint, remaining primorial constraint, and local
target-prime coefficient before rounding to the scaled template. -/
def preliminaryCandidateCoefficients (degree width primorial target leading mask : Nat) (second : Bool)
    (slots : List Bool) (localCoefficients : List Int) : List Int :=
  let den := (4 * degree) ^ degree
  let template := targetTemplateNumerators degree width second
  (List.range degree).map fun j =>
    preliminaryCandidateCoefficient primorial target mask j slots (localCoefficients[j]?.getD 0)
      (Int.ofNat leading * template[j]?.getD 0) den

theorem preliminaryCandidateCoefficients_length (degree width primorial target leading mask : Nat) (second : Bool)
    (slots : List Bool) (localCoefficients : List Int) :
    (preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoefficients).length = degree := by
  simp only [preliminaryCandidateCoefficients, List.length_map, List.length_range]

/-- Build the two preliminary polynomials from the CRT constraints, then
correct their common evaluation and apply the selected perturbations. -/
def candidatePolynomialsFromResidues (n base degree gridScale primorial target leading mask : Nat)
    (slots : List Bool) (left right : List Int) (p : Perturbation) : List Int × List Int :=
  let leftLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask false slots left
  let rightLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask true slots right
  correctedCandidatePair n base (primorial * target) leading slots leftLow rightLow p

theorem candidatePolynomialsFromResidues_root {n base degree gridScale primorial target leading mask : Nat}
    (hn : 0 < n) (hb : 0 < base) (hco : (primorial * target).gcd n = 1) (slots : List Bool)
    (hslots : n < 2 ^ slots.length) (hfit : n ≤ base ^ degree) (left right : List Int) (p : Perturbation) :
    let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
    (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.1) ∧
      (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.2) := by
  unfold candidatePolynomialsFromResidues
  apply correctedCandidatePair_root hn hb hco slots hslots
  · simpa only [preliminaryCandidateCoefficients_length] using hfit
  · simpa only [preliminaryCandidateCoefficients_length] using hfit

theorem candidatePolynomialsFromResidues_shape {n base degree gridScale primorial target leading mask : Nat}
    (hd : 3 ≤ degree) (slots : List Bool) (left right : List Int) (p : Perturbation) (second : Bool) :
    let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
    let cs := if second then out.2 else out.1
    cs.length = degree + 1 ∧ cs[degree]? = some (Int.ofNat leading) := by
  let leftLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask false slots left
  let rightLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask true slots right
  have hlen : (if second then rightLow else leftLow).length = degree := by
    cases second <;> exact preliminaryCandidateCoefficients_length ..
  have h := correctedCandidatePair_shape n base (primorial * target) leading slots leftLow rightLow p second (hlen ▸ hd)
  dsimp only at h
  simpa only [candidatePolynomialsFromResidues, hlen] using h

/-- Correction and perturbation preserve each of the prescribed low
coefficients modulo the corresponding factor of the CRT modulus. -/
theorem candidatePolynomialsFromResidues_coefficient_classes
    {n base degree gridScale primorial target leading mask j : Nat} {slots : List Bool}
    (hp : 0 < primorial / 2) (hq : 0 < target) (hP : 2 * (primorial / 2) = primorial)
    (hcop : (2 : Nat).gcd (primorial / 2) = 1) (hcoq : primorial.gcd target = 1)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length) (hj : j < degree)
    (left right : List Int) (p : Perturbation) (second : Bool) :
    let out := candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p
    let coeff := ((if second then out.2 else out.1)[j]?).getD 0
    let localCoeff := ((if second then right else left)[j]?).getD 0
    ((2 : Int) ∣ coeff - Int.ofNat (mask.testBit j).toNat) ∧
      (Int.ofNat (primorial / 2) ∣ coeff - Int.ofNat (if j = 0 then 1 else 0)) ∧
      (Int.ofNat target ∣ coeff - localCoeff) := by
  let leftLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask false slots left
  let rightLow := preliminaryCandidateCoefficients degree gridScale primorial target leading mask true slots right
  let step := primorial * target
  let out := correctedCandidatePair n base step leading slots leftLow rightLow p
  let low := if second then rightLow else leftLow
  let cs := if second then out.2 else out.1
  have hmaps : cs.map (· % Int.ofNat step) =
      (low ++ [Int.ofNat leading]).map (· % Int.ofNat step) := by
    have h := correctedCandidatePair_residues n base step leading slots leftLow rightLow p
    cases second
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hlen : low.length = degree := by
    cases second <;> exact preliminaryCandidateCoefficients_length ..
  have hget := congrArg (fun xs : List Int => xs[j]?.getD 0) hmaps
  have hmap (o : Option Int) : (o.map (· % Int.ofNat step)).getD 0 = o.getD 0 % Int.ofNat step := by
    cases o <;> simp
  simp only [List.getElem?_map, List.getElem?_append_left (hlen ▸ hj), hmap] at hget
  have hdiff : Int.ofNat step ∣ cs[j]?.getD 0 - low[j]?.getD 0 :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hget)
  have hdivPrim : Int.ofNat primorial ∣ Int.ofNat step := ⟨Int.ofNat target, rfl⟩
  have hdivTarget : Int.ofNat target ∣ Int.ofNat step := by
    refine ⟨Int.ofNat primorial, ?_⟩
    change Int.ofNat primorial * Int.ofNat target = Int.ofNat target * Int.ofNat primorial
    exact Int.mul_comm _ _
  have hdiv₂ : (2 : Int) ∣ Int.ofNat primorial := ⟨Int.ofNat (primorial / 2), congrArg Int.ofNat hP.symm⟩
  have hdiv₁ : Int.ofNat (primorial / 2) ∣ Int.ofNat primorial := by
    refine ⟨2, ?_⟩
    rw [← Int.mul_comm]
    exact congrArg Int.ofNat hP.symm
  have hjet : (List.range degree)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
  have hlow : low[j]?.getD 0 =
      preliminaryCandidateCoefficient primorial target mask j slots
        ((if second then right else left)[j]?.getD 0)
        (Int.ofNat leading * (targetTemplateNumerators degree gridScale second)[j]?.getD 0)
        ((4 * degree) ^ degree) := by
    cases second <;> simp [low, leftLow, rightLow, preliminaryCandidateCoefficients, hjet]
  have hclass := preliminaryCandidateCoefficient_classes hp hq hP hcop hcoq hs₁ hs₂
    (mask := mask) (j := j) (slots := slots)
    (desired := (if second then right else left)[j]?.getD 0)
    (num := Int.ofNat leading * (targetTemplateNumerators degree gridScale second)[j]?.getD 0)
    (den := (4 * degree) ^ degree)
  rw [hlow] at hdiff
  exact ⟨dvd_sub_trans (Int.dvd_trans (Int.dvd_trans hdiv₂ hdivPrim) hdiff) hclass.1,
    dvd_sub_trans (Int.dvd_trans (Int.dvd_trans hdiv₁ hdivPrim) hdiff) hclass.2.1,
    dvd_sub_trans (Int.dvd_trans hdivTarget hdiff) hclass.2.2⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

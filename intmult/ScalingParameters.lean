/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingRouteGenerate
import OAI.Computability.IntegerMultiplication.Carry.Remainder
import OAI.Computability.IntegerMultiplication.Carry.Wide
import Mathlib.Data.Nat.Choose.Bounds

/-! Decode the compact arithmetic parameters of the inverse modular permutation. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

variable {A : Type*}

private abbrev ScalingHeader := Word × Word × Tally

private def naturalWord (n : ℕ) : Word := phrase (n.log2 + 1) n

private theorem naturalWord_value (n : ℕ) : value (naturalWord n) = n := by
  apply value_phrase
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · decide
  · exact (Nat.log2_lt positive.ne').1 (Nat.lt_succ_self _)

/-- Binary modulus and multiplier, unary height, and the inverse padding data. -/
def InversePaddingSource.binaryEncoded (p : InversePaddingSource A) :
    ScalingHeader × A × List A :=
  ((naturalWord p.modulus, naturalWord p.multiplier, tally p.height), p.dummy,
    (List.finRange p.modulus).map p.dest)

private def widthWord (height : Tally) : Word := fill false height ++ [true]

private theorem widthWord_value (height : Tally) : value (widthWord height) = 2 ^ height.length := by
  simp [widthWord, fill, value_append]

private abbrev WordPairs := (Word × Word) × (Word × Word)

private def prepareHeader (p : ScalingHeader) : WordPairs × Tally :=
  let qr := OAI.Computability.IntegerMultiplication.Carry.nat_div (p.1, p.2.1)
  (((qr.1, widthWord p.2.2), (p.2.1, qr.2)), p.2.2)

private theorem prepareHeader_poly : Poly prepareHeader := by
  have numbers : Easy (fun p : ScalingHeader => (p.1, p.2.1)) := by fun_prop
  have qr := numbers.poly.compose OAI.Computability.IntegerMultiplication.Carry.polyND
  have width : Easy (fun p : ScalingHeader => widthWord p.2.2) := by
    unfold widthWord
    fun_prop
  have multiplier : Easy (fun p : ScalingHeader => p.2.1) := by fun_prop
  have height : Easy (fun p : ScalingHeader => p.2.2) := by fun_prop
  exact ((qr.fstCompose.pair width.poly).pair (multiplier.poly.pair qr.sndCompose)).pair height.poly

private theorem pairTask {V W X Y : Type*} [Codec V] [Codec W] [Codec X] [Codec Y]
    {t : V → ℕ} {u : W → ℕ} {f : V → X} {g : W → Y}
    (left : Computes t f) (right : Computes u g) :
    Computes (fun p : V × W => t p.1 + (size (f p.1) + u p.2))
      (fun p => (f p.1, g p.2)) :=
  ((left.on Prod.fst).left (fun p : V × W => send p.2)).compose
    ((right.on Prod.snd).right (fun p : V × W => send (f p.1)))

private abbrev TallyPairs := (Tally × Tally) × (Tally × Tally)

private def unaryPairs (p : WordPairs) : TallyPairs :=
  ((tally (value p.1.1), tally (value p.1.2)), (tally (value p.2.1), tally (value p.2.2)))

private theorem unaryPairs_task :
    Computes (fun p => size p + 3 * size (unaryPairs p)) unaryPairs := by
  let rice := OAI.Computability.IntegerMultiplication.Carry.rice
  refine (pairTask (pairTask rice rice) (pairTask rice rice)).mono (fun p => ?_)
  simp only [unaryPairs, size_prod, size_tally, tally_length]
  omega

private def inverseSlots (p : InversePaddingSource A) : ℕ :=
  2 ^ p.height * (p.modulus / p.multiplier + 1)

private theorem rowCount_le_slots (p : InversePaddingSource A) :
    2 ^ p.height ≤ inverseSlots p := by
  unfold inverseSlots
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem modulus_le_slots (p : InversePaddingSource A) :
    p.modulus ≤ inverseSlots p := by
  have split := Nat.div_add_mod p.modulus p.multiplier
  have rem := Nat.mod_lt p.modulus p.positive
  calc
    p.modulus ≤ p.multiplier * (p.modulus / p.multiplier + 1) := by
      rw [Nat.mul_succ]
      omega
    _ ≤ inverseSlots p := Nat.mul_le_mul_right _ p.fits

private theorem slots_le_volume [Codec A] (p : InversePaddingSource A) :
    inverseSlots p ≤ p.routeVolume := by
  have w : 2 ^ p.height ≤ (2 ^ p.height + 1) * (size p.dummy + 8) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have v := Nat.mul_le_mul_left (p.modulus / p.multiplier + 1) w
  rw [Nat.mul_comm (p.modulus / p.multiplier + 1) (2 ^ p.height)] at v
  exact v.trans (Nat.le_add_left _ _)

private theorem log2_le_of_le {n slots : ℕ} (h : n ≤ slots) (positive : 0 < slots) :
    n.log2 ≤ slots.log2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_log2 positive.ne').2 ((Nat.log2_self_le hn.ne').trans h)

private theorem header_size (p : InversePaddingSource A) :
    size p.binaryEncoded.1 + 1 ≤ 6 * ((inverseSlots p).log2 + 2) := by
  have positive : 0 < inverseSlots p := (Nat.two_pow_pos p.height).trans_le (rowCount_le_slots p)
  have hm := log2_le_of_le (modulus_le_slots p) positive
  have ha := log2_le_of_le (p.fits.trans (rowCount_le_slots p)) positive
  have hh := (Nat.le_log2 positive.ne').2 (rowCount_le_slots p)
  simp only [InversePaddingSource.binaryEncoded, naturalWord, size_prod, size_word,
    phrase_length, size_tally, tally_length]
  omega

theorem pow_le_factorial_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ n := by
  have lower := Nat.pow_sub_le_descFactorial (n + k) k
  rw [show n + k + 1 - k = n + 1 by omega, Nat.descFactorial_eq_factorial_mul_choose] at lower
  calc
    (n + 1) ^ k ≤ k.factorial * (n + k).choose k := lower
    _ ≤ k.factorial * 2 ^ (n + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ n := by rw [Nat.pow_add]; ac_rfl

/-- Any fixed polynomial in the compact header's length is linear in the
padded bank's volume. This charge excludes the parked payload records. -/
private theorem polynomial_header_le_volume [Codec A] {t : ScalingHeader → ℕ}
    (poly : Dom size t) : ∃ C : ℕ, ∀ p : InversePaddingSource A,
      t p.binaryEncoded.1 ≤ C * (p.routeVolume + 1) := by
  obtain ⟨k, C, h⟩ := poly
  let K := k.factorial * 2 ^ k
  refine ⟨C * 6 ^ k * K * 2, fun p => ?_⟩
  let slots := inverseSlots p
  have positive : 0 < slots := (Nat.two_pow_pos p.height).trans_le (rowCount_le_slots p)
  have power : 2 ^ (slots.log2 + 1) ≤ 2 * (p.routeVolume + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ slots.log2)]
    exact Nat.mul_le_mul_left 2 ((Nat.log2_self_le positive.ne').trans
      ((slots_le_volume p).trans (Nat.le_succ _)))
  calc
    t p.binaryEncoded.1 ≤ C * (size p.binaryEncoded.1 + 1) ^ k := h _
    _ ≤ C * (6 * (slots.log2 + 2)) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (header_size p) _)
    _ = C * 6 ^ k * (slots.log2 + 1 + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ C * 6 ^ k * (K * 2 ^ (slots.log2 + 1)) :=
      Nat.mul_le_mul_left _ (pow_le_factorial_mul_two_pow _ _)
    _ ≤ C * 6 ^ k * (K * (2 * (p.routeVolume + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power)
    _ = _ := by ac_rfl

theorem InversePaddingSource.binaryEncoded_size [Codec A] (p : InversePaddingSource A) :
    size p.binaryEncoded ≤ 13 * (p.routeVolume + 1) := by
  have head := header_size p
  have log := (Nat.log2_le_self (inverseSlots p)).trans (slots_le_volume p)
  have data : size p.binaryEncoded.2 ≤ p.routeVolume := by
    have spare : size p.binaryEncoded.2 ≤ size p.unaryEncoded := by
      simp only [InversePaddingSource.binaryEncoded, InversePaddingSource.unaryEncoded, size_prod]
      omega
    exact spare.trans (Nat.le_add_right _ _)
  rw [size_prod p.binaryEncoded]
  omega

private def packUnaryCounts (p : (TallyPairs × Tally) × A × List A) :=
  ((p.1.1.1.1, p.1.1.1.2, p.1.1.2.1, p.1.1.2.2, p.2.1), (p.1.2, p.2.2))

private theorem packUnaryCounts_size [Codec A] (p : (TallyPairs × Tally) × A × List A) :
    size p = size (packUnaryCounts p) := by
  simp only [packUnaryCounts, size_prod]
  omega

private theorem packUnaryCounts_easy [Codec A] : Easy (packUnaryCounts (A := A)) := by
  unfold packUnaryCounts
  fun_prop

private theorem unpackHeader_spec (p : InversePaddingSource A) :
    packUnaryCounts ((unaryPairs (prepareHeader p.binaryEncoded.1).1,
      (prepareHeader p.binaryEncoded.1).2), p.binaryEncoded.2) = p.unaryEncoded := by
  have qr := OAI.Computability.IntegerMultiplication.Carry.division_rules
    (naturalWord p.modulus) (naturalWord p.multiplier)
  dsimp only at qr
  simp only [naturalWord_value] at qr
  simp only [packUnaryCounts, InversePaddingSource.binaryEncoded, InversePaddingSource.unaryEncoded,
    prepareHeader, unaryPairs, widthWord_value, tally_length, naturalWord_value, qr.1, qr.2]

/-- A single tape command divides the binary parameters, expands the four
counts, and carries the untouched input records through to the route builder. -/
theorem inversePaddingCounts_task [Codec A] :
    Task (InversePaddingSource.routeVolume (A := A)) (fun p => send p.binaryEncoded)
      (fun p => send p.unaryEncoded) := by
  let I := InversePaddingSource A
  let header (p : I) := p.binaryEncoded.1
  let prepared (p : I) := prepareHeader (header p)
  let unpacked (p : I) := ((unaryPairs (prepared p).1, (prepared p).2), p.binaryEncoded.2)
  obtain ⟨time, polynomial, compute⟩ := prepareHeader_poly
  obtain ⟨C, divisionBudget⟩ := polynomial_header_le_volume (A := A) polynomial
  obtain ⟨D, binaryBudget⟩ := polynomial_header_le_volume (A := A) prepareHeader_poly.length
  have divide := (compute.on header).left (fun p => send p.binaryEncoded.2)
  have expand := ((unaryPairs_task.on (fun p : I => (prepared p).1)).left
    (fun p => send (prepared p).2)).left (fun p => send p.binaryEncoded.2)
  have pack := packUnaryCounts_easy.on unpacked
  have program := (divide.compose expand).compose pack
  refine (program.conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound (C + D + 5) ?_
  · exact congrArg send (unpackHeader_spec p)
  · intro p
    have stage : time (header p) ≤ C * (p.routeVolume + 1) := divisionBudget p
    have compact : size (prepared p) ≤ D * (p.routeVolume + 1) := binaryBudget p
    rw [size_prod (prepared p)] at compact
    have decoded : size (unpacked p) = size p.unaryEncoded := by
      rw [packUnaryCounts_size (unpacked p), unpackHeader_spec p]
    have weight : size p.unaryEncoded ≤ p.routeVolume := Nat.le_add_right _ _
    have part : size (unaryPairs (prepared p).1) ≤ p.routeVolume := by
      have total := decoded.le.trans weight
      rw [size_prod (unpacked p), size_prod (unpacked p).1] at total
      change size (unaryPairs (prepared p).1) + size (prepared p).2 + 1 +
        size p.binaryEncoded.2 + 1 ≤ p.routeVolume at total
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans total)))
    change time (header p) + (size (prepared p).1 + 3 * size (unaryPairs (prepared p).1)) +
      size (unpacked p) + 1 ≤ (C + D + 5) * (p.routeVolume + 1)
    let v := p.routeVolume + 1
    have headerCost : size (prepared p).1 ≤ D * v :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans compact)
    have expandCost : 3 * size (unaryPairs (prepared p).1) ≤ 3 * v :=
      Nat.mul_le_mul_left _ (part.trans (Nat.le_succ _))
    have scan : size (unpacked p) + 1 ≤ v := by
      rw [decoded]
      exact Nat.add_le_add_right weight 1
    calc
      _ = time (header p) + (size (prepared p).1 + 3 * size (unaryPairs (prepared p).1)) +
          (size (unpacked p) + 1) := Nat.add_assoc _ _ _
      _ ≤ C * v + (D * v + 3 * v) + v :=
        Nat.add_le_add (Nat.add_le_add stage (Nat.add_le_add headerCost expandCost)) scan
      _ ≤ (C + D + 5) * v := by
        simp only [Nat.add_mul]
        omega

/-- Extract the height, multiplier and modulus remainder needed to generate
the inverse run labels. -/
def inverseRunHeader (p : ScalingHeader) : Tally × Word × Word :=
  let prepared := prepareHeader p
  let width := () :: prepared.2
  (prepared.2, resize (width, prepared.1.2.1), resize (width, prepared.1.2.2))

private theorem inverseRunHeader_poly : Poly inverseRunHeader := by
  unfold inverseRunHeader
  have select : Easy (fun p : WordPairs × Tally =>
    (p.2, resize (() :: p.2, p.1.2.1), resize (() :: p.2, p.1.2.2))) := by fun_prop
  exact prepareHeader_poly.compose select.poly

theorem inverseRunHeader_spec (p : InversePaddingSource A) :
    (inverseRunHeader p.binaryEncoded.1).1 = tally p.height ∧
    value (inverseRunHeader p.binaryEncoded.1).2.1 = p.multiplier ∧
    value (inverseRunHeader p.binaryEncoded.1).2.2 = p.modulus % p.multiplier := by
  have rem := (OAI.Computability.IntegerMultiplication.Carry.division_rules
    (naturalWord p.modulus) (naturalWord p.multiplier)).2
  simp only [naturalWord_value] at rem
  have fits : p.multiplier < 2 ^ (p.height + 1) := by
    rw [Nat.pow_succ]
    have := p.fits
    have := Nat.two_pow_pos p.height
    omega
  have small := (Nat.mod_lt p.modulus p.positive).trans fits
  change tally p.height = tally p.height ∧
    value (sized (p.height + 1) (naturalWord p.multiplier)) = p.multiplier ∧
    value (sized (p.height + 1) (OAI.Computability.IntegerMultiplication.Carry.nat_div
      (naturalWord p.modulus, naturalWord p.multiplier)).2) = p.modulus % p.multiplier
  exact ⟨rfl, by rw [sized_low, naturalWord_value, Nat.mod_eq_of_lt fits],
    by rw [sized_low, rem, Nat.mod_eq_of_lt small]⟩

theorem inverseRunHeader_size (p : InversePaddingSource A) :
    size (inverseRunHeader p.binaryEncoded.1) + 1 ≤ 10 * (p.height + 1) := by
  change size (tally p.height, sized (p.height + 1) (naturalWord p.multiplier),
    sized (p.height + 1) _) + 1 ≤ _
  simp only [size_prod, size_tally, tally_length, size_word, sized_length]
  omega

theorem inverseRunHeader_cost [Codec A] (degree : ℕ) (p : InversePaddingSource A)
    (wide : 2 ^ p.height ≤ p.modulus / p.multiplier + 1) :
    2 ^ p.height * (size (inverseRunHeader p.binaryEncoded.1) + 1) ^ degree ≤
      (10 ^ degree * (degree.factorial * 2 ^ degree)) * p.routeVolume := by
  have slots : 2 ^ p.height * 2 ^ p.height ≤ p.routeVolume :=
    (Nat.mul_le_mul_left _ wide).trans (slots_le_volume p)
  calc
    _ ≤ 2 ^ p.height * (10 * (p.height + 1)) ^ degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (inverseRunHeader_size p) _)
    _ = (10 ^ degree) * (2 ^ p.height * (p.height + 1) ^ degree) := by
      rw [Nat.mul_pow]
      ac_rfl
    _ ≤ (10 ^ degree) * (2 ^ p.height * ((degree.factorial * 2 ^ degree) * 2 ^ p.height)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_factorial_mul_two_pow _ _))
    _ = (10 ^ degree * (degree.factorial * 2 ^ degree)) * (2 ^ p.height * 2 ^ p.height) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ slots

theorem inverseRunHeader_task [Codec A] :
    Task (InversePaddingSource.routeVolume (A := A)) (fun p => send p.binaryEncoded.1)
      (fun p => send (inverseRunHeader p.binaryEncoded.1)) := by
  obtain ⟨time, poly, compute⟩ := inverseRunHeader_poly
  obtain ⟨C, charge⟩ := polynomial_header_le_volume (A := A) poly
  exact (compute.on (fun p : InversePaddingSource A => p.binaryEncoded.1)).bound (C + 1) (fun p => by
    have h := charge p
    change time p.binaryEncoded.1 + 1 ≤ (C + 1) * (p.routeVolume + 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega)

/-- The compact run header paired with the unary quotient for forward routing. -/
def forwardParameters (p : ScalingHeader) : (Tally × Word × Word) × Tally :=
  (inverseRunHeader p, tally (value (prepareHeader p).1.1.1))

theorem forwardParameters_spec (p : InversePaddingSource A) :
    (forwardParameters p.binaryEncoded.1).2 = tally (p.modulus / p.multiplier) := by
  have qr := (OAI.Computability.IntegerMultiplication.Carry.division_rules
    (naturalWord p.modulus) (naturalWord p.multiplier)).1
  simp only [naturalWord_value] at qr
  exact congrArg tally qr

theorem forwardParameters_task [Codec A] :
    Task (InversePaddingSource.routeVolume (A := A)) (fun p => send p.binaryEncoded.1)
      (fun p => send (forwardParameters p.binaryEncoded.1)) := by
  let I := InversePaddingSource A
  let head (p : I) := p.binaryEncoded.1
  let word (q : ScalingHeader) := (prepareHeader q).1.1.1
  have proj : Easy (fun p : WordPairs × Tally => p.1.1.1) := by fun_prop
  have wordPoly : Poly word := prepareHeader_poly.compose proj.poly
  have pairPoly : Poly (fun q : ScalingHeader => (inverseRunHeader q, word q)) :=
    inverseRunHeader_poly.pair wordPoly
  obtain ⟨D, sizeBound⟩ := polynomial_header_le_volume (A := A) pairPoly.length
  obtain ⟨time, polynomial, compute⟩ := pairPoly
  obtain ⟨C, timeBound⟩ := polynomial_header_le_volume (A := A) polynomial
  have unpack := (OAI.Computability.IntegerMultiplication.Carry.rice.on
    (fun p : I => word (head p))).right (fun p => send (inverseRunHeader (head p)))
  refine ((compute.on head).compose unpack).bound (C + D + 10) ?_
  intro p
  have header : size (inverseRunHeader (head p)) + size (word (head p)) + 1 ≤
      D * (p.routeVolume + 1) := sizeBound p
  have charge : time (head p) ≤ C * (p.routeVolume + 1) := timeBound p
  have tallyBound : p.modulus / p.multiplier ≤ p.routeVolume := by
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (slots_le_volume p))
  have quotient := congrArg List.length (forwardParameters_spec p)
  change (tally (value (word (head p)))).length = (tally (p.modulus / p.multiplier)).length at quotient
  simp only [tally_length] at quotient
  change time (head p) + (size (inverseRunHeader (head p)) +
    (size (word (head p)) + value (word (head p)))) + 1 ≤ _
  simp only [Nat.add_mul]
  omega

#print axioms forwardParameters_task
#print axioms inversePaddingCounts_task
#print axioms inverseRunHeader_spec
#print axioms inverseRunHeader_task

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

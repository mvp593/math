/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartUnits

/-! A small exact interface for least-2-adic-valuation elimination.

The key arithmetic fact is that the quotient used to clear a pivot lies in
`Z_(2)`: after extracting powers of two from the pivot and the entry, the
remaining pivot denominator is odd.  The matrix algorithm can keep these
factorizations as certificates and use `HasOddDenominator` for each row
operation.
-/

namespace AdaptiveTape

/-- A rational coefficient represented with an odd denominator. -/
def HasOddDenominator (q : ℚ) : Prop :=
  ∃ n d : ℤ, d % 2 = 1 ∧ d ≠ 0 ∧ q = (n : ℚ) / d

/-- Executable rational coefficient representation used by the pivot stream.
The numerator and odd denominator are part of the data, so clearing all
denominators never needs a choice of witness. -/
structure OddFraction where
  numerator : ℤ
  denominator : ℤ
  denominator_odd : denominator % 2 = 1
  denominator_ne : denominator ≠ 0

def OddFraction.value (q : OddFraction) : ℚ :=
  (q.numerator : ℚ) / q.denominator

def OddFraction.neg (q : OddFraction) : OddFraction where
  numerator := -q.numerator
  denominator := q.denominator
  denominator_odd := q.denominator_odd
  denominator_ne := q.denominator_ne

def OddFraction.mul (q r : OddFraction) : OddFraction where
  numerator := q.numerator * r.numerator
  denominator := q.denominator * r.denominator
  denominator_odd := by
    rw [Int.mul_emod, q.denominator_odd, r.denominator_odd]
    norm_num
  denominator_ne := mul_ne_zero q.denominator_ne r.denominator_ne

def OddFraction.add (q r : OddFraction) : OddFraction where
  numerator := q.numerator * r.denominator + r.numerator * q.denominator
  denominator := q.denominator * r.denominator
  denominator_odd := by
    rw [Int.mul_emod, q.denominator_odd, r.denominator_odd]
    norm_num
  denominator_ne := mul_ne_zero q.denominator_ne r.denominator_ne

def OddFraction.sub (q r : OddFraction) : OddFraction := q.add r.neg

theorem OddFraction.value_neg (q : OddFraction) : q.neg.value = -q.value := by
  simp [OddFraction.value, OddFraction.neg, neg_div]

theorem OddFraction.value_mul (q r : OddFraction) :
    (q.mul r).value = q.value * r.value := by
  simp only [OddFraction.value, OddFraction.mul]
  push_cast
  field_simp

theorem OddFraction.value_add (q r : OddFraction) :
    (q.add r).value = q.value + r.value := by
  simp only [OddFraction.value, OddFraction.add]
  push_cast
  have qd : (q.denominator : ℚ) ≠ 0 := by exact_mod_cast q.denominator_ne
  have rd : (r.denominator : ℚ) ≠ 0 := by exact_mod_cast r.denominator_ne
  field_simp [qd, rd]

theorem OddFraction.value_sub (q r : OddFraction) :
    (q.sub r).value = q.value - r.value := by
  simp [OddFraction.sub, OddFraction.value_add, OddFraction.value_neg, sub_eq_add_neg]

theorem OddFraction.value_hasOddDenominator (q : OddFraction) :
    HasOddDenominator q.value :=
  ⟨q.numerator, q.denominator, q.denominator_odd, q.denominator_ne, rfl⟩

theorem hasOddDenominator_zero : HasOddDenominator 0 := by
  exact ⟨0, 1, by decide, by decide, by norm_num⟩

theorem hasOddDenominator_neg {q : ℚ} (hq : HasOddDenominator q) :
    HasOddDenominator (-q) := by
  rcases hq with ⟨n, d, hd, hd0, hq⟩
  exact ⟨-n, d, hd, hd0, by rw [hq]; push_cast; ring⟩

theorem hasOddDenominator_mul {q r : ℚ} (hq : HasOddDenominator q)
    (hr : HasOddDenominator r) : HasOddDenominator (q * r) := by
  rcases hq with ⟨a, b, hb, hb0, hq⟩
  rcases hr with ⟨c, d, hd, hd0, hr⟩
  refine ⟨a * c, b * d, ?_, mul_ne_zero hb0 hd0, ?_⟩
  · rw [Int.mul_emod, hb, hd]
    norm_num
  · rw [hq, hr]
    push_cast
    field_simp

theorem hasOddDenominator_add {q r : ℚ} (hq : HasOddDenominator q)
    (hr : HasOddDenominator r) : HasOddDenominator (q + r) := by
  rcases hq with ⟨a, b, hb, hb0, hq⟩
  rcases hr with ⟨c, d, hd, hd0, hr⟩
  refine ⟨a * d + c * b, b * d, ?_, mul_ne_zero hb0 hd0, ?_⟩
  · rw [Int.mul_emod, hb, hd]
    norm_num
  · rw [hq, hr]
    push_cast
    field_simp

/-- A rational with an odd-denominator representation has an **odd reduced
denominator**, so it is a legal argument of the executable `OddFraction`. -/
theorem hasOddDenominator_den_odd {q : ℚ} (h : HasOddDenominator q) :
    (q.den : ℤ) % 2 = 1 := by
  obtain ⟨n, d, hd, _hd0, hq⟩ := h
  have hq' : q = Rat.divInt n d := by rw [hq, Rat.intCast_div_eq_divInt]
  have hdvd : (q.den : ℤ) ∣ d := by
    rw [hq']
    exact Rat.den_dvd n d
  obtain ⟨k, hk⟩ := hdvd
  have hmod : ((q.den : ℤ) % 2) * (k % 2) % 2 = 1 := by
    rw [← Int.mul_emod, ← hk]
    exact hd
  have hb1 : (q.den : ℤ) % 2 = 0 ∨ (q.den : ℤ) % 2 = 1 := by
    have h0 : 0 ≤ (q.den : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (q.den : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  have hb2 : k % 2 = 0 ∨ k % 2 = 1 := by
    have h0 : 0 ≤ k % 2 := Int.emod_nonneg _ (by norm_num)
    have h2 : k % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  rcases hb1 with h1 | h1
  · rw [h1] at hmod
    norm_num at hmod
  · exact h1

/-- The canonical executable representation of a rational with an odd
denominator: its reduced numerator over its reduced denominator. -/
def localOddFraction (q : ℚ) (h : HasOddDenominator q) : OddFraction where
  numerator := q.num
  denominator := (q.den : ℤ)
  denominator_odd := hasOddDenominator_den_odd h
  denominator_ne := by
    have hp := q.den_pos
    exact_mod_cast hp.ne'

theorem localOddFraction_value (q : ℚ) (h : HasOddDenominator q) :
    (localOddFraction q h).value = q := by
  simp only [localOddFraction, OddFraction.value]
  push_cast
  exact Rat.num_div_den q

theorem localOddFraction_num_ne_zero {q : ℚ} (h : HasOddDenominator q) :
    (localOddFraction q h).numerator ≠ 0 ↔ q ≠ 0 := by
  simpa only [localOddFraction] using Rat.num_ne_zero (q := q)

theorem localOddFraction_num_eq_zero {q : ℚ} (h : HasOddDenominator q) :
    (localOddFraction q h).numerator = 0 ↔ q = 0 := by
  simpa only [localOddFraction] using Rat.num_eq_zero (q := q)

theorem hasOddDenominator_of_twoFactorizations
    (a b u v : ℤ) (r s : ℕ)
    (ha : a = (2 : ℤ)^r * u) (hb : b = (2 : ℤ)^s * v)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hv0 : v ≠ 0)
    (hrs : s ≤ r) :
    HasOddDenominator ((a : ℚ) / b) := by
  refine ⟨(2 : ℤ)^(r-s) * u, v, hv, hv0, ?_⟩
  rw [ha, hb]
  push_cast
  have hpow : s + (r - s) = r := Nat.add_sub_of_le hrs
  rw [← hpow, pow_add]
  field_simp
  have hexp : s + (r - s) - s = r - s := by omega
  rw [hexp]
  ring

theorem hasOddDenominator_pivotRatio
    (a b : ℤ) (r s : ℕ) (u v : ℤ)
    (ha : a = (2 : ℤ)^r * u) (hb : b = (2 : ℤ)^s * v)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hv0 : v ≠ 0)
    (hrs : s ≤ r) :
    HasOddDenominator ((a : ℚ) / b) :=
  hasOddDenominator_of_twoFactorizations a b u v r s ha hb hu hv hv0 hrs

/-- A nonzero matrix entry together with its certified 2-adic factorization.
The unit part is odd; the recorded exponent is the 2-adic valuation. -/
structure PivotEntry (ι : Type*) where
  index : ι
  coefficient : ℤ
  valuation : ℕ
  unitPart : ℤ
  factorization : coefficient = (2 : ℤ)^valuation * unitPart
  unitPart_odd : unitPart % 2 = 1

theorem intTwoValuation_eq_zero_of_odd (u : ℤ) (hu : u % 2 = 1) :
    padicValInt 2 u = 0 := by
  have hnot : ¬ (2 : ℤ) ∣ u := by
    intro hd
    have hz := Int.dvd_iff_emod_eq_zero.mp hd
    omega
  exact padicValInt.eq_zero_of_not_dvd hnot

theorem OddFraction.value_twoValuation (q : OddFraction) (hn : q.numerator ≠ 0) :
    padicValRat 2 q.value = padicValInt 2 q.numerator := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hnum : (q.numerator : ℚ) ≠ 0 := by exact_mod_cast hn
  have hden : (q.denominator : ℚ) ≠ 0 := by exact_mod_cast q.denominator_ne
  rw [OddFraction.value, padicValRat.div hnum hden,
    padicValRat.of_int, padicValRat.of_int]
  rw [intTwoValuation_eq_zero_of_odd q.denominator q.denominator_odd]
  simp

/-- The factorization carried by a pivot candidate certifies that its stored
natural number is exactly its 2-adic valuation, not just a search key. -/
theorem PivotEntry.valuation_spec {ι : Type*} (p : PivotEntry ι) :
    padicValInt 2 p.coefficient = p.valuation := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hu0 : p.unitPart ≠ 0 := by
    intro hz
    have h := p.unitPart_odd
    rw [hz] at h
    norm_num at h
  have hp0 : (2 : ℤ)^p.valuation ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [p.factorization, padicValInt.mul hp0 hu0]
  have hpow : padicValInt 2 ((2 : ℤ)^p.valuation) = p.valuation := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow, padicValNat_self]
  rw [hpow, intTwoValuation_eq_zero_of_odd p.unitPart p.unitPart_odd]
  simp

/-- Extract the exact power-of-two valuation and the remaining odd part of an
integer.  `padicValInt` is the pinned computable `maxPowDvdDiv` routine. -/
def integerTwoFactorization (z : ℤ) : ℕ × ℤ :=
  let e := padicValInt 2 z
  (e, z / (2 : ℤ)^e)

theorem integerTwoFactorization_spec {z : ℤ} (hz : z ≠ 0) :
    z = (2 : ℤ)^(integerTwoFactorization z).1 * (integerTwoFactorization z).2 ∧
      (integerTwoFactorization z).2 % 2 = 1 := by
  let e := padicValInt 2 z
  let u := z / (2 : ℤ)^e
  have hdiv : (2 : ℤ)^e ∣ z := by
    exact padicValInt_dvd z
  have hfac : z = (2 : ℤ)^e * u := by
    dsimp [u]
    calc
      z = (z / (2 : ℤ)^e) * (2 : ℤ)^e := (Int.ediv_mul_cancel hdiv).symm
      _ = _ := by ring
  have hnext : ¬ (2 : ℤ)^(e+1) ∣ z := by
    intro h
    have hle := (padicValInt_dvd_iff_of_ne_one (p:=2) (by norm_num) (e+1) z).mp h
    rcases hle with hzero | hle
    · exact hz hzero
    · omega
  have hu : u % 2 = 1 := by
    have hnot : ¬ (2 : ℤ) ∣ u := by
      intro h
      have hzmod := Int.dvd_iff_emod_eq_zero.mp h
      have hpowdiv : (2 : ℤ)^(e+1) ∣ z := by
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        rw [hfac, pow_succ]
        rw [hk]
        ring
      exact hnext hpowdiv
    have hmod := Int.emod_two_eq_zero_or_one u
    rcases hmod with hmod | hmod
    · exact False.elim (hnot (Int.dvd_iff_emod_eq_zero.mpr hmod))
    · exact hmod
  constructor
  · simpa [integerTwoFactorization, e, u] using hfac
  · simpa [integerTwoFactorization, e, u] using hu

/-- Build a pivot candidate effectively from any nonzero integer coefficient. -/
def PivotEntry.ofInt {ι : Type*} (index : ι) (z : ℤ) (hz : z ≠ 0) :
    PivotEntry ι where
  index := index
  coefficient := z
  valuation := (integerTwoFactorization z).1
  unitPart := (integerTwoFactorization z).2
  factorization := (integerTwoFactorization_spec hz).1
  unitPart_odd := (integerTwoFactorization_spec hz).2

/-- The 2-adic exponent of a nonzero integer, as a projection of the computable
factorization `integerTwoFactorization`. -/
def twoExp (z : ℤ) : ℕ := (integerTwoFactorization z).1

/-- The odd part of a nonzero integer, as a projection of the computable
factorization `integerTwoFactorization`. -/
def oddPart (z : ℤ) : ℤ := (integerTwoFactorization z).2

theorem twoExp_mul_oddPart {z : ℤ} (hz : z ≠ 0) :
    z = (2 : ℤ)^(twoExp z) * oddPart z :=
  (integerTwoFactorization_spec hz).1

theorem oddPart_odd {z : ℤ} (hz : z ≠ 0) : oddPart z % 2 = 1 :=
  (integerTwoFactorization_spec hz).2

theorem twoExp_eq_valuation {z : ℤ} (hz : z ≠ 0) : twoExp z = padicValInt 2 z := by
  have h := (PivotEntry.ofInt () z hz).valuation_spec
  simpa [PivotEntry.ofInt, twoExp, integerTwoFactorization] using h.symm

theorem oddPart_ne_zero {z : ℤ} (hz : z ≠ 0) : oddPart z ≠ 0 := by
  intro hz0
  have hodd := oddPart_odd hz
  rw [hz0] at hodd
  norm_num at hodd

/-- Clear a rational pivot ratio explicitly.  If the pivot has minimum
2-adic valuation, dividing by it remains in `Z_(2)`; the formula stores the
odd part of the pivot numerator as the new denominator. -/
def OddFraction.pivotRatio (entry pivot : OddFraction)
    (he : entry.numerator ≠ 0) (hp : pivot.numerator ≠ 0)
    (hle : padicValInt 2 pivot.numerator ≤ padicValInt 2 entry.numerator) :
    OddFraction := by
  have horder : twoExp pivot.numerator ≤ twoExp entry.numerator := by
    rw [twoExp_eq_valuation hp, twoExp_eq_valuation he]
    exact hle
  refine ⟨(2 : ℤ)^(twoExp entry.numerator - twoExp pivot.numerator) *
      oddPart entry.numerator * pivot.denominator,
    oddPart pivot.numerator * entry.denominator, ?_, ?_⟩
  · rw [Int.mul_emod, oddPart_odd hp, entry.denominator_odd]
    norm_num
  · exact mul_ne_zero (oddPart_ne_zero hp) entry.denominator_ne

theorem OddFraction.value_pivotRatio (entry pivot : OddFraction)
    (he : entry.numerator ≠ 0) (hp : pivot.numerator ≠ 0)
    (hle : padicValInt 2 pivot.numerator ≤ padicValInt 2 entry.numerator) :
    (entry.pivotRatio pivot he hp hle).value = entry.value / pivot.value := by
  have horder : twoExp pivot.numerator ≤ twoExp entry.numerator := by
    rw [twoExp_eq_valuation hp, twoExp_eq_valuation he]
    exact hle
  have hE : (entry.numerator : ℚ) =
      (2 : ℚ)^(twoExp entry.numerator) * (oddPart entry.numerator : ℚ) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (twoExp_mul_oddPart he)
    push_cast at h
    exact h
  have hP : (pivot.numerator : ℚ) =
      (2 : ℚ)^(twoExp pivot.numerator) * (oddPart pivot.numerator : ℚ) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (twoExp_mul_oddPart hp)
    push_cast at h
    exact h
  have hpow : (2 : ℚ)^(twoExp entry.numerator) =
      (2 : ℚ)^(twoExp pivot.numerator) *
        (2 : ℚ)^(twoExp entry.numerator - twoExp pivot.numerator) := by
    rw [← pow_add, Nat.add_sub_of_le horder]
  simp only [OddFraction.value, OddFraction.pivotRatio]
  conv_rhs => rw [hE, hP, hpow]
  have hd : (entry.denominator : ℚ) ≠ 0 := by exact_mod_cast entry.denominator_ne
  have hpd : (pivot.denominator : ℚ) ≠ 0 := by exact_mod_cast pivot.denominator_ne
  have hu : ((oddPart pivot.numerator : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast oddPart_ne_zero hp
  have h2p : (2 : ℚ)^(twoExp pivot.numerator) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp

/-- Executable least-valuation pivot selection. Ties are resolved by the
order of the finite row-major candidate stream. -/
def selectLeastValuationPivot {ι : Type*} (entries : List (PivotEntry ι)) :
    Option (PivotEntry ι) := entries.argmin PivotEntry.valuation

theorem selectLeastValuationPivot_spec {ι : Type*}
    (entries : List (PivotEntry ι)) (hne : entries ≠ []) :
    ∃ pivot, selectLeastValuationPivot entries = some pivot ∧
      pivot ∈ entries ∧ ∀ entry ∈ entries, pivot.valuation ≤ entry.valuation := by
  have hsome : selectLeastValuationPivot entries ≠ none := by
    simp [selectLeastValuationPivot, List.argmin_eq_none, hne]
  obtain ⟨pivot, hpivot⟩ := Option.ne_none_iff_exists'.mp hsome
  have hselected : entries.argmin PivotEntry.valuation = some pivot := by
    simpa [selectLeastValuationPivot] using hpivot
  have hmem : pivot ∈ entries.argmin PivotEntry.valuation := by
    rw [hselected]
    simp
  refine ⟨pivot, hpivot, ?_, ?_⟩
  · exact List.argmin_mem hmem
  · intro entry he
    exact List.le_of_mem_argmin he hmem

/-- Skip zero entries and compute exact pivot factorizations for the rest. -/
def intPivotCandidate? {ι : Type*} (entry : ι × ℤ) : Option (PivotEntry ι) :=
  if hz : entry.2 = 0 then none else some (PivotEntry.ofInt entry.1 entry.2 hz)

def selectIntPivot {ι : Type*} (entries : List (ι × ℤ)) :
    Option (PivotEntry ι) :=
  selectLeastValuationPivot (entries.filterMap intPivotCandidate?)

theorem selectIntPivot_spec {ι : Type*} (entries : List (ι × ℤ))
    (hnz : ∃ entry ∈ entries, entry.2 ≠ 0) :
    ∃ pivot, selectIntPivot entries = some pivot ∧
      pivot ∈ entries.filterMap intPivotCandidate? ∧
      ∀ entry ∈ entries.filterMap intPivotCandidate?,
        padicValInt 2 pivot.coefficient ≤ padicValInt 2 entry.coefficient := by
  have hne : entries.filterMap intPivotCandidate? ≠ [] := by
    intro hnil
    rcases hnz with ⟨entry, hentry, hcoeff⟩
    have hmem : PivotEntry.ofInt entry.1 entry.2 hcoeff ∈
        entries.filterMap intPivotCandidate? := by
      apply List.mem_filterMap.mpr
      refine ⟨entry, hentry, ?_⟩
      simp [intPivotCandidate?, hcoeff]
    simp [hnil] at hmem
  obtain ⟨pivot, hselect, hpivot, hmin⟩ :=
    selectLeastValuationPivot_spec (entries.filterMap intPivotCandidate?) hne
  refine ⟨pivot, hselect, hpivot, ?_⟩
  intro entry hentry
  have hval := hmin entry hentry
  rw [← pivot.valuation_spec, ← entry.valuation_spec] at hval
  exact hval

/-- The cleared integer stream is generated from the explicit numerators of
the rational candidate stream; no common denominator or existential choice
is needed because all stored denominators are odd. -/
def clearOddFractionStream {ι : Type*} (entries : List (ι × OddFraction)) :
    List (ι × ℤ) := entries.map fun e => (e.1, e.2.numerator)

def selectOddFractionPivot {ι : Type*} (entries : List (ι × OddFraction)) :
    Option (PivotEntry ι) := selectIntPivot (clearOddFractionStream entries)

theorem selectOddFractionPivot_spec {ι : Type*}
    (entries : List (ι × OddFraction))
    (hnz : ∃ e ∈ entries, e.2.numerator ≠ 0) :
    ∃ pivot source, selectOddFractionPivot entries = some pivot ∧
      source ∈ entries ∧ pivot.index = source.1 ∧
      pivot.coefficient = source.2.numerator ∧ source.2.numerator ≠ 0 ∧
      ∀ other ∈ entries, other.2.numerator ≠ 0 →
        padicValRat 2 source.2.value ≤ padicValRat 2 other.2.value := by
  have hclear : ∃ e ∈ clearOddFractionStream entries, e.2 ≠ 0 := by
    rcases hnz with ⟨e, he, hnum⟩
    exact ⟨(e.1, e.2.numerator), List.mem_map.mpr ⟨e, he, rfl⟩, hnum⟩
  obtain ⟨pivot, hselect, hpivot, hmin⟩ :=
    selectIntPivot_spec (clearOddFractionStream entries) hclear
  rcases List.mem_filterMap.mp hpivot with ⟨cleared, hcleared, hmap⟩
  rcases List.mem_map.mp hcleared with ⟨source, hsource, hsourceCleared⟩
  have hnum : cleared.2 ≠ 0 := by
    intro hz
    simp [intPivotCandidate?, hz] at hmap
  have hentry : pivot = PivotEntry.ofInt cleared.1 cleared.2 hnum := by
    simp [intPivotCandidate?, hnum] at hmap
    exact hmap.symm
  have hsourceIdx : source.1 = cleared.1 := congrArg Prod.fst hsourceCleared
  have hsourceNum : source.2.numerator = cleared.2 := congrArg Prod.snd hsourceCleared
  have hidx : pivot.index = source.1 := by
    rw [hentry]
    change cleared.1 = source.1
    exact hsourceIdx.symm
  have hcoeff : pivot.coefficient = source.2.numerator := by
    rw [hentry]
    change cleared.2 = source.2.numerator
    exact hsourceNum.symm
  refine ⟨pivot, source, hselect, hsource, hidx, hcoeff, ?_, ?_⟩
  · rw [hsourceNum]
    exact hnum
  · intro other hother hotherNum
    have hotherCleared : (other.1, other.2.numerator) ∈ clearOddFractionStream entries :=
      List.mem_map.mpr ⟨other, hother, rfl⟩
    have hotherPivot : PivotEntry.ofInt other.1 other.2.numerator hotherNum ∈
        (clearOddFractionStream entries).filterMap intPivotCandidate? := by
      apply List.mem_filterMap.mpr
      refine ⟨(other.1, other.2.numerator), hotherCleared, ?_⟩
      simp [intPivotCandidate?, hotherNum]
    have hv := hmin (PivotEntry.ofInt other.1 other.2.numerator hotherNum) hotherPivot
    rw [hcoeff] at hv
    have hv' : padicValInt 2 source.2.numerator ≤ padicValInt 2 other.2.numerator := by
      simpa [PivotEntry.ofInt] using hv
    have hvInt : (padicValInt 2 source.2.numerator : ℤ) ≤
        padicValInt 2 other.2.numerator := by exact_mod_cast hv'
    rw [← source.2.value_twoValuation (by rw [hsourceNum]; exact hnum),
      ← other.2.value_twoValuation hotherNum] at hvInt
    exact hvInt

/-- The multiplier used to clear any entry after a least-valuation pivot is
again represented with an odd denominator. -/
theorem pivotRowMultiplier_oddDenominator {ι : Type*}
    (pivot entry : PivotEntry ι) (hle : pivot.valuation ≤ entry.valuation) :
    HasOddDenominator ((entry.coefficient : ℚ) / pivot.coefficient) := by
  exact hasOddDenominator_of_twoFactorizations
    entry.coefficient pivot.coefficient entry.unitPart pivot.unitPart
    entry.valuation pivot.valuation entry.factorization pivot.factorization
    entry.unitPart_odd pivot.unitPart_odd
    (by
      intro hz
      have hodd := pivot.unitPart_odd
      rw [hz] at hodd
      norm_num at hodd)
    hle

/-- One row-addition pivot step and its explicit inverse. -/
def pivotRowStep {n : ℕ} (c : ℚ)
    (rows : (Fin n → ℚ) × (Fin n → ℚ)) :
    (Fin n → ℚ) × (Fin n → ℚ) :=
  (rows.1, fun i => rows.2 i - c * rows.1 i)

def pivotRowStepInverse {n : ℕ} (c : ℚ)
    (rows : (Fin n → ℚ) × (Fin n → ℚ)) :
    (Fin n → ℚ) × (Fin n → ℚ) :=
  (rows.1, fun i => rows.2 i + c * rows.1 i)

theorem pivotRowStep_inverse {n : ℕ} (c : ℚ)
    (rows : (Fin n → ℚ) × (Fin n → ℚ)) :
    pivotRowStepInverse c (pivotRowStep c rows) = rows := by
  rcases rows with ⟨p, r⟩
  apply Prod.ext
  · rfl
  · funext i
    simp [pivotRowStepInverse, pivotRowStep]

theorem pivotRowStepInverse_inverse {n : ℕ} (c : ℚ)
    (rows : (Fin n → ℚ) × (Fin n → ℚ)) :
    pivotRowStep c (pivotRowStepInverse c rows) = rows := by
  rcases rows with ⟨p, r⟩
  apply Prod.ext
  · rfl
  · funext i
    simp [pivotRowStepInverse, pivotRowStep]

/-- The selected multiplier zeros the target's pivot-column coefficient. -/
theorem pivotRowStep_clears {n : ℕ} (pivot target : Fin n → ℚ) (j : Fin n)
    (hpivot : pivot j ≠ 0) :
    (pivotRowStep ((target j) / (pivot j)) (pivot, target)).2 j = 0 := by
  simp [pivotRowStep]
  field_simp
  ring

/-- One elementary row addition in an ambient matrix.  The source row is
unchanged, so negating the coefficient gives the inverse operation.

The index type is arbitrary (not a `Fin` size): the pivot stage works on the shape
`Fin r ⊕ Unit` of `Interchange.finSuccSumUnit`, and the swap computations of
`AdaptiveTape.InterchangeLeastValuationPivot` act on that shape directly. -/
structure RowAdd (ι : Type*) where
  source : ι
  target : ι
  coeff : ℚ
  distinct : source ≠ target
  coeff_local : HasOddDenominator coeff

def applyRowAdd {ι κ : Type*} [DecidableEq ι] (op : RowAdd ι)
    (M : ι → κ → ℚ) : ι → κ → ℚ :=
  fun i j => if i = op.target then M i j - op.coeff * M op.source j else M i j

def inverseRowAdd {ι : Type*} (op : RowAdd ι) : RowAdd ι :=
  ⟨op.source, op.target, -op.coeff, op.distinct,
    hasOddDenominator_neg op.coeff_local⟩

def RowsLocal {ι κ : Type*} (M : ι → κ → ℚ) : Prop :=
  ∀ i j, HasOddDenominator (M i j)

theorem applyRowAdd_local {ι κ : Type*} [DecidableEq ι] (op : RowAdd ι)
    (M : ι → κ → ℚ) (hM : RowsLocal M) :
    RowsLocal (applyRowAdd op M) := by
  intro i j
  unfold applyRowAdd
  split
  · simpa [sub_eq_add_neg] using hasOddDenominator_add (hM i j)
      (hasOddDenominator_neg (hasOddDenominator_mul op.coeff_local (hM op.source j)))
  · exact hM i j

theorem applyRowAdd_inverse {ι κ : Type*} [DecidableEq ι] (op : RowAdd ι)
    (M : ι → κ → ℚ) :
    applyRowAdd (inverseRowAdd op) (applyRowAdd op M) = M := by
  funext i j
  by_cases hi : i = op.target
  · subst hi
    simp [applyRowAdd, inverseRowAdd, op.distinct]
  · simp [applyRowAdd, inverseRowAdd, hi]

theorem applyRowAddInverse_inverse {ι κ : Type*} [DecidableEq ι] (op : RowAdd ι)
    (M : ι → κ → ℚ) :
    applyRowAdd op (applyRowAdd (inverseRowAdd op) M) = M := by
  funext i j
  by_cases hi : i = op.target
  · subst hi
    simp [applyRowAdd, inverseRowAdd, op.distinct]
  · simp [applyRowAdd, inverseRowAdd, hi]

/-- A finite sequence of row operations.  Its inverse is the reversed list
of the individual inverse operations. -/
def runRowAdds {ι κ : Type*} [DecidableEq ι] : List (RowAdd ι) →
    (ι → κ → ℚ) → (ι → κ → ℚ)
  | [], M => M
  | op :: ops, M => runRowAdds ops (applyRowAdd op M)

theorem runRowAdds_append {ι κ : Type*} [DecidableEq ι] (xs ys : List (RowAdd ι))
    (M : ι → κ → ℚ) :
    runRowAdds (xs ++ ys) M = runRowAdds ys (runRowAdds xs M) := by
  induction xs generalizing M with
  | nil => rfl
  | cons op ops ih => simp [runRowAdds, ih]

theorem runRowAdds_inverse {ι κ : Type*} [DecidableEq ι] (ops : List (RowAdd ι))
    (M : ι → κ → ℚ) :
    runRowAdds (ops.reverse.map inverseRowAdd) (runRowAdds ops M) = M := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons, List.map_append, runRowAdds_append]
    simp only [List.map_singleton, runRowAdds]
    rw [ih (applyRowAdd op M)]
    exact applyRowAdd_inverse op M

theorem runRowAdds_local {ι κ : Type*} [DecidableEq ι] (ops : List (RowAdd ι))
    (M : ι → κ → ℚ) (hM : RowsLocal M) :
    RowsLocal (runRowAdds ops M) := by
  induction ops generalizing M with
  | nil => exact hM
  | cons op ops ih =>
    simpa [runRowAdds] using ih (applyRowAdd op M) (applyRowAdd_local op M hM)

end AdaptiveTape

#print axioms AdaptiveTape.hasOddDenominator_of_twoFactorizations
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

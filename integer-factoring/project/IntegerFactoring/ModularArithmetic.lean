/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean
import Mathlib.Data.Nat.Bits

namespace IntegerFactoring

/-- Consume one exponent digit, most significant first. -/
def modularPowerStep (n a r : Nat) (b : Bool) : Nat :=
  (r * r * (if b then a else 1)) % n

/-- Modular powering on most-significant-first digits. The zero-modulus case
is rejected so that every intermediate residue has a bounded width. -/
def modularPowerWord (n a : Nat) (digits : List Bool) : Nat :=
  if n = 0 then 0 else digits.foldl (modularPowerStep n a) (1 % n)

def exponentDigit (e : Nat) (b : Bool) : Nat :=
  e + e + (if b then 1 else 0)

def littleEndianValue (digits : List Bool) : Nat :=
  digits.foldr (fun b e => exponentDigit e b) 0

theorem littleEndianValue_eq_foldr_bit (digits : List Bool) :
    littleEndianValue digits = digits.foldr Nat.bit 0 := by
  have hd : (fun b v => exponentDigit v b) = Nat.bit := by
    funext b v
    cases b <;> simp [exponentDigit, Nat.bit_val, Nat.two_mul]
  simp only [littleEndianValue, hd]

theorem littleEndianValue_bits (n : Nat) : littleEndianValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [littleEndianValue]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    change exponentDigit (littleEndianValue n.bits) b = Nat.bit b n
    rw [ih, Nat.bit_val]
    cases b <;> simp [exponentDigit, Nat.two_mul]

private theorem littleEndianValue_cons (b : Bool) (digits : List Bool) :
    littleEndianValue (b :: digits) = exponentDigit (littleEndianValue digits) b := rfl

theorem exponentWord_decomposition (digits : List Bool) :
    littleEndianValue digits =
      2 ^ (digits.takeWhile (! ·)).length * littleEndianValue (digits.dropWhile (! ·)) := by
  induction digits with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true => simp [List.takeWhile, List.dropWhile]
    | false =>
      have hstep :
          littleEndianValue (false :: rest) = 2 * littleEndianValue rest := by
        simp [littleEndianValue, exponentDigit, Nat.two_mul]
      simp [hstep, List.takeWhile, List.dropWhile, Nat.pow_succ]
      rw [ih]
      ac_rfl

theorem exponentWord_oddPart (digits : List Bool) (hn : littleEndianValue digits ≠ 0) :
    ∃ k, littleEndianValue (digits.dropWhile (! ·)) = 2 * k + 1 := by
  induction digits with
  | nil => exact (hn rfl).elim
  | cons b rest ih =>
    cases b with
    | false =>
      apply ih
      intro hz
      apply hn
      simp [littleEndianValue_cons, exponentDigit, hz]
    | true =>
      refine ⟨littleEndianValue rest, ?_⟩
      simp [List.dropWhile, littleEndianValue_cons, exponentDigit, Nat.two_mul]

private theorem reduceModProduct (a b n : Nat) :
    (a % n * b) % n = (a * b) % n := by
  rw [Nat.mul_mod (a % n) b, Nat.mod_mod, ← Nat.mul_mod]

private theorem modularPowerStep_spec (n a e : Nat) (b : Bool) :
    modularPowerStep n a (a ^ e % n) b = a ^ exponentDigit e b % n := by
  unfold modularPowerStep
  rw [← reduceModProduct (a ^ e % n * (a ^ e % n)) (if b then a else 1) n]
  rw [← Nat.mul_mod (a ^ e) (a ^ e), reduceModProduct]
  cases b <;> simp [exponentDigit, Nat.pow_add, Nat.mul_assoc]

private theorem modularPowerFold_spec (n a : Nat) (digits : List Bool) (e : Nat) :
    digits.foldl (modularPowerStep n a) (a ^ e % n) =
      a ^ (digits.foldl exponentDigit e) % n := by
  induction digits generalizing e with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, modularPowerStep_spec]
    exact ih (exponentDigit e b)

theorem modularPowerWord_spec {n : Nat} (hn : n ≠ 0) (a : Nat) (digits : List Bool) :
    modularPowerWord n a digits = a ^ (digits.foldl exponentDigit 0) % n := by
  simpa [modularPowerWord, hn] using modularPowerFold_spec n a digits 0

theorem modularPowerWord_le (n a : Nat) (digits : List Bool) :
    modularPowerWord n a digits ≤ n := by
  by_cases hn : n = 0
  · simp [modularPowerWord, hn]
  · rw [modularPowerWord_spec hn]
    exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))

/-- One Euclidean remainder step. Zero is a fixed point in the second slot. -/
def euclidStep (s : Nat × Nat) : Nat × Nat :=
  if s.2 = 0 then s else (s.2, s.1 % s.2)

def euclidRound (s : Nat × Nat) : Nat × Nat := euclidStep (euclidStep s)

private theorem euclidStep_gcd (s : Nat × Nat) :
    (euclidStep s).1.gcd (euclidStep s).2 = s.1.gcd s.2 := by
  by_cases h : s.2 = 0
  · simp [euclidStep, h]
  · rw [euclidStep, if_neg h]
    change s.2.gcd (s.1 % s.2) = s.1.gcd s.2
    calc
      s.2.gcd (s.1 % s.2) = (s.1 % s.2).gcd s.2 := Nat.gcd_comm _ _
      _ = s.2.gcd s.1 := (Nat.gcd_rec _ _).symm
      _ = s.1.gcd s.2 := Nat.gcd_comm _ _

theorem euclidRound_halves (s : Nat × Nat) : 2 * (euclidRound s).2 ≤ s.2 := by
  obtain ⟨a, b⟩ := s
  by_cases hb : b = 0
  · subst b
    simp [euclidRound, euclidStep]
  let r := a % b
  change b ≠ 0 at hb
  have hr : r < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
  have hs : euclidStep (a, b) = (b, r) := by simp [euclidStep, hb, r]
  rw [euclidRound, hs]
  by_cases hz : r = 0
  · simp [euclidStep, hz]
  have hw : (euclidStep (b, r)).2 = b % r := by simp [euclidStep, hz]
  rw [hw]
  change 2 * (b % r) ≤ b
  by_cases hsmall : 2 * r ≤ b
  · have hmod : b % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    omega
  · have hdiff : b - r < r := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hr), Nat.mod_eq_of_lt hdiff]
    omega

/-- The ignored word fixes the number of Euclidean rounds. -/
def euclidWord (s : Nat × Nat) (rounds : List Bool) : Nat × Nat :=
  rounds.foldl (fun p _ => euclidRound p) s

private theorem euclidStep_le (s : Nat × Nat) (B : Nat) (ha : s.1 ≤ B) (hb : s.2 ≤ B) :
    (euclidStep s).1 ≤ B ∧ (euclidStep s).2 ≤ B := by
  by_cases hz : s.2 = 0
  · simpa [euclidStep, hz] using And.intro ha hb
  · rw [euclidStep, if_neg hz]
    exact ⟨hb, Nat.le_trans (Nat.mod_le _ _) ha⟩

theorem euclidWord_le (rounds : List Bool) (s : Nat × Nat) (B : Nat)
    (ha : s.1 ≤ B) (hb : s.2 ≤ B) :
    (euclidWord s rounds).1 ≤ B ∧ (euclidWord s rounds).2 ≤ B := by
  induction rounds generalizing s with
  | nil => exact ⟨ha, hb⟩
  | cons _ rounds ih =>
    have h := euclidStep_le s B ha hb
    have hh := euclidStep_le (euclidStep s) B h.1 h.2
    exact ih (euclidRound s) hh.1 hh.2

theorem euclidWord_spec (rounds : List Bool) (s : Nat × Nat)
    (h : s.2 < 2 ^ rounds.length) :
    euclidWord s rounds = (s.1.gcd s.2, 0) := by
  induction rounds generalizing s with
  | nil =>
    obtain ⟨a, b⟩ := s
    have hz : b = 0 := by
      change b < 1 at h
      omega
    simp [euclidWord, hz]
  | cons b rest ih =>
    have hn : (euclidRound s).2 < 2 ^ rest.length := by
      have hhalf := euclidRound_halves s
      rw [List.length_cons, Nat.pow_succ] at h
      omega
    change euclidWord (euclidRound s) rest = _
    rw [ih _ hn, euclidRound, euclidStep_gcd, euclidStep_gcd]

/-- A GCD is a usable answer exactly when it is a proper nontrivial divisor. -/
def properGcd (n x : Nat) : Option Nat :=
  let d := n.gcd x
  if 2 ≤ d ∧ d < n then some d else none

theorem properGcd_sound {n x d : Nat} (h : properGcd n x = some d) :
    2 ≤ d ∧ d < n ∧ d ∣ n := by
  by_cases hd : 2 ≤ n.gcd x ∧ n.gcd x < n
  · have he : n.gcd x = d := by simpa [properGcd, hd] using h
    subst d
    exact ⟨hd.1, hd.2, Nat.gcd_dvd_left _ _⟩
  · simp [properGcd, hd] at h

theorem properGcd_none_eq_one_of_lt {n x : Nat} (hn : 0 < n) (hx : 0 < x) (hxn : x < n)
    (h : properGcd n x = none) : n.gcd x = 1 := by
  have hg := Nat.gcd_pos_of_pos_left x hn
  have hlt := Nat.lt_of_le_of_lt (Nat.gcd_le_right n hx) hxn
  by_cases htwo : 2 ≤ n.gcd x
  · simp [properGcd, htwo, hlt] at h
  · omega

theorem properGcd_exposes {n x p q : Nat} (hn : 0 < n) (hp : 2 ≤ p)
    (hpn : p ∣ n) (hpx : p ∣ x) (hqn : q ∣ n) (hqx : ¬ q ∣ x) :
    properGcd n x ≠ none := by
  have hlow : 2 ≤ n.gcd x :=
    Nat.le_trans hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) (Nat.dvd_gcd hpn hpx))
  have hne : n.gcd x ≠ n := by
    intro he
    apply hqx
    exact Nat.dvd_trans hqn (he ▸ Nat.gcd_dvd_right n x)
  have hhigh : n.gcd x < n := by
    have := Nat.gcd_le_left x hn
    omega
  simp [properGcd, hlow, hhigh]

theorem dvd_predecessor_iff_mod_one {p r : Nat} (hp : 1 < p) (hr : 0 < r) :
    p ∣ r - 1 ↔ r % p = 1 := by
  constructor
  · intro hd
    calc
      r % p = (r - 1 + 1) % p := by congr 1; omega
      _ = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hp]
  · intro hm
    have h := Nat.mod_add_div r p
    rw [hm] at h
    exact ⟨r / p, by omega⟩

def squareMod (n r : Nat) : Nat := if n = 0 then 0 else (r * r) % n

theorem squareMod_le (n r : Nat) : squareMod n r ≤ n := by
  by_cases hn : n = 0
  · simp [squareMod, hn]
  · simpa [squareMod, hn] using Nat.le_of_lt (Nat.mod_lt (r * r) (Nat.pos_of_ne_zero hn))

def squareFactorStep (n : Nat) (s : Nat × Option Nat) : Nat × Option Nat :=
  (squareMod n s.1, s.2.elim (properGcd n (s.1 - 1)) some)

def squareFactorFold (n : Nat) (s : Nat × Option Nat) (ticks : List Bool) : Nat × Option Nat :=
  ticks.foldl (fun state _ => squareFactorStep n state) s

def squareFactor (n r : Nat) (ticks : List Bool) : Option Nat :=
  (squareFactorFold n (if n = 0 then 0 else r % n, none) ticks).2

private theorem squareFactorFold_hit (n r d : Nat) (ticks : List Bool) :
    (squareFactorFold n (r, some d) ticks).2 = some d := by
  induction ticks generalizing r with
  | nil => rfl
  | cons _ _ ih => exact ih (squareMod n r)

theorem squareFactorFold_sound (n : Nat) (ticks : List Bool) (s : Nat × Option Nat)
    (hs : ∀ d, s.2 = some d → 2 ≤ d ∧ d < n ∧ d ∣ n) :
    ∀ d, (squareFactorFold n s ticks).2 = some d → 2 ≤ d ∧ d < n ∧ d ∣ n := by
  induction ticks generalizing s with
  | nil => exact hs
  | cons _ _ ih =>
    apply ih (squareFactorStep n s)
    intro d hd
    cases he : s.2 with
    | none => exact properGcd_sound (by simpa [squareFactorStep, he] using hd)
    | some g => apply hs d; simpa [squareFactorStep, he] using hd

theorem squareFactor_sound {n r d : Nat} {ticks : List Bool}
    (h : squareFactor n r ticks = some d) : 2 ≤ d ∧ d < n ∧ d ∣ n :=
  squareFactorFold_sound n ticks (_, none) (by simp) d h

def squareResidue (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r => squareResidue n i (squareMod n r)

theorem squareResidue_spec {n : Nat} (hn : n ≠ 0) (i r : Nat) :
    squareResidue n i (r % n) = r ^ (2 ^ i) % n := by
  induction i generalizing r with
  | zero => simp [squareResidue]
  | succ i ih =>
    have hs : squareMod n (r % n) = (r * r) % n := by
      simp only [squareMod, if_neg hn]
      exact (Nat.mul_mod r r n).symm
    rw [squareResidue, hs, ih, ← Nat.pow_two r, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2]

theorem squareFactorFold_complete (n r i : Nat) (ticks : List Bool)
    (hi : i < ticks.length) (h : properGcd n (squareResidue n i r - 1) ≠ none) :
    (squareFactorFold n (r, none) ticks).2 ≠ none := by
  induction ticks generalizing r i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons _ ticks ih =>
    change (squareFactorFold n (squareMod n r, properGcd n (r - 1)) ticks).2 ≠ none
    cases hm : properGcd n (r - 1) with
    | some d => simp [hm, squareFactorFold_hit]
    | none =>
      cases i with
      | zero => exact (h hm).elim
      | succ i => exact ih (squareMod n r) i (by rw [List.length_cons] at hi; omega) h

theorem squareFactor_complete {n r i : Nat} {ticks : List Bool}
    (hi : i < ticks.length)
    (h : properGcd n (squareResidue n i (if n = 0 then 0 else r % n) - 1) ≠ none) :
    squareFactor n r ticks ≠ none :=
  squareFactorFold_complete n _ i ticks hi h

/-- An order-separating residue at any visited index suffices for a split. -/
theorem squareFactor_complete_pow {n a u i : Nat} {ticks : List Bool}
    (hn : n ≠ 0) (hi : i < ticks.length)
    (h : properGcd n (a ^ (u * 2 ^ i) % n - 1) ≠ none) :
    squareFactor n (a ^ u % n) ticks ≠ none := by
  apply squareFactor_complete hi
  rwa [if_neg hn, Nat.mod_mod, squareResidue_spec hn, ← Nat.pow_mul]

theorem squareFactorFold_le (n : Nat) (ticks : List Bool) (s : Nat × Option Nat)
    (hs : s.1 ≤ n) : (squareFactorFold n s ticks).1 ≤ n := by
  induction ticks generalizing s with
  | nil => exact hs
  | cons _ _ ih => exact ih (squareFactorStep n s) (squareMod_le n s.1)

/-- Bridge the exponent's canonical bit list to the arithmetic fold. -/
def modularPower (n a e : Nat) : Nat := modularPowerWord n a e.bits.reverse

theorem modularPower_spec {n : Nat} (hn : n ≠ 0) (a e : Nat) :
    modularPower n a e = a ^ e % n := by
  rw [modularPower, modularPowerWord_spec hn, List.foldl_reverse]
  change a ^ littleEndianValue e.bits % n = _
  rw [littleEndianValue_bits]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

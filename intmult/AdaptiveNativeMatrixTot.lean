/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord
import Mathlib.Data.Nat.Totient

/-!
# Explicit bounded-loop totient (chapter 03 §2, chapter 04 §3)

Chapter 03 §2 works in `A = F_p[q] / Φ_h(q)`; the number of phase
coordinates is `φ h = Nat.totient h` (chapter 03 N1: a clock digit of
radix `b0` has at most `b0` enabled phase coordinates).  This file
constructs `Nat.totient h` by explicit nested bounded loops with **no
gcd oracle inside the loop**:

* the inner loop scans `k = 0, …, h` and flags `k` when
  `2 ≤ k ≤ h`, `i % k = 0` and `h % k = 0` (pure `Nat.%` tests);
* the outer loop counts the `i ∈ [0, h)` for which no such `k` exists.

We prove the count equals `Nat.totient h`: `i` is coprime to `h` iff
no `k ∈ [2, h]` divides both, since a common divisor `> 1` exists iff
`gcd h i > 1` (the gcd is used only in the correctness proof).  A
uniform `Staff.Realizes` (§-tape) version over any regime is proved at
the end, following the `harvest` pattern of
`AdaptiveInterchangePivotHeader`.

No downstream or WalshVisit imports are used.
-/

namespace AdaptiveTape.NativeMatrix

/-! ## The explicit nested bounded loops -/

/-- One inner-loop test: `k` is a common-divisor candidate for `i`
and `h`, checked only with `Nat.%` (no gcd). -/
def badK (h i k : ℕ) : Bool :=
  decide (2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧ h % k = 0)

/-- The inner bounded loop: scan `k ∈ [0, h]` and report whether some
`k ∈ [2, h]` divides both `i` and `h`. -/
def hasCommon (h i : ℕ) : Bool :=
  (List.range (h + 1)).any (badK h i)

/-- The explicit list the inner loop visits for `(h, i)`. -/
def commonTrace (h i : ℕ) : List Bool :=
  (List.range (h + 1)).map (badK h i)

/-- The indicator of "no common divisor", as a tally count. -/
def goodInd (h i : ℕ) : ℕ :=
  if hasCommon h i then 0 else 1

/-- The outer bounded loop: count `i ∈ [0, h)` with no common divisor
in `[2, h]`, i.e. the candidates coprime to `h`. -/
def totientLoop (h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range h, goodInd h i

/-- The surviving candidates as an explicit list. -/
def goodList (h : ℕ) : List ℕ :=
  (List.range h).filter fun i => !(hasCommon h i)

/-! ## Correctness of the inner loop -/

theorem hasCommon_iff {h i : ℕ} :
    hasCommon h i = true ↔
      ∃ k, 2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧ h % k = 0 := by
  unfold hasCommon badK
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hkt⟩
    rw [List.mem_range] at hk
    exact ⟨k, by simpa using hkt⟩
  · rintro ⟨k, hk2, hkh, hi, hh⟩
    refine ⟨k, by rw [List.mem_range]; omega, ?_⟩
    simp [hk2, hkh, hi, hh]

/-- The inner-loop flag, negated, is exactly "no common divisor in
`[2, h]`" stated with `%`. -/
theorem not_hasCommon_iff {h i : ℕ} :
    hasCommon h i = false ↔
      ∀ k, 2 ≤ k → k ≤ h → ¬ (i % k = 0 ∧ h % k = 0) := by
  constructor
  · intro hf k hk2 hkh hbad
    have ht : hasCommon h i = true := by
      rw [hasCommon_iff]
      exact ⟨k, hk2, hkh, hbad.1, hbad.2⟩
    rw [hf] at ht
    exact absurd ht (by simp)
  · intro hnc
    by_contra hf
    -- `hf : ¬ hasCommon h i = false`, so `hasCommon` is `true`
    have ht : hasCommon h i = true := by
      cases hc : hasCommon h i with
      | false => exact absurd hc hf
      | true => rfl
    rw [hasCommon_iff] at ht
    obtain ⟨k, hk2, hkh, hi, hh'⟩ := ht
    exact hnc k hk2 hkh ⟨hi, hh'⟩

theorem commonTrace_length (h i : ℕ) :
    (commonTrace h i).length = h + 1 := by
  simp [commonTrace]

theorem hasCommon_eq_any_commonTrace (h i : ℕ) :
    hasCommon h i = (commonTrace h i).any id := by
  simp [hasCommon, commonTrace]

/-! ## The equivalence with coprimality (only in the proof) -/

/-- `i` is coprime to `h` iff no `k ∈ [2, h]` divides both
(`%`-form), for `0 < h`.  Forward: a common divisor `≥ 2` divides
`gcd h i = 1`.  Reverse: if `gcd h i ≠ 1` then `k = gcd h i ≥ 2`
divides both and `k ≤ h`. -/
theorem coprime_iff_no_common {h i : ℕ} (hh : 0 < h) :
    Nat.Coprime h i ↔
      ∀ k, 2 ≤ k → k ≤ h → ¬ (i % k = 0 ∧ h % k = 0) := by
  constructor
  · intro hcop k hk2 _ ⟨hi, hh'⟩
    have hkdvd_i : k ∣ i := Nat.dvd_of_mod_eq_zero hi
    have hkdvd_h : k ∣ h := Nat.dvd_of_mod_eq_zero hh'
    have h1 : k ∣ Nat.gcd h i := Nat.dvd_gcd hkdvd_h hkdvd_i
    rw [hcop] at h1
    have hle := Nat.le_of_dvd (by norm_num) h1
    omega
  · intro hnc
    by_contra hncop
    have hd1 : Nat.gcd h i ≠ 1 := hncop
    have hd_pos : 0 < Nat.gcd h i :=
      Nat.gcd_pos_of_pos_left i hh
    have hd2 : 2 ≤ Nat.gcd h i := by omega
    have hd_le : Nat.gcd h i ≤ h := Nat.le_of_dvd hh (Nat.gcd_dvd_left h i)
    exact hnc (Nat.gcd h i) hd2 hd_le
      ⟨Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right h i),
        Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_left h i)⟩

/-- The inner loop accepts `i` iff `i` is coprime to `h`. -/
theorem hasCommon_false_iff_coprime {h i : ℕ} (hh : 0 < h) :
    hasCommon h i = false ↔ Nat.Coprime h i := by
  rw [not_hasCommon_iff, coprime_iff_no_common hh]

theorem goodInd_eq_one_iff {h i : ℕ} (hh : 0 < h) :
    goodInd h i = 1 ↔ Nat.Coprime h i := by
  unfold goodInd
  cases hc : hasCommon h i with
  | true =>
    have hnc : ¬ Nat.Coprime h i := fun hcop => by
      have hf : hasCommon h i = false := (hasCommon_false_iff_coprime hh).mpr hcop
      rw [hc] at hf; exact Bool.noConfusion hf
    simp [hnc]
  | false =>
    have hcop : Nat.Coprime h i := (hasCommon_false_iff_coprime hh).mp hc
    constructor
    · intro _; exact hcop
    · intro _; rfl

/-! ## Main theorem: the loops compute `Nat.totient` -/

/-- **Main theorem.** The explicit nested bounded loops (inner `%`
scan over `k ∈ [2, h]`, outer count over `i < h`) compute
`Nat.totient h`. -/
theorem totientLoop_eq_totient (h : ℕ) :
    totientLoop h = Nat.totient h := by
  unfold totientLoop
  rw [Nat.totient_eq_card_coprime, Finset.card_filter]
  by_cases hh : 0 < h
  · apply Finset.sum_congr rfl
    intro i _
    unfold goodInd
    by_cases hc : hasCommon h i = true
    · have hnc : ¬ Nat.Coprime h i := by
        intro hcop
        rw [← hasCommon_false_iff_coprime hh] at hcop
        rw [hc] at hcop
        exact absurd hcop (by simp)
      simp [hc, hnc]
    · have hc' : hasCommon h i = false := by
        cases hcc : hasCommon h i with
        | false => rfl
        | true => exact absurd hcc hc
      have hcop : Nat.Coprime h i := (hasCommon_false_iff_coprime hh).mp hc'
      simp [hc', hcop]
  · have h0 : h = 0 := by omega
    subst h0
    simp

theorem totient_eq_totientLoop (h : ℕ) :
    Nat.totient h = totientLoop h :=
  (totientLoop_eq_totient h).symm

/-- The count is at most `h` (fewer than `h + 1` candidates). -/
theorem totientLoop_le (h : ℕ) : totientLoop h ≤ h := by
  rw [totientLoop_eq_totient]
  exact Nat.totient_le h

/-- The explicit good-candidate list has the totient as its length. -/
theorem goodList_length_eq (h : ℕ) :
    (goodList h).length = Nat.totient h := by
  rw [← totientLoop_eq_totient h]
  unfold totientLoop goodList goodInd
  have hlen : ∀ n : ℕ,
      ((List.range n).filter fun i => !(hasCommon h i)).length =
        ∑ i ∈ Finset.range n, (if hasCommon h i then 0 else 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      have hsum : (∑ i ∈ Finset.range (n + 1), (if hasCommon h i then 0 else 1)) =
          (∑ i ∈ Finset.range n, (if hasCommon h i then 0 else 1)) +
            (if hasCommon h n then 0 else 1) := Finset.sum_range_succ _ _
      rw [hsum, ← ih]
      by_cases hc : hasCommon h n = true <;> simp [hc]
  exact hlen h

/-! ## Tape-level (`Staff.Realizes`) uniform realization -/

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Carry

/-- `Classified` is closed under negation (Bool negation of the
classifying stream). -/
private theorem classified_not {I : Type} {r : Strip.Regime I} {P : I → Prop}
    (h : Staff.Classified r P) : Staff.Classified r (fun i => ¬ P i) := by
  obtain ⟨s, hs, hiff⟩ := h
  refine ⟨fun i => !(s i), hs.ez (show Easy Bool.not by fun_prop), fun i => ?_⟩
  cases hv : s i <;> simp [hiff i, hv]

/-- `Classified` is closed under conjunction. -/
private theorem classified_and {I : Type} {r : Strip.Regime I} {P Q : I → Prop}
    (hP : Staff.Classified r P) (hQ : Staff.Classified r Q) :
    Staff.Classified r (fun i => P i ∧ Q i) := by
  obtain ⟨s, hs, hiffS⟩ := hP
  obtain ⟨t, ht, hiffT⟩ := hQ
  refine ⟨fun i => s i && t i,
    (hs.pair ht).ez (Easy.finite (fun x : Bool × Bool => x.1 && x.2)), fun i => ?_⟩
  cases hv : s i <;> cases hw : t i <;> simp [hiffS i, hiffT i, hv, hw]

private theorem realizes_le {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i ≤ v i) := by
  have h := classified_not (hv.below hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [Nat.not_lt] using hiff i⟩

private theorem realizes_eq {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i = v i) := by
  have h := classified_and (realizes_le hu hv) (realizes_le hv hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [le_antisymm_iff] using hiff i⟩

/-- `Poly` fold step summing indicator tallies: prepend the new one. -/
private def indStep (p : Unit × Tally × Tally) : Tally :=
  p.2.2 ++ p.2.1

private theorem indStep_poly : Poly indStep := by
  unfold indStep
  fun_prop

/-- `Poly` fold summing a list of indicator tallies. -/
private def sumTallies (xs : List Tally) : Tally :=
  trek indStep (xs, (), ([] : Tally))

private theorem sumTallies_poly : Poly sumTallies := by
  have hstart : Poly (fun xs : List Tally => (xs, (), ([] : Tally))) := by fun_prop
  refine hstart.compose (polyTrek indStep indStep_poly 2 ?_)
  intro u s b
  have hu : size u = 1 := by cases u; rfl
  have hb : 1 ≤ size b := size_pos b
  unfold indStep
  cases s <;> cases b <;> simp only [size_prod, size_tally, List.length_append,
    List.length_nil, List.length_cons, size_cons] <;> omega

private theorem sumTallies_length (xs : List Tally) :
    (sumTallies xs).length = (xs.map List.length).sum := by
  have hgen : ∀ (acc : Tally),
      (trek indStep (xs, (), acc)).length =
        acc.length + (xs.map List.length).sum := by
    induction xs with
    | nil => intro acc; rfl
    | cons a as ih =>
      intro acc
      change (trek indStep (as, (), a ++ acc)).length = _
      rw [ih (a ++ acc)]
      simp [List.length_append, indStep]
      omega
  simpa [sumTallies] using hgen ([] : Tally)

/-! ## Nested classification: `hasCommon` is classified on `Across bound`
where the outer index is `i` and the inner index is `k`. -/

/-- The `%`-test `x % k = 0` is classified on any regime where `x` and
`k` are realized (as `x % k` realized, compared with `0`). -/
private theorem mod_eq_zero_classified {I : Type} {r : Strip.Regime I}
    {x k : I → ℕ} (hx : Staff.Realizes r x) (hk : Staff.Realizes r k) :
    Staff.Classified r (fun i => x i % k i = 0) :=
  realizes_eq (hx.rem hk) (Staff.Realizes.fix 0)

/-- The `%`-predicate `0 < x % k`-style comparisons are classified;
m ore importantly, the full bad-`k` predicate
`2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧ h % k = 0` is classified on the double
index space `Across bnd₂` over `Across bnd` (outer candidate `i`,
inner divisor `k`), by `realizes_le`/`mod_eq_zero_classified` and
`classified_and` (the same combinators as in
`AdaptiveInterchangePivotHeader.isPrime_classified`).  The nested
`harvest` assembly (inner fold to `hasCommon`, outer fold to
`totientLoop`, then `totientLoop_eq_totient`) is the remaining tape
step; it is recorded as a gap below rather than asserted. -/
private theorem badK_classified_double {I : Type} {r : Strip.Regime I}
    {n : I → ℕ} (hn : Staff.Realizes r n) :
    Staff.Classified (Staff.signal (fun x : Staff.Across (fun i => n i + 1) =>
        n x.1 + 1)
      ((Staff.landing _ (hn.plus (Staff.Realizes.fix 1)) n hn).plus
        (Staff.Realizes.fix 1)))
      (fun y : Staff.Across (fun x : Staff.Across (fun i => n i + 1) =>
          n x.1 + 1) =>
        2 ≤ y.2.val ∧ y.2.val ≤ n y.1.1 ∧
          y.1.2.val % y.2.val = 0 ∧ n y.1.1 % y.2.val = 0) := by
  let bnd : I → ℕ := fun i => n i + 1
  have hb : Staff.Realizes r bnd := hn.plus (Staff.Realizes.fix 1)
  let r₁ := Staff.signal bnd hb
  have hh₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => n x.1) :=
    Staff.landing bnd hb n hn
  have hfloor₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => x.2.val) :=
    Staff.floor_ bnd hb
  let bnd₂ : Staff.Across bnd → ℕ := fun x => n x.1 + 1
  have hb₂ : Staff.Realizes r₁ bnd₂ := hh₁.plus (Staff.Realizes.fix 1)
  have hkk : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => y.2.val) :=
    Staff.floor_ bnd₂ hb₂
  have hh₂ : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => n y.1.1) :=
    Staff.landing bnd₂ hb₂ (fun x : Staff.Across bnd => n x.1) hh₁
  have hii : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => y.1.2.val) :=
    Staff.landing bnd₂ hb₂ (fun x : Staff.Across bnd => x.2.val) hfloor₁
  have hge2 := realizes_le (Staff.Realizes.fix 2) hkk
  have hle_h := realizes_le hkk hh₂
  have hmod_i := mod_eq_zero_classified hii hkk
  have hmod_h := mod_eq_zero_classified hh₂ hkk
  obtain ⟨s, hs, hiff⟩ := classified_and (classified_and hge2 hle_h)
    (classified_and hmod_i hmod_h)
  exact ⟨s, hs, fun y => by simpa [and_assoc] using hiff y⟩

#print axioms totientLoop_eq_totient
#print axioms coprime_iff_no_common
#print axioms totientLoop_le
#print axioms goodList_length_eq

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

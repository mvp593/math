/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import AdaptiveNativePolyRange
import AdaptiveNativeAstraPivotDigits
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! # Cartesian tally word pack for `packEquiv` (LabelPack30)

Chapters 03 (§3 scalar reductions, §5 deterministic packing) and 04 (§1
trace-by-construction finite loops) of `intmult-handoff/completion-proof`.

Target: a `Poly` generator, on tally input `(tally p, tally n, tally (p^n))`
(the third component is the fuel/size bound `p^n`, included in the input),
of `List (List Tally)` enumerating all `n`-digit words over `Fin p` in lex
(big-endian) order, proved equal to

`List.ofFn fun i : Fin (p^n) => List.ofFn fun j : Fin n =>
  tally (((packEquiv p n).symm i) j).val`

where `packEquiv` is `AdaptiveTape.AstraPivot.Digits.packEquiv` (the task's
`NativeAstraChart.packEquiv` name does not exist; `Digits.pack` is the
big-endian `Fin.cat` packing, opened from `NativeFourier.Axis` in
`AdaptiveNativeAstraPivotDigits`, cf. `AdaptiveNativeAstraFourierBand`).

Construction: enumerate `i < p^n` by `rangeT (tally (p^n))`; for each `i`
extract digits by `n` steps of `(rem, div)`, each a `Poly` tally leaf
(`modTally` from `AdaptiveNativePriceStep`, `divTally` from `Staff.quot`),
iterated by `Poly.bounder` (each step adds at most a fixed multiple of
`size (tally p)` plus the current state).  No parameter is specialised:
`p` and `n` vary freely.  This is used twice nested for `labelIndex`.

Namespace `AdaptiveTape.StrokeMinor.LabelPack30`.  No downstream imports,
no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.LabelPack30

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.AstraPivot

/-! ## Division tally leaf (companion to `modTally`) -/

/-- Unary division of tallies, first component of `Staff.quot`. -/
def divTally (q : Tally × Tally) : Tally := (Staff.quot q).1

@[fun_prop]
theorem divTally_poly : Poly divTally := Staff.stable_q.fstCompose

theorem divTally_tally (a b : ℕ) :
    divTally (tally a, tally b) = tally (a / b) := by
  have h := Staff.quot_r a b
  simpa [divTally, Staff.box] using congrArg Prod.fst h

theorem divTally_length' (a b : Tally) :
    (divTally (a, b)).length = a.length / b.length := by
  have ha : a = tally a.length := tally_eq_of_length (by simp)
  have hb : b = tally b.length := tally_eq_of_length (by simp)
  conv_lhs => rw [ha, hb]
  rw [divTally_tally, tally_length]

/-! ## Digit extraction step and its iteration -/

/-- One extraction step: `(p, (i, rev)) ↦ (i / p, tally (i % p) :: rev)`. -/
def digitStep (q : Tally × (Tally × List Tally)) : Tally × List Tally :=
  (divTally (q.2.1, q.1), modTally (q.2.1, q.1) :: q.2.2)

@[fun_prop]
theorem digitStep_poly : Poly digitStep := by
  unfold digitStep
  fun_prop

theorem digitStep_size_le (x : Tally) (y : Tally × List Tally) :
    size (digitStep (x, y)) ≤ 4 * size x + size y := by
  rcases y with ⟨i, rev⟩
  have hsum : i.length / x.length + i.length % x.length ≤ i.length + x.length := by
    by_cases hx : x.length = 0
    · simp [hx]
    · have hlt : i.length % x.length < x.length :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hx)
      have hle : i.length / x.length ≤ i.length := Nat.div_le_self _ _
      omega
  have hdiv := divTally_length' i x
  have hmod := modTally_length' i x
  simp only [digitStep, size_prod, size_cons, size_tally, hdiv, hmod]
  omega

/-- The word extracted from an index tally by `n` digit steps: the second
component of the `n`-fold iterate of `digitStep` at `tally p`, starting
from `(tally i, [])`.  The list is big-endian: its head is the most
significant digit, since each new (more significant) digit is prepended. -/
def wordOf (q : (Tally × Tally) × Tally) : List Tally :=
  ((fun s : Tally × List Tally => digitStep (q.1.1, s))^[q.1.2.length]
    (q.2, ([] : List Tally))).2

theorem wordOf_poly : Poly wordOf := by
  have hb := Poly.bounder digitStep digitStep_poly 4 digitStep_size_le
  have hprep : Poly (fun q : (Tally × Tally) × Tally =>
      (q.1.2, q.1.1, q.2, ([] : List Tally))) := by
    have he : Easy (fun q : (Tally × Tally) × Tally =>
        (q.1.2, q.1.1, q.2, ([] : List Tally))) := by fun_prop
    exact he.poly
  have hcomp : Poly (fun q : (Tally × Tally) × Tally =>
      ((fun s : Tally × List Tally => digitStep (q.1.1, s))^[q.1.2.length]
        (q.2, ([] : List Tally))).2) :=
    (hprep.compose hb).sndCompose
  exact hcomp

/-- Exact iterate of the digit step on tally inputs: after `k` steps the
remaining tally is `tally (i / p^k)` and the accumulated list is the
big-endian digit list `ofFn (fun j => tally ((i / p^(k-1-j)) % p))`
prepended to the initial remainder list. -/
theorem iterate_digitStep (p : ℕ) :
    ∀ (k i : ℕ) (rev : List Tally),
      ((fun s : Tally × List Tally => digitStep (tally p, s))^[k]
          (tally i, rev)) =
        (tally (i / p ^ k),
          (List.ofFn fun j : Fin k => tally ((i / p ^ (k - 1 - j.val)) % p))
            ++ rev) := by
  intro k
  induction k with
  | zero =>
    intro i rev
    simp
  | succ k ih =>
    intro i rev
    rw [Function.iterate_succ_apply', ih i rev]
    simp only [digitStep, divTally_tally, modTally_tally]
    have hdiv : i / p ^ k / p = i / p ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hdiv]
    have hofn : (List.ofFn fun j : Fin (k + 1) =>
          tally ((i / p ^ (k + 1 - 1 - j.val)) % p)) =
        tally ((i / p ^ k) % p) ::
          (List.ofFn fun j : Fin k => tally ((i / p ^ (k - 1 - j.val)) % p)) := by
      rw [List.ofFn_succ]
      simp only [List.cons.injEq]
      constructor
      · simp
      · congr 1
        funext j
        have hexp : k + 1 - 1 - (j.succ).val = k - 1 - j.val := by
          simp only [Fin.val_succ]
          omega
        show tally ((i / p ^ (k + 1 - 1 - (j.succ).val)) % p) =
          tally ((i / p ^ (k - 1 - j.val)) % p)
        rw [hexp]
    rw [hofn]
    rfl

theorem wordOf_tally (p n i : ℕ) :
    wordOf ((tally p, tally n), tally i) =
      List.ofFn fun j : Fin n => tally ((i / p ^ (n - 1 - j.val)) % p) := by
  unfold wordOf
  simp only [tally_length]
  rw [iterate_digitStep]
  simp

/-! ## Digits of `packEquiv.symm`: big-endian extraction formula -/

/-- `packEquiv` acts as `pack` (it is `Equiv.ofBijective pack _`). -/
theorem packEquiv_apply {L : ℕ} {m : ℕ} (v : Fin m → Fin L) :
    Digits.packEquiv L m v = Digits.pack L m v := by
  unfold Digits.packEquiv
  exact Equiv.ofBijective_apply _ _ v

/-- The `j`-th digit of the word packed at `i` is
`(i / p^(n-1-j)) % p`: proved by induction on `n` unfolding the recursive
`Fin.cat` packing (`Digits.pack_val`); the tail of the unpacked word is
the unpacking of the remainder index. -/
theorem symm_digit {p : ℕ} :
    ∀ {n : ℕ} (i : Fin (p ^ n)) (j : Fin n),
      (((Digits.packEquiv p n).symm i) j).val =
        (i.val / p ^ (n - 1 - j.val)) % p := by
  intro n
  induction n with
  | zero =>
    intro i j
    exact Fin.elim0 j
  | succ n ih =>
    intro i j
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with hp0 | hp
      · subst hp0
        simp at i
        exact absurd i.isLt (by simp)
      · exact hp
    have hpn : 0 < p ^ n := pow_pos hp n
    set v := (Digits.packEquiv p (n + 1)).symm i with hv
    have hpack : Digits.pack p (n + 1) v = i := by
      have h : Digits.packEquiv p (n + 1) v = i := Equiv.apply_symm_apply _ _
      rwa [packEquiv_apply] at h
    have hval : i.val =
        (v 0).val * p ^ n + (Digits.pack p n (v ∘ Fin.succ)).val := by
      have h := congrArg Fin.val hpack
      rw [Digits.pack_val] at h
      exact h.symm
    have hb : (Digits.pack p n (v ∘ Fin.succ)).val < p ^ n :=
      (Digits.pack p n (v ∘ Fin.succ)).isLt
    cases j using Fin.cases with
    | zero =>
      have hexp : n + 1 - 1 - (0 : Fin (n + 1)).val = n := by simp
      rw [hexp]
      have hdiv : i.val / p ^ n = (v 0).val := by
        rw [hval]
        have e : (v 0).val * p ^ n + (Digits.pack p n (v ∘ Fin.succ)).val =
            (Digits.pack p n (v ∘ Fin.succ)).val + p ^ n * (v 0).val := by ring
        rw [e, Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt hb, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (v 0).isLt]
    | succ j =>
      have hexp : n + 1 - 1 - (j.succ).val = n - 1 - j.val := by
        simp only [Fin.val_succ]
        omega
      rw [hexp]
      -- The tail word is the unpacking of the remainder index.
      have heq : (Digits.packEquiv p n).symm
            ⟨(Digits.pack p n (v ∘ Fin.succ)).val, hb⟩ = v ∘ Fin.succ := by
        rw [Equiv.symm_apply_eq, packEquiv_apply]
      have hdig : (v j.succ).val =
          ((Digits.pack p n (v ∘ Fin.succ)).val /
            p ^ (n - 1 - j.val)) % p := by
        have h := ih ⟨(Digits.pack p n (v ∘ Fin.succ)).val, hb⟩ j
        rw [heq] at h
        exact h
      rw [hdig]
      -- `i = b + p^(n-1-j) * (p^(j+1) * (v 0).val)`, so the digits agree.
      have hD : 0 < p ^ (n - 1 - j.val) := pow_pos hp _
      have hsplit : p ^ n =
          p ^ (n - 1 - j.val) * p ^ (j.val + 1) := by
        rw [← pow_add]
        congr 1
        have hj := j.isLt
        omega
      have hi_eq : i.val =
          (Digits.pack p n (v ∘ Fin.succ)).val +
            p ^ (n - 1 - j.val) * (p ^ (j.val + 1) * (v 0).val) := by
        have e : (v 0).val * p ^ n =
            p ^ (n - 1 - j.val) * (p ^ (j.val + 1) * (v 0).val) := by
          rw [hsplit]
          ring
        rw [hval, e]
        ring
      rw [hi_eq, Nat.add_mul_div_left _ _ hD]
      have hterm : p ^ (j.val + 1) * (v 0).val =
          p * (p ^ j.val * (v 0).val) := by
        rw [pow_succ]
        ring
      rw [hterm, Nat.add_mul_mod_self_left]

/-! ## The cartesian word pack -/

/-- All `n`-digit words over `Fin p`, as tally lists, in lex order.
Input `(tally p, tally n, tally (p^n))`; the third tally `tally (p^n)` is
the fuel/size bound enumerating the indices `i < p^n`. -/
def wordsT (q : Tally × Tally × Tally) : List (List Tally) :=
  (rangeT q.2.2).map (fun t => wordOf ((q.1, q.2.1), t))

/-- **`wordsT` is `Poly`**: it is `polyPush wordOf` over the `Poly` range
enumeration `rangeT` of the fuel tally, with the common data
`(tally p, tally n)`. -/
theorem wordsT_poly : Poly wordsT := by
  have hpush : Poly (polyPush wordOf) :=
    Poly.push (([] : Tally), ([] : Tally)) ([] : Tally) wordOf_poly
  have hprep : Poly (fun q : Tally × Tally × Tally =>
      ((q.1, q.2.1), rangeT q.2.2)) := by
    have h1 : Poly (fun q : Tally × Tally × Tally => ((q.1, q.2.1) : Tally × Tally)) := by
      have he : Easy (fun q : Tally × Tally × Tally => ((q.1, q.2.1) : Tally × Tally)) := by
        fun_prop
      exact he.poly
    have h2 : Poly (fun q : Tally × Tally × Tally => rangeT q.2.2) :=
      (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.2.2)).compose rangeT_poly
    exact h1.pair h2
  have heq : wordsT =
      fun q : Tally × Tally × Tally =>
        polyPush wordOf ((q.1, q.2.1), rangeT q.2.2) := by
    funext q
    rfl
  rw [heq]
  exact hprep.compose hpush

/-- **Main extensional theorem**: on the tally input
`(tally p, tally n, tally (p^n))`, `wordsT` is exactly the list of all
`n`-digit words over `Fin p` in lex (big-endian `packEquiv`) order,
`List.ofFn fun i : Fin (p^n) => List.ofFn fun j : Fin n =>
tally (((Digits.packEquiv p n).symm i) j).val`.  All of `p`, `n` vary. -/
theorem wordsT_tally (p n : ℕ) :
    wordsT (tally p, tally n, tally (p ^ n)) =
      List.ofFn fun i : Fin (p ^ n) =>
        List.ofFn fun j : Fin n =>
          tally (((Digits.packEquiv p n).symm i) j).val := by
  unfold wordsT
  rw [rangeT_tally]
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  funext i
  rw [wordOf_tally]
  congr 1
  funext j
  rw [symm_digit]

/-- Length of the pack: there are exactly `p^n` words. -/
theorem wordsT_tally_length (p n : ℕ) :
    (wordsT (tally p, tally n, tally (p ^ n))).length = p ^ n := by
  rw [wordsT_tally, List.length_ofFn]

/-- Every word in the pack has exactly `n` digits. -/
theorem wordsT_tally_word_length (p n : ℕ) {w : List Tally}
    (hw : w ∈ wordsT (tally p, tally n, tally (p ^ n))) :
    w.length = n := by
  rw [wordsT_tally] at hw
  simp only [List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  simp

/-- Entry readback: the `i`-th word of the pack is the digitwise tally
list of `(packEquiv p n).symm i`. -/
theorem wordsT_tally_getElem? (p n : ℕ) (i : Fin (p ^ n)) :
    (wordsT (tally p, tally n, tally (p ^ n)))[i.val]? =
      some (List.ofFn fun j : Fin n =>
        tally (((Digits.packEquiv p n).symm i) j).val) := by
  rw [wordsT_tally]
  simp [i.isLt]

#print axioms divTally_poly
#print axioms wordOf_poly
#print axioms symm_digit
#print axioms wordsT_poly
#print axioms wordsT_tally
#print axioms wordsT_tally_length

end AdaptiveTape.StrokeMinor.LabelPack30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

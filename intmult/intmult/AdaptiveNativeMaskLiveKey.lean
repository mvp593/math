/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveColumn
import OAI.Computability.IntegerMultiplication.Code.Decompose
import OAI.Computability.IntegerMultiplication.Code.Iter
import Mathlib.Data.Nat.PadicValNat

/-!
# An executable unary two-adic key on the tape

The streamed pivot selection of `AdaptiveNativeMaskLiveSelect` uses the arithmetic key
`entryKey v = padicValNat 2 v` as an *oracle*: nothing there says that the two-adic
valuation of a live mask count can be computed by a tape machine, nor that a comparison
of two such keys can.  This module supplies exactly that on the tape's own unary
representation (`Tally = List Unit`).

* `catalogTwo`, `half`, `parity` — unary halving and the low binary digit, from the
  **checked** base-2 `catalog` of `Code/Decompose` (one left-to-right pass,
  `easy_catalog`), with the exact arithmetical readings
  `half_tally : half (tally n) = tally (n / 2)` and
  `parity_tally : (parity (tally n)).val = n % 2`.
* `keyStep`, `keyTally` — one left fold over the unary word.  The state is
  `((value still being halved, key accumulated unary), done)`; the key is extended by one
  unit exactly when the flag is clear, the value is nonzero and its low digit is zero.
  That is precisely "count the leading zero binary digits", i.e. the two-adic valuation.
* `keyTally_tally` — **exactness against the real function**:
  `(keyTally (tally n)).length = padicValNat 2 n`, with no oracle.
* `keyTally_poly`, `keyTally_bounded` — the key is `Poly` in the unary input, hence a
  genuine `BoundedTask` with explicit time `C * (size v + 1) ^ e` and space
  `size v + time v`.
* `keyLt`, `keyLt_iff`, `keyLt_poly` — the executable unary comparison of two live tally
  records, exactly `entryKey` order, itself `Poly` on the pair of records.

Not claimed here: reachable stage geometry, the star ledger, later updated stages, or any
positional equality of selectors; the comparison is by key, not a total order on rows.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveKey

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-! ## 1. Unary halving and parity, from the checked base-2 catalog -/

/-- The checked base-2 unary catalog: quotient and low digit at once. -/
def catalogTwo (v : Tally) : Tally × Fin 2 := catalog 2 (by decide) v

theorem catalogTwo_easy : Easy catalogTwo := easy_catalog 2 (by decide)

/-- Unary halving. -/
def half (v : Tally) : Tally := (catalogTwo v).1

@[fun_prop]
theorem half_easy : Easy half := Easy.fstCompose catalogTwo_easy

/-- The low binary digit (the parity) of a unary number. -/
def parity (v : Tally) : Fin 2 := (catalogTwo v).2

@[fun_prop]
theorem parity_easy : Easy parity := Easy.sndCompose catalogTwo_easy

/-- The arithmetical content of the checked catalog: unary halving. -/
theorem half_tally_mul (n : ℕ) : (half (tally n)).length = n / 2 := by
  have h := len_catalog 2 (by decide) (tally n)
  simp only [tally_length, half, catalogTwo] at h ⊢
  have hr : (parity (tally n)).val < 2 := (parity (tally n)).isLt
  simp only [parity, catalogTwo] at hr
  omega

/-- The arithmetical content of the checked catalog: the low binary digit. -/
theorem parity_tally_val (n : ℕ) : (parity (tally n)).val = n % 2 := by
  have h := len_catalog 2 (by decide) (tally n)
  simp only [tally_length, parity, catalogTwo] at h ⊢
  have hr : (parity (tally n)).val < 2 := (parity (tally n)).isLt
  simp only [parity, catalogTwo] at hr
  omega

/-- The exact arithmetical reading of unary halving. -/
theorem half_tally (n : ℕ) : half (tally n) = tally (n / 2) := by
  rw [AdaptiveTape.InterchangeNativeMaskLiveColumn.eq_replicate_unit
    (l := half (tally n)), half_tally_mul n]
  rfl

/-! ## 2. The key step: strip digits while the flag is clear, the value nonzero, and even -/

/-- Indicator list of a boolean: `[]` for `false`, `[()]` for `true`. -/
def flagTally (b : Bool) : Tally := tally (if b then 1 else 0)

@[fun_prop]
theorem flagTally_easy : Easy flagTally :=
  Easy.finite (fun b : Bool => tally (if b then 1 else 0))

/-- Indicator list of "the unary value is nonzero". -/
def nonzeroTally (v : Tally) : Tally := List.casesOn v [] (fun _ _ => [()])

@[fun_prop]
theorem nonzeroTally_easy : Easy nonzeroTally :=
  Easy.listCase ([] : Tally) (Easy.const [()])

/-- Indicator list of "the low binary digit is zero". -/
def zeroDigit (r : Fin 2) : Tally := tally (if r.val = 0 then 1 else 0)

@[fun_prop]
theorem zeroDigit_easy : Easy zeroDigit :=
  Easy.finite (fun r : Fin 2 => tally (if r.val = 0 then 1 else 0))

/-- The "low digit is zero" decision, linear on the finite digit type. -/
theorem decideZeroDigit_easy : Easy (fun r : Fin 2 => decide (r.val = 0)) :=
  Easy.finite (fun r : Fin 2 => decide (r.val = 0))

/-- `take` with a computed unary count is linear: cut, then project the prefix. -/
theorem take_easy {Z : Type} [Codec Z] {f g : Z → Tally} (hf : Easy f) (hg : Easy g) :
    Easy (fun z => (g z).take (f z).length) :=
  (easy_cut (hf.pair hg)).fstCompose

/-- The unary increment of one step: the conjunction of the three conditions. -/
def keyInc (x : (Tally × Tally) × Bool) : Tally :=
  ((flagTally (!x.2)).take (nonzeroTally x.1.1).length).take
    (zeroDigit (parity x.1.1)).length

@[fun_prop]
theorem keyInc_easy : Easy keyInc := by
  have h1 : Easy (fun x : (Tally × Tally) × Bool => flagTally (!x.2)) := by fun_prop
  have h2 : Easy (fun x : (Tally × Tally) × Bool => nonzeroTally x.1.1) := by fun_prop
  have h3 : Easy (fun x : (Tally × Tally) × Bool => zeroDigit (parity x.1.1)) := by fun_prop
  have h4 : Easy (fun x : (Tally × Tally) × Bool =>
      (flagTally (!x.2)).take (nonzeroTally x.1.1).length) := take_easy h2 h1
  exact take_easy h3 h4

/-- The first stage of the stop flag: done, or a nonzero low digit. -/
def keyDoneOdd (x : (Tally × Tally) × Bool) : Bool :=
  x.2 || !decide ((parity x.1.1).val = 0)

@[fun_prop]
theorem keyDoneOdd_easy : Easy keyDoneOdd := by
  have hpar : Easy (fun x : (Tally × Tally) × Bool => parity x.1.1) := by fun_prop
  have hdec : Easy (fun x : (Tally × Tally) × Bool => decide ((parity x.1.1).val = 0)) :=
    hpar.compose decideZeroDigit_easy
  have hd : Easy (fun x : (Tally × Tally) × Bool => !decide ((parity x.1.1).val = 0)) :=
    hdec.compose Iter.negate
  have hp : Easy (fun x : (Tally × Tally) × Bool => (x.2, !decide ((parity x.1.1).val = 0))) :=
    (Easy.snd (X := Tally × Tally) (Y := Bool)).pair hd
  have hres := hp.compose Iter.conn_easy
  unfold keyDoneOdd
  exact hres

/-- Emptiness of a unary value, decided. -/
theorem isEmptyTally_easy : Easy (fun v : Tally => decide (v.length = 0)) := by
  have hp : Easy (fun v : Tally => (v, ([] : Tally))) :=
    (Easy.identity : Easy (fun v : Tally => v)).pair (Easy.const [])
  have hl : Easy (fun p : Tally × Tally => decide (p.1.length = p.2.length)) :=
    Iter.linked (X := Unit) (Y := Unit)
  exact hp.compose hl

/-- The stop flag after one step: done stays done; a nonzero odd value, or the value
zero, finishes the scan. -/
def keyDone (x : (Tally × Tally) × Bool) : Bool :=
  keyDoneOdd x || decide (x.1.1.length = 0)

@[fun_prop]
theorem keyDone_easy : Easy keyDone := by
  have hfst : Easy (fun x : (Tally × Tally) × Bool => x.1.1) := by fun_prop
  have hemp : Easy (fun x : (Tally × Tally) × Bool => decide (x.1.1.length = 0)) :=
    hfst.compose isEmptyTally_easy
  have hres := (keyDoneOdd_easy.pair hemp).compose Iter.conn_easy
  unfold keyDone
  exact hres

/-- The selector state: `((value, key), done)`. -/
abbrev KeyState := (Tally × Tally) × Bool

/-- One step of the key scan. -/
def keyStep (s : KeyState × Unit) : KeyState :=
  ((half s.1.1.1, s.1.1.2 ++ keyInc s.1), keyDone s.1)

@[fun_prop]
theorem keyStep_easy : Easy keyStep := by
  have hinc : Easy (fun s : KeyState × Unit => keyInc s.1) := by fun_prop
  have hdone : Easy (fun s : KeyState × Unit => keyDone s.1) := by fun_prop
  have hhalf : Easy (fun s : KeyState × Unit => half s.1.1.1) := by fun_prop
  have hk : Easy (fun s : KeyState × Unit => s.1.1.2) := by fun_prop
  have happ : Easy (fun s : KeyState × Unit => s.1.1.2 ++ keyInc s.1) :=
    (hk.pair hinc).compose (Easy.append (X := Unit))
  exact (hhalf.pair happ).pair hdone

/-- **The executable two-adic key of a unary number.** -/
def keyTally (v : Tally) : Tally :=
  ((v.foldl (fun s u => keyStep (s, u)) ((v, []), false)).1.2)

/-! ## 3. Exactness: the fold counts the leading zero binary digits -/

/-- The two-adic valuation of an odd number vanishes. -/
theorem padicValNat_two_odd {a : ℕ} (h : a % 2 = 1) : padicValNat 2 a = 0 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  · refine padicValNat.eq_zero_iff.2 (Or.inr (Or.inr ?_))
    intro hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega

/-- Halving divides the two-adic valuation by exactly one step. -/
theorem padicValNat_two_even {a : ℕ} (h2 : a % 2 = 0) (h0 : a ≠ 0) :
    padicValNat 2 a = padicValNat 2 (a / 2) + 1 := by
  have hhalf : a / 2 ≠ 0 := by omega
  have ha : a = 2 * (a / 2) := by
    have := Nat.div_add_mod a 2
    omega
  conv_lhs => rw [ha]
  rw [padicValNat.mul (by norm_num) hhalf, padicValNat_self]
  omega

/-- The two-adic valuation never exceeds the number itself. -/
theorem padicValNat_two_le (n : ℕ) : padicValNat 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hle : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd h hd
    have hlt := Nat.lt_two_pow_self (n := padicValNat 2 n)
    omega

/-- One step, evaluated on a unary value. -/
theorem keyStep_tally (a : ℕ) (k : Tally) (d : Bool) :
    keyStep (((tally a, k), d), ()) =
      ((tally (a / 2), k ++ keyInc ((tally a, k), d)), keyDone ((tally a, k), d)) := by
  simp only [keyStep, half_tally]

/-- The nonzero indicator on a unary value. -/
theorem nonzeroTally_tally (a : ℕ) :
    nonzeroTally (tally a) = if a = 0 then ([] : Tally) else [()] := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; rfl
  · obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    rw [tally_succ]
    rfl

/-- The "low digit is zero" indicator on a unary value. -/
theorem zeroDigit_tally (a : ℕ) :
    zeroDigit (parity (tally a)) = if a % 2 = 0 then ([()] : Tally) else [] := by
  unfold zeroDigit
  rw [parity_tally_val]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, tally]

/-- The increment list at a clear flag. -/
theorem keyInc_tally_false (a : ℕ) (k : Tally) :
    keyInc ((tally a, k), false) = if a = 0 ∨ a % 2 = 1 then [] else [()] := by
  have h2 := nonzeroTally_tally a
  have h3 := zeroDigit_tally a
  dsimp only [keyInc, flagTally]
  rw [h2, h3]
  by_cases ha : a = 0
  · simp [tally, ha]
  · rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [tally, ha, h]
    · simp [tally, ha, h]

/-- The stop flag at a clear flag: set exactly at a zero or odd value. -/
theorem keyDone_tally_false (a : ℕ) (k : Tally) :
    keyDone ((tally a, k), false) = decide (a = 0 ∨ a % 2 = 1) := by
  have h1 : keyDoneOdd ((tally a, k), false) = !decide (a % 2 = 0) := by
    dsimp only [keyDoneOdd]
    rw [parity_tally_val]
    rfl
  have h2 : decide ((tally a).length = 0) = decide (a = 0) := by rw [tally_length]
  dsimp only [keyDone]
  rw [h1, h2]
  by_cases ha : a = 0
  · subst ha; simp
  · rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [ha, h]
    · simp [ha, h]

/-- A stopped scan keeps its key. -/
theorem fold_frozen (l : Tally) (v k : Tally) :
    (l.foldl (fun s u => keyStep (s, u)) ((v, k), true)).1.2 = k := by
  induction l generalizing v with
  | nil => rfl
  | cons u l ih =>
    rw [List.foldl_cons]
    have hinc : keyInc ((v, k), true) = [] := by
      have hf : flagTally (!true) = ([] : Tally) := rfl
      dsimp only [keyInc]
      rw [hf, List.take_nil, List.take_nil]
    have hdone : keyDone ((v, k), true) = true := by
      dsimp only [keyDone, keyDoneOdd]
      rfl
    simp only [keyStep, hinc, List.append_nil, hdone]
    exact ih (half v)

/-- **The count semantics of the scan**: over `m` unary steps from the value `a` with a
clear flag, the key grows by exactly `min m (padicValNat 2 a)`. -/
theorem fold_count (a m : ℕ) (k : Tally) :
    ((tally m).foldl (fun s u => keyStep (s, u)) ((tally a, k), false)).1.2.length
      = k.length + min m (padicValNat 2 a) := by
  induction m generalizing a k with
  | zero => simp [tally]
  | succ m ih =>
    rw [tally_succ, List.foldl_cons, keyStep_tally]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hdone : keyDone ((tally 0, k), false) = true := by
        rw [keyDone_tally_false]; simp
      have hinc : keyInc ((tally 0, k), false) = [] := by
        rw [keyInc_tally_false]; simp
      rw [hdone, hinc, List.append_nil, fold_frozen]
      simp
    · rcases Nat.mod_two_eq_zero_or_one a with he | ho
      · have ha' : a ≠ 0 := by omega
        have hdone : keyDone ((tally a, k), false) = false := by
          rw [keyDone_tally_false]; simp [he, ha']
        have hinc : keyInc ((tally a, k), false) = [()] := by
          rw [keyInc_tally_false]; simp [he, ha']
        rw [hdone, hinc, ih (a / 2) (k ++ [()]), padicValNat_two_even he ha']
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · have hdone : keyDone ((tally a, k), false) = true := by
          rw [keyDone_tally_false]; simp [ho]
        have hinc : keyInc ((tally a, k), false) = [] := by
          rw [keyInc_tally_false]; simp [ho]
        rw [hdone, hinc, List.append_nil, fold_frozen, padicValNat_two_odd ho]
        simp

/-- **Exactness of the executable key**: on the tape's own unary representation, the fold
computes exactly the two-adic valuation used by the selector. -/
theorem keyTally_tally (n : ℕ) : (keyTally (tally n)).length = padicValNat 2 n := by
  have h := fold_count n n []
  simp only [List.length_nil, Nat.zero_add] at h
  rw [keyTally, h, min_eq_right (padicValNat_two_le n)]

/-! ## 4. An explicit runtime and space bound: the key is a bounded tape task -/

/-- Halving never increases the size. -/
theorem size_half_le (v : Tally) : size (half v) ≤ size v := by
  have hv : v = tally v.length := by
    rw [tally]
    exact AdaptiveTape.InterchangeNativeMaskLiveColumn.eq_replicate_unit (l := v)
  rw [hv, half_tally, size_tally, size_tally]
  simp only [tally_length]
  omega

theorem keyInc_length_le (x : (Tally × Tally) × Bool) : (keyInc x).length ≤ 1 := by
  dsimp only [keyInc]
  refine le_trans (List.length_take_le _ _) ?_
  simp only [zeroDigit, tally_length]
  split <;> simp

/-- One step increases the state size by at most a constant. -/
theorem keyStep_size (s : KeyState) (u : Unit) : size (keyStep (s, u)) ≤ size s + 4 := by
  obtain ⟨⟨v, k⟩, d⟩ := s
  have hv := size_half_le v
  have hi := keyInc_length_le ((v, k), d)
  have hinc : size (keyInc ((v, k), d)) ≤ 3 := by
    rw [size_tally]; omega
  have hk : size (k ++ keyInc ((v, k), d)) ≤ size k + 3 := by
    have := size_append_right k (keyInc ((v, k), d))
    omega
  have hd : size d = 1 := rfl
  have hkd : size (keyDone ((v, k), d)) = 1 := rfl
  have hstate : size ((v, k), d) = size v + size k + 3 := by
    simp only [size_prod, hd]
  have hout : size (keyStep (((v, k), d), u)) =
      size (half v) + size (k ++ keyInc ((v, k), d)) + 3 := by
    simp only [keyStep, size_prod, hkd]
  rw [hout, hstate]
  omega

/-- The state stays small: folding `l` steps increases the size by `4 * l.length`. -/
theorem fold_size_le (l : Tally) (s : KeyState) :
    size (l.foldl (fun s u => keyStep (s, u)) s) ≤ size s + 4 * l.length := by
  induction l generalizing s with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (keyStep (s, u))
    have h2 := keyStep_size s u
    omega

/-- A prefix of the unary word has length at most the input size. -/
theorem prefix_length_le {l s : Tally} (h : l <+: s) : l.length ≤ size s := by
  obtain ⟨r, rfl⟩ := h
  have h1 : size (l ++ r) + 1 = size l + size r := size_append_right l r
  have h2 : 1 ≤ size r := size_pos r
  have h3 : size l + 1 ≤ size (l ++ r) + 1 := by omega
  have hl : l.length ≤ size l := by
    have := costSum_le_length_size l
    have : 0 ≤ costSum size l := Nat.zero_le _
    omega
  omega

/-- **The key scan is polynomial on the tape**: the left fold defining `keyTally` is a
`Poly` function of the unary input. -/
theorem keyFold_poly :
    Poly (fun i : List Unit × KeyState => i.1.foldl (fun s u => keyStep (s, u)) i.2) := by
  refine Poly.fold_left keyStep_easy.poly 8 1 ?_
  intro s l hpre
  have h1 := fold_size_le l s.2
  have hsp : size s = size s.1 + size s.2 + 1 := size_prod s
  have hsl : size s.1 ≤ size s := by omega
  have hs2 : size s.2 ≤ size s := by omega
  have h2 : l.length ≤ size s := le_trans (prefix_length_le hpre) hsl
  simp only [pow_one]
  omega

theorem keyInit_easy : Easy (fun v : Tally => (v, ((v, ([] : Tally)), false))) := by
  fun_prop

/-- **The key is `Poly`**: a polynomial-time tape computation on the unary input. -/
@[fun_prop]
theorem keyTally_poly : Poly keyTally := by
  have hi : Poly (fun v : Tally => (v, ((v, ([] : Tally)), false))) := keyInit_easy.poly
  have h1 : Poly (fun v : Tally =>
      (v, ((v, ([] : Tally)), false)).1.foldl (fun s u => keyStep (s, u))
        ((v, ((v, ([] : Tally)), false)).2)) := hi.compose keyFold_poly
  have hproj : Poly (fun s : KeyState => s.1.2) := by fun_prop
  have heq : keyTally = (fun v : Tally =>
      ((v, ((v, ([] : Tally)), false)).1.foldl (fun s u => keyStep (s, u))
        ((v, ((v, ([] : Tally)), false)).2)).1.2) := rfl
  rw [heq]
  exact h1.compose hproj

/-- **A genuine bounded tape task for the two-adic key**, with explicit time
`C * (size v + 1) ^ e` and space `size v + time v`: the whole unary input is charged to
space, nothing is charged twice. -/
theorem keyTally_bounded :
    ∃ C e : ℕ,
      let budget (v : Tally) := C * (size v + 1) ^ e
      BoundedTask budget (fun v => size v + budget v) send (fun v => send (keyTally v)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := keyTally_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 5. The executable comparison -/

/-- The key comparison, computed from the two unary keys by length. -/
def keyLt (p : Tally × Tally) : Bool := decide ((keyTally p.1).length < (keyTally p.2).length)

/-- The comparison is `Poly` on the pair of unary keys. -/
@[fun_prop]
theorem keyLt_poly : Poly keyLt := by
  have h1 : Poly (fun p : Tally × Tally => keyTally p.1) := by fun_prop
  have h2 : Poly (fun p : Tally × Tally => keyTally p.2) := by fun_prop
  have hp : Poly (fun p : Tally × Tally => (keyTally p.1, keyTally p.2)) := h1.pair h2
  have hsmall : Poly (fun p : Tally × Tally =>
      decide ((p.1.length) < (p.2.length))) := Iter.small_easy.poly
  have := hp.compose hsmall
  unfold keyLt
  exact this

/-- **Exactness of the comparison**: on the live unary counts, `keyLt` is exactly the
`entryKey` order that the selector uses — with no oracle and no `padicValNat` call. -/
theorem keyLt_iff (a b : ℕ) :
    keyLt (tally a, tally b) = true ↔ padicValNat 2 a < padicValNat 2 b := by
  unfold keyLt
  rw [decide_eq_true_iff, keyTally_tally, keyTally_tally]

end InterchangeNativeMaskLiveKey
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveKey.keyTally_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveKey.keyTally_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveKey.keyLt_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveKey.keyLt_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveKey.keyFold_poly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokeLabelPack
import AdaptiveNativePolyRange

/-! # Poly enumeration of all encoded letter-rectangle keys

Chapters 03 (§3–§5: deterministic generation from tally data, §1 finite-loop
traces) and 04 (§1: trace-by-construction lists, §2 charge by construction)
of `intmult-handoff/completion-proof`.

For every `k` (no parameter specialised), this file builds a `Poly`
generator

`keysGen (tally k, tally (2^k)) : List (Tally × List Bool × Bool)`

enumerating the encodings `Incidence.bits r` of **all**
`LetterRectangles.Key k` exactly once.  Construction, from the tally pair
`(tally k, tally (2^k))` alone:

* `wordsT (tally 2, tally k, tally (2^k))` enumerates all `k`-bit tally
  words; each tally digit `tally d.val` (`d : Fin 2`) is read as the Bool
  `decide (0 < d.val)` (`boolWord`, `Poly` via `Iter.small`), giving every
  letter `encLetter k s = List.ofFn`-wise.
* `rangeT (tally k)` enumerates the index tallies `tally i.val`, `i < k`.
* For each index `i` and each letter word `w`, `emit` keeps `w` iff its
  suffix from position `i` is all `false` (the canonical representative:
  the prefix of length `i` determines the whole letter), and then emits
  both orientations of the key `(tally i.val, w.take i, b)`, `b ∈ {false,
  true}`.  Suffix test and prefix are `cutLists` (`easy_cut`); the
  two-orientation emit is `Poly.choose`; the per-word and per-index maps
  are `Code.polyPush` (`Poly.push`) followed by flattening.

Main theorems (all `k` vary):

* `keysGen_poly : Poly keysGen`;
* `exists_keyList_perm_and_eq`: there is a list `l` of keys with
  `l.Perm Finset.univ.toList` and
  `keysGen (tally k, tally (2^k)) = l.map Incidence.bits`.

The witness `l = keyList k` mirrors the generator order (index blocks,
then letters in `wordsT` order, both orientations adjacent), so the
equality is exact, not merely up to permutation; its permutation
property is `Nodup` (blocks disjoint by index, canonical letters
determined by their prefix) plus surjectivity (every key
`⟨i, pre, b⟩` is hit by the letter extending `pre` with zero suffix).

Namespace `AdaptiveTape.StrokeMinor.StrokeLetterKeys`.  No downstream
imports, no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.StrokeLetterKeys

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open AdaptiveTape.AstraPivot AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.LabelPack30

noncomputable section
set_option maxHeartbeats 600000

variable {k : ℕ}

/-! ## Bool reading of tally digits and list emptiness -/

/-- A tally digit is the Bool "nonempty", i.e. `decide (0 < t.length)`.
Via `Iter.small` against the empty list (`Easy`, hence `Poly`). -/
def boolOf (t : Tally) : Bool := decide (0 < t.length)

theorem boolOf_poly : Poly boolOf := by
  have hp : Easy (fun t : Tally => (([] : List Unit), t)) :=
    (Easy.const []).pair Easy.identity
  have h := hp.compose Iter.small_easy
  exact h.poly

/-- `nonemptyB`: decide a Bool list is nonempty, via `Iter.small`. -/
def nonemptyB (l : List Bool) : Bool := decide (0 < l.length)

theorem nonemptyB_poly : Poly nonemptyB := by
  have hp : Easy (fun l : List Bool => (([] : List Unit), l)) :=
    (Easy.const []).pair Easy.identity
  exact (hp.compose Iter.small_easy).poly

/-- A tally word read as Bools digitwise. -/
def boolWord (w : List Tally) : List Bool := w.map boolOf

@[fun_prop]
theorem boolWord_poly : Poly boolWord :=
  Poly.maps boolOf boolOf_poly

/-- `Fin 2` digit reading: `decide (0 < d.val) = finTwoEquiv d`. -/
theorem decide_pos_finTwo (d : Fin 2) :
    decide (0 < d.val) = finTwoEquiv d := by
  have hd : d.val = 0 ∨ d.val = 1 := by have := d.isLt; omega
  rcases hd with h | h
  · have hd0 : d = 0 := Fin.ext h
    rw [hd0]
    rfl
  · have hd1 : d = 1 := Fin.ext h
    rw [hd1]
    rfl

/-! ## Suffix test and emit step -/

/-- The suffix of a Bool word after the first `length idx` entries. -/
def suffixBits (q : Tally × List Bool) : List Bool := (cutLists q).2

theorem suffixBits_poly : Poly suffixBits :=
  (easy_cut Easy.identity).poly.sndCompose

/-- All-`false` suffix test: no `true` survives filtering the suffix. -/
def suffixZero (q : Tally × List Bool) : Bool :=
  !nonemptyB ((suffixBits q).filter fun b => b)

theorem suffixZero_poly : Poly suffixZero := by
  have hfilt : Poly (fun q : Tally × List Bool =>
      (suffixBits q).filter fun b => b) :=
    suffixBits_poly.compose (Poly.filter _ Easy.identity.poly)
  have hnot : Poly (fun b : Bool => !b) := by fun_prop
  exact (hfilt.compose nonemptyB_poly).compose hnot

theorem filter_id_eq_nil_iff {l : List Bool} :
    l.filter (fun b => b) = [] ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [ih]

theorem suffixZero_iff {idx : Tally} {w : List Bool} :
    suffixZero (idx, w) = true ↔ ∀ b ∈ (cutLists (idx, w)).2, b = false := by
  have hlen : ∀ l : List Bool,
      (!decide (0 < l.length)) = true ↔ l = [] := by
    intro l
    cases hl : l with
    | nil => simp
    | cons a t => simp
  have hsuf : suffixBits (idx, w) = (cutLists (idx, w)).2 := rfl
  unfold suffixZero nonemptyB
  rw [hlen, hsuf, filter_id_eq_nil_iff]

/-- Prefix of a word cut by an index tally (`cutLists` first component). -/
def prefixBits (q : Tally × List Bool) : List Bool := (cutLists q).1

theorem prefixBits_poly : Poly prefixBits :=
  (easy_cut Easy.identity).poly.fstCompose

/-- Emit both orientations of the key at `q.1` for a canonical word
`q.2` (zero suffix from position `q.1.length`), else nothing. -/
def emit (q : Tally × List Bool) : List Incidence.BitKey :=
  bif suffixZero q then
    [(q.1, prefixBits q, false), (q.1, prefixBits q, true)]
  else []

theorem emit_poly : Poly emit := by
  have hfst : Poly (fun q : Tally × List Bool => q.1) := by fun_prop
  have heF : Poly (fun q : Tally × List Bool =>
      ((q.1, prefixBits q, false) : Incidence.BitKey)) :=
    hfst.pair (prefixBits_poly.pair (Easy.const (false : Bool)).poly)
  have heT : Poly (fun q : Tally × List Bool =>
      ((q.1, prefixBits q, true) : Incidence.BitKey)) :=
    hfst.pair (prefixBits_poly.pair (Easy.const (true : Bool)).poly)
  have hsingF : Poly (fun q : Tally × List Bool =>
      ([(q.1, prefixBits q, false)] : List Incidence.BitKey)) :=
    (heF.pair (Easy.const [] : Easy (fun _ : Tally × List Bool =>
      ([] : List Incidence.BitKey))).poly).compose Poly.cons
  have hsingT : Poly (fun q : Tally × List Bool =>
      ([(q.1, prefixBits q, true)] : List Incidence.BitKey)) :=
    (heT.pair (Easy.const [] : Easy (fun _ : Tally × List Bool =>
      ([] : List Incidence.BitKey))).poly).compose Poly.cons
  unfold emit
  exact suffixZero_poly.choose (hsingF.app hsingT)
    (Easy.const [] : Easy (fun _ : Tally × List Bool =>
      ([] : List Incidence.BitKey))).poly

/-- One index block: emit over all letter words with common index tally. -/
def body (q : List (List Bool) × Tally) : List Incidence.BitKey :=
  (polyPush emit (q.2, q.1)).flatten

theorem body_poly : Poly body := by
  have hprep : Poly (fun q : List (List Bool) × Tally => (q.2, q.1)) := by
    fun_prop
  have hpush : Poly (polyPush emit) :=
    Poly.push ([] : Tally) ([] : List Bool) emit_poly
  unfold body
  exact (hprep.compose hpush).compose Easy.flatten.poly

/-! ## The generator -/

/-- All `k`-bit Bool words from tally data `(tally k, tally (2^k))`,
via `wordsT (tally 2, ·, ·)`. -/
def boolWords (q : Tally × Tally) : List (List Bool) :=
  (wordsT (tally 2, q.1, q.2)).map boolWord

theorem boolWords_poly : Poly boolWords := by
  have hprep : Poly (fun q : Tally × Tally => ((tally 2, q.1, q.2) :
      Tally × Tally × Tally)) := by fun_prop
  unfold boolWords
  exact (hprep.compose wordsT_poly).compose (Poly.maps boolWord boolWord_poly)

/-- The key enumeration generator on tally input `(tally k, tally (2^k))`:
index blocks from `rangeT`, letters from `boolWords`, both orientations
per canonical letter. -/
def keysGen (q : Tally × Tally) : List Incidence.BitKey :=
  (polyPush body (boolWords q, rangeT q.1)).flatten

theorem keysGen_poly : Poly keysGen := by
  have hrange : Poly (fun q : Tally × Tally => rangeT q.1) :=
    (by fun_prop : Poly (fun q : Tally × Tally => q.1)).compose rangeT_poly
  have hprep : Poly (fun q : Tally × Tally => (boolWords q, rangeT q.1)) :=
    boolWords_poly.pair hrange
  have hpush : Poly (polyPush body) :=
    Poly.push ([] : List (List Bool)) ([] : Tally) body_poly
  unfold keysGen
  exact (hprep.compose hpush).compose Easy.flatten.poly

/-! ## Letters, prefixes, canonical representatives -/

/-- The letter equivalence `Fin (2^k) ≃ (Fin k → Bool)` (packed digits,
then `finTwoEquiv`), matching `wordsT` order. -/
def encEquiv (k : ℕ) : Fin (2 ^ k) ≃ LetterRectangles.Letter k :=
  (Digits.packEquiv 2 k).symm.trans
    (Equiv.piCongrRight fun _ => finTwoEquiv)

/-- The `s`-th letter. -/
def encLetter (k : ℕ) (s : Fin (2 ^ k)) : LetterRectangles.Letter k :=
  encEquiv k s

theorem encLetter_apply (s : Fin (2 ^ k)) (j : Fin k) :
    encLetter k s j = finTwoEquiv ((Digits.packEquiv 2 k).symm s j) := rfl

/-- The length-`i` prefix of a letter. -/
def prefixOf (i : Fin k) (f : LetterRectangles.Letter k) : Fin i.val → Bool :=
  fun j => f ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- `boolWords` on tally input is exactly the letters as Bool words. -/
theorem boolWords_tally (k : ℕ) :
    boolWords (tally k, tally (2 ^ k)) =
      List.ofFn (fun s : Fin (2 ^ k) => List.ofFn (encLetter k s)) := by
  unfold boolWords
  rw [wordsT_tally, List.map_ofFn]
  congr 1
  funext s
  simp only [Function.comp_apply, boolWord, List.map_ofFn, Function.comp_apply]
  congr 1
  funext j
  rw [encLetter_apply]
  show decide (0 < (tally _).length) = _
  rw [tally_length, decide_pos_finTwo]

theorem take_ofFn_prefix (i : Fin k) (f : Fin k → Bool) :
    (List.ofFn f).take i.val =
      List.ofFn (fun j : Fin i.val => f ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]

theorem drop_ofFn_suffix (i : Fin k) (f : Fin k → Bool) :
    (List.ofFn f).drop i.val =
      List.ofFn (fun t : Fin (k - i.val) =>
        f ⟨i.val + t.val, by have := t.isLt; omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]

theorem suffixZero_ofFn_iff (i : Fin k) (f : Fin k → Bool) :
    suffixZero (tally i.val, List.ofFn f) = true ↔
      ∀ j : Fin k, i.val ≤ j.val → f j = false := by
  rw [suffixZero_iff]
  have hcut : (cutLists (tally i.val, List.ofFn f)).2 =
      (List.ofFn f).drop i.val := by simp [cutLists]
  rw [hcut, drop_ofFn_suffix]
  constructor
  · intro h j hj
    have ht : f ⟨i.val + (j.val - i.val), by have := j.isLt; have := i.isLt; omega⟩ =
        false := by
      apply h
      refine List.mem_ofFn.mpr ⟨⟨j.val - i.val, by have := j.isLt; omega⟩, ?_⟩
      rfl
    have he : (⟨i.val + (j.val - i.val), by have := j.isLt; have := i.isLt; omega⟩ :
        Fin k) = j := by
      apply Fin.ext
      simp only
      omega
    rwa [he] at ht
  · intro h b hb
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    exact h ⟨i.val + t.val, by have := t.isLt; omega⟩ (by simp)

theorem prefixBits_ofFn (i : Fin k) (f : Fin k → Bool) :
    prefixBits (tally i.val, List.ofFn f) =
      List.ofFn (prefixOf i f) := by
  unfold prefixBits prefixOf
  have hcut : (cutLists (tally i.val, List.ofFn f)).1 =
      (List.ofFn f).take i.val := by simp [cutLists]
  rw [hcut, take_ofFn_prefix]

/-! ## The proof-side key list mirroring the generator -/

/-- One index block at the key level: canonical letters (zero suffix)
with both orientations. -/
def keyBlock (i : Fin k) : List (LetterRectangles.Key k) :=
  (List.finRange (2 ^ k)).flatMap fun s =>
    bif suffixZero (tally i.val, List.ofFn (encLetter k s)) then
      [⟨i, prefixOf i (encLetter k s), false⟩,
       ⟨i, prefixOf i (encLetter k s), true⟩]
    else []

/-- All keys, in generator order. -/
def keyList (k : ℕ) : List (LetterRectangles.Key k) :=
  (List.finRange k).flatMap (keyBlock (k := k))

theorem mem_keyBlock_iff {i : Fin k} {r : LetterRectangles.Key k} :
    r ∈ keyBlock i ↔ ∃ s : Fin (2 ^ k),
      suffixZero (tally i.val, List.ofFn (encLetter k s)) = true ∧
      (r = ⟨i, prefixOf i (encLetter k s), false⟩ ∨
       r = ⟨i, prefixOf i (encLetter k s), true⟩) := by
  constructor
  · intro hr
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hr
    refine ⟨s, ?_, ?_⟩
    · cases h : suffixZero (tally i.val, List.ofFn (encLetter k s)) with
      | false => simp [h] at hs
      | true => rfl
    · cases h : suffixZero (tally i.val, List.ofFn (encLetter k s)) with
      | false => simp [h] at hs
      | true =>
        simp only [h, cond_true, List.mem_cons, List.not_mem_nil, or_false] at hs
        exact hs
  · rintro ⟨s, hsuf, rfl | rfl⟩
    · exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp [keyBlock, hsuf]⟩
    · exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp [keyBlock, hsuf]⟩

/-- Every key occurs in `keyList`: extend `pre` by a zero suffix. -/
theorem mem_keyList (r : LetterRectangles.Key k) : r ∈ keyList k := by
  obtain ⟨i, pre, b⟩ := r
  classical
  let extLetter : LetterRectangles.Letter k :=
    fun j => if h : j.val < i.val then pre ⟨j.val, h⟩ else false
  let s : Fin (2 ^ k) := (encEquiv k).symm extLetter
  have henc : encLetter k s = extLetter := by
    simp [encLetter, s]
  have hsuf : suffixZero (tally i.val, List.ofFn (encLetter k s)) = true := by
    rw [henc, suffixZero_ofFn_iff]
    intro j hj
    simp only [extLetter]
    rw [dif_neg (by omega : ¬ j.val < i.val)]
  have hpre : prefixOf i (encLetter k s) = pre := by
    rw [henc]
    funext j
    simp only [prefixOf, extLetter]
    rw [dif_pos j.isLt]
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine mem_keyBlock_iff.mpr ⟨s, hsuf, ?_⟩
  cases b <;> simp [hpre]

/-- Canonical letters are determined by (index, prefix): two canonical
letters at `i` with equal prefixes are equal. -/
theorem encLetter_eq_of_prefix_eq_suffixZero {i : Fin k}
    {s t : Fin (2 ^ k)}
    (hs : suffixZero (tally i.val, List.ofFn (encLetter k s)) = true)
    (ht : suffixZero (tally i.val, List.ofFn (encLetter k t)) = true)
    (hp : prefixOf i (encLetter k s) = prefixOf i (encLetter k t)) :
    encLetter k s = encLetter k t := by
  rw [suffixZero_ofFn_iff] at hs ht
  funext j
  by_cases hj : j.val < i.val
  · have h2 := congrFun hp ⟨j.val, hj⟩
    simp only [prefixOf] at h2
    have e1 : ((⟨j.val, lt_trans (⟨j.val, hj⟩ : Fin i.val).isLt i.isLt⟩ : Fin k)) = j :=
      Fin.ext rfl
    rw [e1] at h2
    exact h2
  · rw [hs j (by omega), ht j (by omega)]

theorem keyBlock_nodup (i : Fin k) : (keyBlock i).Nodup := by
  rw [keyBlock, List.nodup_flatMap]
  constructor
  · intro s _
    cases h : suffixZero (tally i.val, List.ofFn (encLetter k s)) with
    | false => simp [h]
    | true =>
      have hne : (⟨i, prefixOf i (encLetter k s), false⟩ :
          LetterRectangles.Key k) ≠
          ⟨i, prefixOf i (encLetter k s), true⟩ := by
        intro heq
        have h2 := congrArg (fun r : LetterRectangles.Key k => r.2.2) heq
        simp at h2
      simp only [h, cond_true, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨hne, ?_⟩
      simp
  · apply List.Pairwise.imp _ (List.nodup_finRange (2 ^ k))
    intro s t hne
    rw [Function.onFun, List.disjoint_iff_ne]
    intro a ha b hb hab
    have hs : suffixZero (tally i.val, List.ofFn (encLetter k s)) = true := by
      cases h : suffixZero (tally i.val, List.ofFn (encLetter k s)) with
      | false => simp [h] at ha
      | true => rfl
    have ht : suffixZero (tally i.val, List.ofFn (encLetter k t)) = true := by
      cases h : suffixZero (tally i.val, List.ofFn (encLetter k t)) with
      | false => simp [h] at hb
      | true => rfl
    simp only [hs, ht, cond_true, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hpre :
        prefixOf i (encLetter k s) = prefixOf i (encLetter k t) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        · obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp hab
          cases h1
          exact congrArg Prod.fst (eq_of_heq h2)
    have hlet : encLetter k s = encLetter k t :=
      encLetter_eq_of_prefix_eq_suffixZero hs ht hpre
    exact hne ((encEquiv k).injective hlet)

theorem fst_eq_of_mem_keyBlock {i : Fin k} {r : LetterRectangles.Key k}
    (hr : r ∈ keyBlock i) : r.1 = i := by
  obtain ⟨s, _, rfl | rfl⟩ := mem_keyBlock_iff.mp hr <;> rfl

theorem keyList_nodup : (keyList k).Nodup := by
  rw [keyList, List.nodup_flatMap]
  constructor
  · intro i _
    exact keyBlock_nodup i
  · apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro i j hij
    rw [Function.onFun, List.disjoint_iff_ne]
    intro a ha b hb hab
    have h1 : a.1 = i := fst_eq_of_mem_keyBlock ha
    have h2 : b.1 = j := fst_eq_of_mem_keyBlock hb
    apply hij
    rw [← h1, ← h2, hab]

/-- `keyList k` is a permutation of all keys. -/
theorem keyList_perm_univ :
    (keyList k).Perm (@Finset.univ (LetterRectangles.Key k) _).toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq keyList_nodup
    (Finset.nodup_toList _)
  ext x
  simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_univ, iff_true]
  exact mem_keyList x

/-! ## Exact equality with the encoded generator output -/

theorem emit_eq_bits (i : Fin k) (s : Fin (2 ^ k)) :
    emit (tally i.val, List.ofFn (encLetter k s)) =
      (bif suffixZero (tally i.val, List.ofFn (encLetter k s)) then
        [(⟨i, prefixOf i (encLetter k s), false⟩ : LetterRectangles.Key k),
         (⟨i, prefixOf i (encLetter k s), true⟩ : LetterRectangles.Key k)]
       else []).map Incidence.bits := by
  cases h : suffixZero (tally i.val, List.ofFn (encLetter k s)) with
  | false => simp [emit, h]
  | true =>
    simp only [emit, h, cond_true, prefixBits_ofFn]
    rfl

theorem body_eq_keyBlock_map (i : Fin k) :
    body (boolWords (tally k, tally (2 ^ k)), tally i.val) =
      (keyBlock i).map Incidence.bits := by
  rw [boolWords_tally]
  unfold body polyPush keyBlock
  rw [List.flatMap_def, List.map_flatten]
  simp only [List.ofFn_eq_map, List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, ← List.ofFn_eq_map]
  exact emit_eq_bits i s

/-- The generator output is exactly `keyList` mapped by `bits`. -/
theorem keysGen_eq_map_bits :
    keysGen (tally k, tally (2 ^ k)) = (keyList k).map Incidence.bits := by
  unfold keysGen keyList
  rw [rangeT_tally, List.ofFn_eq_map, List.flatMap_def, List.map_flatten]
  simp only [polyPush, List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  exact body_eq_keyBlock_map i

/-- **Main theorem**: for every `k`, the `Poly` generator `keysGen`
enumerates all encoded letter-rectangle keys: there is a permutation
`l` of `Finset.univ.toList` with `keysGen (tally k, tally (2^k)) =
l.map Incidence.bits`, and `keysGen` is `Poly`. -/
theorem exists_keyList_perm_and_eq (k : ℕ) :
    Poly keysGen ∧ ∃ l : List (LetterRectangles.Key k),
      l.Perm (@Finset.univ (LetterRectangles.Key k) _).toList ∧
      keysGen (tally k, tally (2 ^ k)) = l.map Incidence.bits :=
  ⟨keysGen_poly, keyList k, keyList_perm_univ, keysGen_eq_map_bits⟩

#print axioms boolOf_poly
#print axioms suffixZero_poly
#print axioms emit_poly
#print axioms body_poly
#print axioms keysGen_poly
#print axioms boolWords_tally
#print axioms mem_keyList
#print axioms keyList_perm_univ
#print axioms keysGen_eq_map_bits
#print axioms exists_keyList_perm_and_eq

end

end AdaptiveTape.StrokeMinor.StrokeLetterKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-! # Thin packing of an `AstraSolve.Checks` pair into a pair list

`AstraSolve.Checks = List E × List E` with `E = List Word`.  For sending the
two check banks through a chart as one `List (E × E)` we use the padded zip
`Code.zipSafe` (already `Easy`), which agrees with `List.zip` when the two
banks have equal length, and unzipping by mapping `Prod.fst`/`Prod.snd`
(also `Easy` via `Easy.mapping`).  This file proves the equal-length
roundtrips, exact element access, and linear size bounds.  Per chapters 03
(checks are produced at a common thin width) and 04 (actual emitted lists
must be charged linearly), the size bounds are the price of one such pack.
-/

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- Pack the two thin check banks into one list of pairs, using the
fair (padded, clipped to the first bank) zip with the empty row as
padding.  This is the existing `easy_zip` map. -/
def thinPack (q : Checks) : List (E × E) :=
  zipFair ([] : E) ([] : E) q

/-- Unzip a list of pairs back into the two check banks. -/
def thinUnpack (l : List (E × E)) : Checks :=
  (l.map Prod.fst, l.map Prod.snd)

/-- The padded zip is `Easy` (existing `easy_zip`). -/
theorem thinPack_easy : Easy thinPack :=
  easy_zip ([] : E) ([] : E)

/-- The unzipping is `Easy` (existing `Easy.mapping` of `Easy.fst`/`Easy.snd`). -/
theorem thinUnpack_easy : Easy thinUnpack := by
  unfold thinUnpack
  exact (Easy.mapping Easy.fst).pair (Easy.mapping Easy.snd)

/-- Polynomial (hence tape-realizable) forms of the two maps. -/
theorem thinPack_poly : Poly thinPack := thinPack_easy.poly

theorem thinUnpack_poly : Poly thinUnpack := thinUnpack_easy.poly

/-- On equal-length banks the fair zip is the ordinary zip: the padding
replicates are clipped away before they are reached. -/
theorem thinPack_eq_zip {a b : List E} (h : a.length = b.length) :
    thinPack (a, b) = a.zip b := by
  simp only [thinPack, zipFair, cutLists, ruler_length, zipSafe]
  rw [List.zip_append h, ← show (a.zip b).length = a.length by simp [h]]
  simp

theorem thinPack_eq_zip' {q : Checks} (h : q.1.length = q.2.length) :
    thinPack q = q.1.zip q.2 := thinPack_eq_zip h

theorem thinPack_length {q : Checks} (h : q.1.length = q.2.length) :
    (thinPack q).length = q.1.length := by
  rw [thinPack_eq_zip' h, List.length_zip, h, Nat.min_self]

theorem thinUnpack_length_fst (l : List (E × E)) :
    (thinUnpack l).1.length = l.length := by
  simp [thinUnpack]

theorem thinUnpack_length_snd (l : List (E × E)) :
    (thinUnpack l).2.length = l.length := by
  simp [thinUnpack]

/-- Unzipping a packed pair of equal-length banks returns the banks. -/
theorem thinUnpack_thinPack {q : Checks} (h : q.1.length = q.2.length) :
    thinUnpack (thinPack q) = q := by
  unfold thinUnpack
  rw [thinPack_eq_zip' h]
  simp [List.map_fst_zip, List.map_snd_zip, h]

private theorem zip_map_fst_snd (l : List (E × E)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- Packing an unzipped pair list returns the pair list. -/
theorem thinPack_thinUnpack (l : List (E × E)) :
    thinPack (thinUnpack l) = l := by
  have h : (thinUnpack l).1.length = (thinUnpack l).2.length := by
    simp [thinUnpack]
  rw [thinPack_eq_zip' h]
  unfold thinUnpack
  exact zip_map_fst_snd l

/-- Exact element access for a packed pair of equal-length banks
(`getElem?` form, avoiding dependent-rewrite issues). -/
theorem thinPack_getElem? {q : Checks} (h : q.1.length = q.2.length)
    {i : ℕ} (hi : i < q.1.length) :
    (thinPack q)[i]? = some (q.1[i]'hi, q.2[i]'(h ▸ hi)) := by
  have key := congrArg (fun l : List (E × E) => l[i]?) (thinPack_eq_zip' h)
  have hi2 : i < q.2.length := h ▸ hi
  rw [key, List.getElem?_eq_getElem (by simp [List.length_zip]; omega), List.getElem_zip]

/-- Exact element access for a packed pair of equal-length banks. -/
theorem thinPack_getElem {q : Checks} (h : q.1.length = q.2.length)
    {i : ℕ} (hi : i < q.1.length) :
    (thinPack q)[i]'(by rw [thinPack_length h]; exact hi) =
      (q.1[i]'hi, q.2[i]'(h ▸ hi)) := by
  have h2 : i < (thinPack q).length := by rw [thinPack_length h]; exact hi
  have hg := thinPack_getElem? h hi
  rw [List.getElem?_eq_getElem h2] at hg
  exact Option.some.inj hg

/-- Exact first-component access after unzipping. -/
theorem thinUnpack_fst_getElem (l : List (E × E)) {i : ℕ} (hi : i < l.length) :
    (thinUnpack l).1[i]'(by rw [thinUnpack_length_fst]; exact hi) = (l[i]'hi).1 := by
  simp [thinUnpack, List.getElem_map]

/-- Exact second-component access after unzipping. -/
theorem thinUnpack_snd_getElem (l : List (E × E)) {i : ℕ} (hi : i < l.length) :
    (thinUnpack l).2[i]'(by rw [thinUnpack_length_snd]; exact hi) = (l[i]'hi).2 := by
  simp [thinUnpack, List.getElem_map]

private theorem size_zip_le {a b : List E} (h : a.length = b.length) :
    size (a.zip b) ≤ size a + size b + 1 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have h' : a.length = b.length := by simpa using h
      have ih' := ih h'
      simp only [List.zip_cons_cons, size_cons, size_prod]
      omega

/-- Linear (in fact subadditive) size bound for packing equal-length banks:
the packed list is no larger than the pair of banks itself. -/
theorem thinPack_size_le {q : Checks} (h : q.1.length = q.2.length) :
    size (thinPack q) ≤ size q := by
  rw [thinPack_eq_zip' h]
  have := size_zip_le h
  simp only [size_prod] at this ⊢
  omega

/-- Linear size bound for packing arbitrary banks, from `Easy.length`:
`size (thinPack q) ≤ C * size q` for some absolute `C`. -/
theorem thinPack_size_linear :
    ∃ C : ℕ, ∀ q : Checks, size (thinPack q) ≤ C * size q :=
  thinPack_easy.length

private theorem size_map_fst_le (l : List (E × E)) :
    size (l.map Prod.fst) ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : size x.1 ≤ size x := by simp only [size_prod]; omega
    simp only [List.map_cons, size_cons]
    omega

private theorem size_map_snd_le (l : List (E × E)) :
    size (l.map Prod.snd) ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : size x.2 ≤ size x := by simp only [size_prod]; omega
    simp only [List.map_cons, size_cons]
    omega

/-- Linear size bound for unzipping: each bank is no larger than the pair
list, so the pair of banks has size at most `2 * size l + 1`. -/
theorem thinUnpack_size_le (l : List (E × E)) :
    size (thinUnpack l) ≤ 2 * size l + 1 := by
  have hf := size_map_fst_le l
  have hs := size_map_snd_le l
  simp only [thinUnpack, size_prod]
  omega

/-- Linear size bound for unzipping, from `Easy.length`. -/
theorem thinUnpack_size_linear :
    ∃ C : ℕ, ∀ l : List (E × E), size (thinUnpack l) ≤ C * size l :=
  thinUnpack_easy.length

#print axioms thinPack_easy
#print axioms thinUnpack_easy
#print axioms thinUnpack_thinPack
#print axioms thinPack_thinUnpack
#print axioms thinPack_getElem
#print axioms thinPack_size_le
#print axioms thinUnpack_size_le

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

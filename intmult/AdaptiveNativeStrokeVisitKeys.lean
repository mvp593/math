/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolySub
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.IntegerMultiplication.Code.Iter

/-!
# Poly flatMap over packed support codes, semantic visit keys, ordinal tagging

Chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates) order stage routes by nested rectangle keys: a shared datum
is pushed over a packed list of support codes, each support expands to
its visits, and the flattened visit stream is keyed by ordinal tags
produced by `Iter.lineup` zipped with the output.  This file is the
generic (all types / parameters varying, no fixed modulus, width or
count) toolkit for that pattern:

* `polyFlat f (c, xs) = xs.flatMap (fun x => f (c, x))` is `Poly` whenever
  `f : C × X → List Y` is `Poly`, realised as `polyPush f` (mapping the
  shared datum over the list) followed by `Easy.flatten`.
* Semantic form: for `s : List S`, `visits : S → List V`, a packing
  `pack : S → X`, an encoding `enc : V → Y` and a supplied correspondence
  `(visits t).map enc = f (c, pack t)` on `t ∈ s`, the encoded flattened
  visits equal the `Poly` flatMap of the packed supports:
  `((s.flatMap visits).map enc) = polyFlat f (c, s.map pack)`.
* Ordinal tagging: `tagged ys = (Iter.lineup (tally ys.length)).zip ys`
  is `Poly` (a clipped padded zip via `zipFair` over the `lineup`
  preparation), has the same length as `ys`, `map Prod.snd` recovers
  `ys`, and its entry at position `i` is exactly `(tally i, ys[i])`.

No downstream imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.VisitKeysSlim35

open OAI.Computability.IntegerMultiplication.Code

variable {C X Y S V : Type} [Codec C] [Codec X] [Codec Y] [Codec S] [Codec V]

/-! ## `Poly` flatMap with shared data, via `polyPush` -/

/-- FlatMap with shared datum `c`: every packed support code `x` in the
list is expanded by `f (c, x)`, and the blocks are concatenated. -/
def polyFlat (f : C × X → List Y) (q : C × List X) : List Y :=
  q.2.flatMap (fun x => f (q.1, x))

theorem flatMap_eq_flatten_map {α β : Type} (g : α → List β) (l : List α) :
    l.flatMap g = (l.map g).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem polyFlat_eq_flatten_polyPush (f : C × X → List Y) (q : C × List X) :
    polyFlat f q = (polyPush f q).flatten := by
  cases q with
  | mk c xs => exact flatMap_eq_flatten_map (fun x => f (c, x)) xs

/-- **`polyFlat` is `Poly`**: it is `Easy.flatten` after `polyPush f`,
and `Poly.push` pushes the shared datum `c` over the packed list.
Defaults `c₀ x₀` only supply the dummy elements `Poly.push` needs. -/
theorem polyFlat_poly (c₀ : C) (x₀ : X) {f : C × X → List Y} (hf : Poly f) :
    Poly (polyFlat f) := by
  have hpush : Poly (polyPush f) := Poly.push c₀ x₀ hf
  have hflat : Poly (fun q : C × List X => (polyPush f q).flatten) :=
    hpush.compose Easy.flatten.poly
  have heq : polyFlat f = fun q : C × List X => (polyPush f q).flatten :=
    funext (polyFlat_eq_flatten_polyPush f)
  rw [heq]
  exact hflat

/-- Length of the flattened output: sum of the block lengths. -/
theorem polyFlat_length (f : C × X → List Y) (c : C) (xs : List X) :
    (polyFlat f (c, xs)).length = (xs.map (fun x => (f (c, x)).length)).sum := by
  simp [polyFlat, List.length_flatMap]

/-! ## Semantic enumerations: encoded visits equal the `Poly` flatMap -/

/-- **Semantic visit-key equality**: if every visited support `t ∈ s`
corresponds under the supplied `f` and packing `pack` via the encoding
`enc`, i.e. `(visits t).map enc = f (c, pack t)`, then encoding the
flattened semantic visits gives exactly the packed `polyFlat` output. -/
theorem flatMap_map_enc_eq_polyFlat {f : C × X → List Y} {enc : V → Y}
    {pack : S → X} {c : C} {s : List S} {visits : S → List V}
    (hcorr : ∀ t ∈ s, (visits t).map enc = f (c, pack t)) :
    (s.flatMap visits).map enc = polyFlat f (c, s.map pack) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have ht : (visits t).map enc = f (c, pack t) :=
      hcorr t (List.mem_cons_self)
    have hs : ((s.flatMap visits).map enc) = polyFlat f (c, s.map pack) :=
      ih (fun u hu => hcorr u (List.mem_cons_of_mem t hu))
    simp [polyFlat, List.flatMap_cons, List.map_append, ht, hs]

/-- The same equality with the canonical codec encoding `Codec.send`
(to `Tree`). -/
theorem flatMap_map_send_eq_polyFlat {f : C × X → List Tree}
    {pack : S → X} {c : C} {s : List S} {visits : S → List V}
    (hcorr : ∀ t ∈ s, (visits t).map Codec.send = f (c, pack t)) :
    (s.flatMap visits).map Codec.send = polyFlat f (c, s.map pack) :=
  flatMap_map_enc_eq_polyFlat hcorr

/-! ## Ordinal tagging via `Iter.lineup` zipped with the output -/

/-- Ordinal-tagged output: pair each output entry with its unary ordinal
`tally i` from `Iter.lineup (tally ys.length)`. -/
def tagged (ys : List V) : List (Tally × V) :=
  (Iter.lineup (tally ys.length)).zip ys

theorem lineup_tally_length (ys : List V) :
    (Iter.lineup (tally ys.length)).length = ys.length := by
  simp [Iter.lineup]

theorem tagged_length (ys : List V) : (tagged ys).length = ys.length := by
  simp [tagged, List.length_zip, lineup_tally_length]

theorem lineup_getElem (n i : ℕ) (hi : i < n) :
    (Iter.lineup (tally n))[i]'(by simp [Iter.lineup]; exact hi) = tally i := by
  simp [Iter.lineup, List.getElem_ofFn]

/-- **Exact entry at a tag**: the `i`-th tagged entry is `(tally i, ys[i])`. -/
theorem tagged_getElem (ys : List V) (i : ℕ) (hi : i < (tagged ys).length) :
    (tagged ys)[i]'hi =
      (tally i, ys[i]'(by rwa [tagged_length] at hi)) := by
  have hi' : i < ys.length := by rwa [tagged_length] at hi
  have htag : (Iter.lineup (tally ys.length))[i]'(by
      rw [lineup_tally_length]; exact hi') = tally i :=
    lineup_getElem ys.length i hi'
  simp [tagged, List.getElem_zip, hi', htag]

theorem tagged_getElem_fst (ys : List V) (i : ℕ) (hi : i < (tagged ys).length) :
    ((tagged ys)[i]'hi).1 = tally i := by
  rw [tagged_getElem]

theorem tagged_getElem_snd (ys : List V) (i : ℕ) (hi : i < (tagged ys).length) :
    ((tagged ys)[i]'hi).2 = ys[i]'(by rwa [tagged_length] at hi) := by
  rw [tagged_getElem]

/-- Untagging recovers the output stream. -/
theorem tagged_map_snd (ys : List V) : (tagged ys).map Prod.snd = ys := by
  apply List.ext_getElem
  · simp [tagged_length]
  · intro i hi hi'
    have hit : i < (tagged ys).length := by
      rwa [List.length_map] at hi
    simp only [List.getElem_map]
    rw [tagged_getElem_snd ys i hit]

/-- Tagged encoded visits: at position `i` the tag is `tally i` and the
payload is the encoding of the `i`-th flattened semantic visit. -/
theorem tagged_flatMap_map_enc_getElem {enc : V → Y} {s : List S}
    {visits : S → List V} (i : ℕ)
    (hi : i < ((s.flatMap visits).map enc).length) :
    (tagged ((s.flatMap visits).map enc))[i]'(by rw [tagged_length]; exact hi) =
      (tally i, enc ((s.flatMap visits)[i]'(by
        rw [List.length_map] at hi; exact hi))) := by
  rw [tagged_getElem]
  congr 1
  simp [List.getElem_map]

/-! ### `tagged` is `Poly`: `zipFair` (clipped padded zip) over `lineup` -/

private theorem take_zip_append {α β : Type} :
    ∀ (A : List α) (B : List β) (C : List α) (D : List β),
      A.length = B.length → ((A ++ C).zip (B ++ D)).take A.length = A.zip B := by
  intro A
  induction A with
  | nil =>
    intro B C D _h
    cases B <;> simp
  | cons a A ih =>
    intro B C D h
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [List.zip_cons_cons, ih B C D h]

theorem zipFair_eq_zip_of_length_eq {α β : Type} [Codec α] [Codec β]
    (x : α) (y : β) (A : List α) (B : List β) (h : A.length = B.length) :
    zipFair x y (A, B) = A.zip B := by
  unfold zipFair zipSafe cutLists
  simp only [ruler_length]
  exact take_zip_append A B _ _ h

/-- `tally ys.length` is `ruler ys` (both are the unary length of `ys`). -/
theorem tally_length_eq_ruler (ys : List V) : tally ys.length = ruler ys := by
  induction ys with
  | nil => rfl
  | cons a ys ih => simp [tally_succ, ih, ruler]

/-- **`tagged` is `Poly`**: prepare `(Iter.lineup (ruler ys), ys)` (the
`lineup` is `Iter.poly_line` after the `Easy` ruler) and clip the padded
zip `zipFair (tally 0) v₀` to the tag count, which equals `ys.length`. -/
theorem tagged_poly (v₀ : V) : Poly (tagged (V := V)) := by
  have heq : tagged = fun ys : List V =>
      zipFair (tally 0) v₀ (Iter.lineup (tally ys.length), ys) := by
    funext ys
    rw [tagged, zipFair_eq_zip_of_length_eq _ _ _ _ (lineup_tally_length ys)]
  have hruler : Poly (fun ys : List V => ruler ys) :=
    (Easy.ruler Easy.identity).poly
  have hline : Poly (fun ys : List V => Iter.lineup (tally ys.length)) := by
    have h := hruler.compose Iter.poly_line
    have heq' : (fun ys : List V => Iter.lineup (ruler ys)) =
        (fun ys : List V => Iter.lineup (tally ys.length)) := by
      funext ys
      rw [tally_length_eq_ruler]
    rwa [heq'] at h
  have hprep : Poly (fun ys : List V => (Iter.lineup (tally ys.length), ys)) :=
    hline.pair Poly.identity
  have hzip : Poly (zipFair (tally 0) v₀) := (easy_zip (tally 0) v₀).poly
  rw [heq]
  exact hprep.compose hzip

/-- Tagging the semantic encoded visits equals tagging the packed
`polyFlat` output, entrywise at every tag. -/
theorem tagged_flatMap_map_enc_eq_tagged_polyFlat {f : C × X → List Tree}
    {pack : S → X} {c : C} {s : List S} {visits : S → List V}
    (hcorr : ∀ t ∈ s, (visits t).map Codec.send = f (c, pack t)) :
    tagged ((s.flatMap visits).map Codec.send) =
      tagged (polyFlat f (c, s.map pack)) := by
  rw [flatMap_map_send_eq_polyFlat hcorr]

theorem tagged_polyFlat_length (f : C × X → List Y) (c : C) (xs : List X) :
    (tagged (polyFlat f (c, xs))).length =
      (xs.map (fun x => (f (c, x)).length)).sum := by
  rw [tagged_length, polyFlat_length]

#print axioms polyFlat_poly
#print axioms flatMap_map_enc_eq_polyFlat
#print axioms flatMap_map_send_eq_polyFlat
#print axioms tagged_getElem
#print axioms tagged_map_snd
#print axioms tagged_poly
#print axioms tagged_flatMap_map_enc_eq_tagged_polyFlat

end AdaptiveTape.StrokeMinor.VisitKeysSlim35
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

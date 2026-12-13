/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotDigits
import OAI.Computability.NearSquareRoot.InterchangeFar

/-! # Deterministic covering list of `FarRectangles.Support (2*p-1) p`

Pure-math order only (no polynomial / tally layer yet), for all parameters
`h p` freely varying (specialised to `h = 2*p-1` in the headline theorems).

* `maskVec h n` is the `h`-bit mask read from `Digits.packEquiv 2 h`: the
  `n`-th mask in increasing packed order, `n : Fin (2^h)`.
* `allMasks h = List.ofFn (maskVec h)` enumerates all masks by `packEquiv 2 h`.
* `popcount b = b.countP id` is the population count.
* `maskedFinset h b` is the finset of positions where `b` is `true`; its
  cardinality is `popcount b` when `b.length = h`.
* `toSupport h p b` turns a mask into `some ⟨maskedFinset h b, _⟩` iff the
  mask has length `h` and population count `p`.
* `supportList h p = (allMasks h).filterMap (toSupport h p)` is a
  deterministic covering list of *all* `FarRectangles.Support h p`:
  no duplicates (`Nodup`) and a permutation of `Finset.univ.toList`.
* `encodingBool h p = (allMasks h).filter (fun b => popcount b = p)` is the
  literal `List (List Bool)` encoding, equal to
  `(supportList h p).map maskOfSupport`, ordered by `packEquiv 2 h`.
-/

namespace AdaptiveTape.StrokeMinor.SupportCover

open OAI.Computability.NearSquareRoot

noncomputable section

variable {h p : ℕ}

/-- Population count of a bit list. -/
def popcount (b : List Bool) : ℕ := b.countP (fun x => x)

/-- The `n`-th `h`-bit mask in `packEquiv 2 h` order. -/
def maskVec (h : ℕ) (n : Fin (2 ^ h)) : List Bool :=
  List.ofFn (fun i => decide ((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm n i = 1))

/-- All `h`-bit masks, enumerated by increasing `packEquiv 2 h` rank. -/
def allMasks (h : ℕ) : List (List Bool) := List.ofFn (maskVec h)

/-- The finset of positions `< h` where the bit list is `true`. -/
def maskedFinset (h : ℕ) (b : List Bool) : Finset (Fin h) :=
  Finset.univ.filter (fun i => b.getD i.val false = true)

/-- Convert a bit mask to a support finset, when its popcount is `p`. -/
def toSupport (h p : ℕ) (b : List Bool) : Option (FarRectangles.Support h p) :=
  if hlen : b.length = h then
    if hcard : (maskedFinset h b).card = p then some ⟨maskedFinset h b, hcard⟩ else none
  else none

/-- The deterministic covering list of all `FarRectangles.Support h p`. -/
def supportList (h p : ℕ) : List (FarRectangles.Support h p) :=
  (allMasks h).filterMap (toSupport h p)

/-- Indicator mask of a support finset. -/
def maskOfSupport {h p : ℕ} (s : FarRectangles.Support h p) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s.val))

/-- Literal bit-mask encoding: all masks of popcount `p`, in `packEquiv` order. -/
def encodingBool (h p : ℕ) : List (List Bool) :=
  (allMasks h).filter (fun b => decide (popcount b = p))

/-- Anchors of the covering list at `h = 2*p-1` (deterministic anchor generation). -/
def anchorList {p : ℕ} (hp : 0 < p) : List (Fin (2 * p - 1)) :=
  (supportList (2 * p - 1) p).map (fun s => (FarRectangles.anchor hp s).val)

theorem getD_eq_getElem {b : List Bool} {i : ℕ} (hi : i < b.length) :
    b.getD i false = b[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem maskedFinset_card_eq_popcount {b : List Bool} (hb : b.length = h) :
    (maskedFinset h b).card = popcount b := by
  induction h generalizing b with
  | zero =>
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero hb
      subst hb0
      simp [maskedFinset, popcount]
  | succ h ih =>
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, b = x :: xs := by
        cases b with
        | nil => simp at hb
        | cons x xs => exact ⟨x, xs, rfl⟩
      have hxs : xs.length = h := by simpa using hb
      have ih' := ih hxs
      rw [maskedFinset, Finset.card_filter] at ih' ⊢
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin h, if (x :: xs).getD i.succ.val false = true then (1 : ℕ) else 0)
          = ∑ i : Fin h, if xs.getD i.val false = true then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      have hhead : (x :: xs).getD (0 : Fin (h + 1)).val false = x := by simp
      rw [htail, hhead]
      cases x <;> simp [popcount] at ih' ⊢ <;> omega

theorem maskVec_injective : Function.Injective (maskVec h) := by
  intro a b hab
  apply Equiv.injective (AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm
  funext i
  have hget := congrArg (fun l : List Bool => l[i.val]?) hab
  simp only [maskVec] at hget
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
  simp only [i.isLt, dif_pos, Option.some.injEq] at hget
  have hiff : ((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm a i = 1)
      ↔ ((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm b i = 1) := by
    have hdec : decide ((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm a i = 1)
        = decide ((AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm b i = 1) := hget
    exact decide_eq_decide.mp hdec
  have hval : ∀ x : Fin 2, x ≠ 1 → x.val = 0 := by
    intro x hx
    have hv : x.val ≠ 1 := by
      intro hv
      exact hx (Fin.ext hv)
    omega
  apply Fin.ext
  by_cases ha : (AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm a i = 1
  · have hb := hiff.mp ha
    rw [ha, hb]
  · have hb : (AdaptiveTape.AstraPivot.Digits.packEquiv 2 h).symm b i ≠ 1 := by
      intro hb
      exact ha (hiff.mpr hb)
    rw [hval _ ha, hval _ hb]

theorem nodup_allMasks : (allMasks h).Nodup := by
  unfold allMasks
  rw [List.nodup_ofFn]
  exact maskVec_injective

theorem mem_allMasks_length {b : List Bool} (hb : b ∈ allMasks h) : b.length = h := by
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hb
  simp [maskVec]

theorem toSupport_eq_some_iff {b : List Bool} {s : FarRectangles.Support h p} :
    toSupport h p b = some s ↔ b.length = h ∧ maskedFinset h b = s.val := by
  unfold toSupport
  by_cases hlen : b.length = h
  · by_cases hcard : (maskedFinset h b).card = p
    · rw [dif_pos hlen, dif_pos hcard]
      constructor
      · intro hs
        refine ⟨hlen, ?_⟩
        have h1 := congrArg Subtype.val (Option.some.inj hs)
        exact h1
      · intro hs
        congr 1
        exact Subtype.ext hs.2
    · rw [dif_pos hlen, dif_neg hcard]
      constructor
      · intro hs
        simp at hs
      · intro hs
        exfalso
        apply hcard
        rw [hs.2, s.property]
  · rw [dif_neg hlen]
    constructor
    · intro hs
      simp at hs
    · intro hs
      exact absurd hs.1 hlen

theorem eq_maskOfSupport_of_maskedFinset_eq {b : List Bool}
    {s : FarRectangles.Support h p} (hb : b.length = h)
    (hmask : maskedFinset h b = s.val) : b = maskOfSupport s := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < h
  · have hib : n < b.length := hb.symm ▸ hn
    have hmem : (⟨n, hn⟩ : Fin h) ∈ s.val ↔ b[n]'hib = true := by
      have h1 : (⟨n, hn⟩ : Fin h) ∈ maskedFinset h b ↔ b.getD n false = true := by
        simp [maskedFinset]
      rw [hmask] at h1
      rw [getD_eq_getElem hib] at h1
      exact h1
    rw [List.getElem?_eq_getElem hib]
    simp only [maskOfSupport, List.getElem?_ofFn, hn, dif_pos, Option.some.injEq]
    cases hbv : b[n]'hib <;> simp [hbv] at hmem ⊢ <;> tauto
  · have hb' : b.length ≤ n := by rw [hb]; omega
    rw [List.getElem?_eq_none_iff.mpr hb']
    simp only [maskOfSupport, List.getElem?_ofFn, hn, dif_neg, not_false_eq_true]

theorem maskedFinset_maskOfSupport (s : FarRectangles.Support h p) :
    maskedFinset h (maskOfSupport s) = s.val := by
  ext i
  simp only [maskedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_eq_getElem (show i.val < (maskOfSupport s).length by simp [maskOfSupport, i.isLt])]
  simp [maskOfSupport]

theorem popcount_maskOfSupport (s : FarRectangles.Support h p) :
    popcount (maskOfSupport s) = p := by
  have hlen : (maskOfSupport s).length = h := by simp [maskOfSupport]
  rw [← maskedFinset_card_eq_popcount hlen, maskedFinset_maskOfSupport, s.property]

theorem maskOfSupport_mem_allMasks (s : FarRectangles.Support h p) :
    maskOfSupport s ∈ allMasks h := by
  unfold allMasks
  apply List.mem_ofFn.mpr
  refine ⟨(AdaptiveTape.AstraPivot.Digits.packEquiv 2 h)
    (fun i => if i ∈ s.val then 1 else 0), ?_⟩
  simp only [maskVec, Equiv.symm_apply_apply, maskOfSupport]
  congr 1
  funext i
  by_cases hi : i ∈ s.val <;> simp [hi]

theorem toSupport_maskOfSupport (s : FarRectangles.Support h p) :
    toSupport h p (maskOfSupport s) = some s := by
  rw [toSupport_eq_some_iff]
  exact ⟨by simp [maskOfSupport], maskedFinset_maskOfSupport s⟩

theorem toSupport_injective_on :
    ∀ (a a' : List Bool) (b : FarRectangles.Support h p),
      b ∈ toSupport h p a → b ∈ toSupport h p a' → a = a' := by
  intro a a' s ha ha'
  have haeq : toSupport h p a = some s := ha
  have haeq' : toSupport h p a' = some s := ha'
  rw [toSupport_eq_some_iff] at haeq haeq'
  obtain ⟨hlen, hmask⟩ := haeq
  obtain ⟨hlen', hmask'⟩ := haeq'
  rw [eq_maskOfSupport_of_maskedFinset_eq hlen hmask,
    eq_maskOfSupport_of_maskedFinset_eq hlen' hmask']

theorem nodup_supportList : (supportList h p).Nodup := by
  unfold supportList
  exact List.Nodup.filterMap toSupport_injective_on nodup_allMasks

theorem mem_supportList (s : FarRectangles.Support h p) : s ∈ supportList h p := by
  unfold supportList
  rw [List.mem_filterMap]
  exact ⟨maskOfSupport s, maskOfSupport_mem_allMasks s, toSupport_maskOfSupport s⟩

theorem supportList_perm_univ :
    List.Perm (supportList h p) (Finset.univ : Finset (FarRectangles.Support h p)).toList := by
  rw [List.perm_ext_iff_of_nodup nodup_supportList (Finset.nodup_toList Finset.univ)]
  intro s
  simp [mem_supportList s]

theorem supportList_length :
    (supportList h p).length = Nat.choose h p := by
  have hlen := List.Perm.length_eq (supportList_perm_univ (h := h) (p := p))
  rw [Finset.length_toList, Finset.card_univ] at hlen
  rw [hlen]
  simp [FarRectangles.Support, Fintype.card_finset_len]

theorem toSupport_eq_none_of_popcount_ne {b : List Bool}
    (hb : b.length = h) (hpop : popcount b ≠ p) : toSupport h p b = none := by
  unfold toSupport
  rw [dif_pos hb, dif_neg]
  intro hcard
  apply hpop
  rw [← maskedFinset_card_eq_popcount hb, hcard]

theorem toSupport_eq_some_of_popcount_eq {b : List Bool}
    (hb : b.length = h) (hpop : popcount b = p) :
    ∃ s : FarRectangles.Support h p, toSupport h p b = some s ∧ maskOfSupport s = b := by
  have hcard : (maskedFinset h b).card = p := by
    rw [maskedFinset_card_eq_popcount hb, hpop]
  refine ⟨⟨maskedFinset h b, hcard⟩, ?_, ?_⟩
  · rw [toSupport_eq_some_iff]
    exact ⟨hb, rfl⟩
  · exact (eq_maskOfSupport_of_maskedFinset_eq hb rfl).symm

theorem encodingBool_eq_map_maskOfSupport (h p : ℕ) :
    encodingBool h p = (supportList h p).map maskOfSupport := by
  have aux : ∀ l : List (List Bool), (∀ b ∈ l, b.length = h) →
      l.filter (fun b => decide (popcount b = p))
        = (l.filterMap (toSupport h p)).map maskOfSupport := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hl
        have hx : x.length = h := hl x (by simp)
        have hxs : ∀ b ∈ xs, b.length = h := fun b hb => hl b (by simp [hb])
        simp only [List.filter_cons, List.filterMap_cons]
        rw [ih hxs]
        by_cases hpop : popcount x = p
        · obtain ⟨s, hs, hmask⟩ := toSupport_eq_some_of_popcount_eq hx hpop
          simp only [decide_eq_true_eq, hpop, ↓reduceIte]
          rw [hs, List.map_cons, hmask]
        · have hnone : toSupport h p x = none := toSupport_eq_none_of_popcount_ne hx hpop
          simp [hpop, hnone]
  unfold encodingBool supportList
  exact aux (allMasks h) (fun b hb => mem_allMasks_length hb)

/-- Headline: deterministic covering of all supports at `h = 2*p-1`, no duplicates. -/
theorem supportList_2p1_perm (p : ℕ) :
    List.Perm (supportList (2 * p - 1) p)
      (Finset.univ : Finset (FarRectangles.Support (2 * p - 1) p)).toList :=
  supportList_perm_univ

theorem nodup_supportList_2p1 (p : ℕ) : (supportList (2 * p - 1) p).Nodup :=
  nodup_supportList

/-- Headline literal equation at `h = 2*p-1`, ordered by `packEquiv 2 (2*p-1)`. -/
theorem encodingBool_2p1_eq (p : ℕ) :
    encodingBool (2 * p - 1) p
      = (supportList (2 * p - 1) p).map maskOfSupport :=
  encodingBool_eq_map_maskOfSupport (2 * p - 1) p

theorem anchorList_length {p : ℕ} (hp : 0 < p) :
    (anchorList hp).length = Nat.choose (2 * p - 1) p := by
  simp [anchorList, supportList_length]

theorem mem_anchorList {p : ℕ} (hp : 0 < p) (s : FarRectangles.Support (2 * p - 1) p) :
    (FarRectangles.anchor hp s).val ∈ anchorList hp := by
  exact List.mem_map.mpr ⟨s, mem_supportList s, rfl⟩

#print axioms supportList_perm_univ
#print axioms nodup_supportList
#print axioms encodingBool_eq_map_maskOfSupport
#print axioms supportList_2p1_perm
#print axioms encodingBool_2p1_eq
#print axioms anchorList_length

end
end AdaptiveTape.StrokeMinor.SupportCover
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

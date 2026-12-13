/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEntryWire
import AdaptiveNativeStrokeAnchor

/-!
# Effective compact control for the deterministic stroke anchor index

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file builds,
for arbitrary `p, k` (and rectangle key `r`, reference/alternate points
`ref, alt`; nothing is specialised), a single `Code.Poly` tally function

`firstCount : Tally × List (List Tally) × List (List Tally) → Tally`

which, on `(tally p, encLabel ref.lab, encLabel alt.lab)`, returns
`tally (StrokeAnchor.indexOf r ref alt).val`: the first outer position
`i : Fin (2*p-1)` whose inner Hamming distance is `p`, or `0` when there is
none.

Construction, reusing the checked `StrokeEntryWire` primitives
(`innerDistOf_encWord_length`, `outerPairs`, `encLabel`, `eqLenOne`):

1. `hitOne` at each zipped outer position is the length-equality indicator
   between the inner distance tally and the common prime tally:
   its length is `1` iff `hammingDist (v i) (w i) = p`.
2. `hits` is the `polyPush` map of `hitOne` over `outerPairs`.
3. `firstScan` folds the hit tallies with `scanStep` (via `Carry.trek`):
   the state `(found, count)` freezes at the first length-`1` hit and
   otherwise conses one unit, so `count` is the first hit index.
4. `firstCount` outputs the count when found, and `tally 0` otherwise —
   exactly `StrokeAnchor.indexOf`'s `find? … |>.getD 0` default.

All parameters vary; no `m, p` is hardcoded.  Namespace
`AdaptiveTape.StrokeMinor.StrokeIndexWire`.  No downstream/Walsh imports,
no dependence on other workers' scratch files.  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeIndexWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange

/-! ## The per-position hit indicator -/

/-- Hit at one outer position: `1` (as a tally length) iff the inner
distance tally has the same length as the prime tally. -/
def hitOne (q : Tally × (List Tally × List Tally)) : Tally :=
  eqLenOne (innerDistOf q.2, q.1)

theorem hitOne_poly : Poly hitOne := by
  have hsnd : Poly (fun q : Tally × (List Tally × List Tally) => q.2) := by
    fun_prop
  have hinner : Poly (fun q : Tally × (List Tally × List Tally) =>
      innerDistOf q.2) :=
    hsnd.compose innerDistOf_poly
  have hfst : Poly (fun q : Tally × (List Tally × List Tally) => q.1) := by
    fun_prop
  have hpair : Poly (fun q : Tally × (List Tally × List Tally) =>
      ((innerDistOf q.2, q.1) : Tally × Tally)) :=
    hinner.pair hfst
  exact hpair.compose eqLenOne_poly

theorem hitOne_enc_length {p a : ℕ} (x y : Word p a) :
    (hitOne (tally p, (encWord x, encWord y))).length =
      if hammingDist x y = p then 1 else 0 := by
  simp [hitOne, eqLenOne_length, innerDistOf_encWord_length]

/-! ## The hit list over the zipped outer positions -/

/-- Per-position hits, with the common prime tally pushed in. -/
def hits (q : Tally × List (List Tally) × List (List Tally)) : List Tally :=
  (outerPairs q).map (fun r => hitOne (q.1, r))

theorem hits_poly : Poly hits := by
  have hprep : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      ((q.1, outerPairs q) : Tally × List (List Tally × List Tally))) := by
    have hfst : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
        q.1) := by fun_prop
    exact hfst.pair outerPairs_poly
  have hpush : Poly (polyPush hitOne) :=
    Poly.push ([] : Tally) (([] : List Tally), ([] : List Tally)) hitOne_poly
  have heq : hits =
      fun q : Tally × List (List Tally) × List (List Tally) =>
        polyPush hitOne (q.1, outerPairs q) := by
    funext q
    rfl
  rw [heq]
  exact hprep.compose hpush

theorem outerPairs_enc {p a : ℕ} (v w : Label p a) :
    outerPairs (tally p, encLabel v, encLabel w) =
      List.ofFn (fun i => (encWord (v i), encWord (w i))) := by
  have hlen : (encLabel v).length = (encLabel w).length := by
    simp [encLabel_length]
  unfold outerPairs
  rw [zipTruncG_eq_zip_of_length_eq _ _ hlen]
  simp only [encLabel]
  rw [zip_ofFn_pairs]

theorem hits_enc {p a : ℕ} (v w : Label p a) :
    hits (tally p, encLabel v, encLabel w) =
      List.ofFn (fun i => hitOne (tally p, (encWord (v i), encWord (w i)))) := by
  rw [hits, outerPairs_enc, List.map_ofFn]
  rfl

/-! ## The frozen first-hit scan -/

/-- Length-`1` test on a tally, as an `Easy` word (via `Iter.linked`
against `tally 1`). -/
def lenOneTest (t : Tally) : Bool := decide (t.length = 1)

theorem lenOneTest_poly : Poly lenOneTest := by
  have hp : Easy (fun t : Tally => (t, tally 1)) :=
    Easy.identity.pair (Easy.const (tally 1))
  have h : Easy (fun t : Tally => decide (t.length = (tally 1).length)) :=
    hp.compose Iter.linked
  unfold lenOneTest
  simpa using h.poly

/-- One scan step on the state `(found, count)`: once found, or on a
length-`1` hit, freeze as `(true, count)`; otherwise cons one unit onto
the count. -/
def scanStep (q : Unit × (Bool × Tally) × Tally) : Bool × Tally :=
  bif q.2.1.1 || lenOneTest q.2.2 then (true, q.2.1.2)
    else (false, () :: q.2.1.2)

theorem scanStep_poly : Poly scanStep := by
  have hstate : Poly (fun q : Unit × (Bool × Tally) × Tally => q.2.1) := by
    fun_prop
  have hfound : Poly (fun q : Unit × (Bool × Tally) × Tally => q.2.1.1) :=
    hstate.fstCompose
  have hcount : Poly (fun q : Unit × (Bool × Tally) × Tally => q.2.1.2) :=
    hstate.sndCompose
  have hcand : Poly (fun q : Unit × (Bool × Tally) × Tally => q.2.2) := by
    fun_prop
  have hhitlen : Poly (fun q : Unit × (Bool × Tally) × Tally =>
      lenOneTest q.2.2) :=
    hcand.compose lenOneTest_poly
  have hcond : Poly (fun q : Unit × (Bool × Tally) × Tally =>
      q.2.1.1 || lenOneTest q.2.2) :=
    ((hfound.pair hhitlen).compose Iter.conn_easy.poly)
  have hthen : Poly (fun q : Unit × (Bool × Tally) × Tally =>
      ((true, q.2.1.2) : Bool × Tally)) := by
    have htrue : Poly (fun q : Unit × (Bool × Tally) × Tally => (true : Bool)) :=
      (Easy.const true).poly
    exact htrue.pair hcount
  have helse : Poly (fun q : Unit × (Bool × Tally) × Tally =>
      ((false, () :: q.2.1.2) : Bool × Tally)) := by
    have hfalse : Poly (fun q : Unit × (Bool × Tally) × Tally =>
        (false : Bool)) :=
      (Easy.const false).poly
    have hcons : Poly (fun q : Unit × (Bool × Tally) × Tally =>
        () :: q.2.1.2) := by
      have he : Poly (fun t : Tally => () :: t) := by
        have hconst : Poly (fun _ : Tally => (Unit.unit : Unit)) := by
          fun_prop
        exact (hconst.pair Easy.identity.poly).compose
          (Easy.cons (X := Unit)).poly
      exact hcount.compose he
    exact hfalse.pair hcons
  have h := hcond.choose hthen helse
  unfold scanStep
  exact h

theorem scanStep_size_le (u : Unit) (s : Bool × Tally) (c : Tally) :
    size (scanStep (u, s, c)) ≤ size s + 6 * (size u + size c) := by
  have hu : 1 ≤ size u := size_pos u
  have hc : 1 ≤ size c := size_pos c
  have hs2 : 1 ≤ size s.2 := size_pos s.2
  by_cases hcond : s.1 || lenOneTest c
  · have hstep : scanStep (u, s, c) = (true, s.2) := by
      unfold scanStep
      simp [hcond]
    rw [hstep]
    simp only [size_prod, size_bit]
    have hs_eq : size s = size s.1 + size s.2 + 1 := size_prod s
    have h1 : size s.1 = 1 := size_bit s.1
    omega
  · have hstep : scanStep (u, s, c) = (false, () :: s.2) := by
      unfold scanStep
      simp [hcond]
    rw [hstep]
    simp only [size_prod, size_bit, size_cons]
    have hs_eq : size s = size s.1 + size s.2 + 1 := size_prod s
    have h1 : size s.1 = 1 := size_bit s.1
    have hu2 : size (()) = 1 := by cases () ; rfl
    omega

/-- The scan is `Poly`, by the checked `polyTrek` fold. -/
def firstScan (q : Tally × List (List Tally) × List (List Tally)) :
    Bool × Tally :=
  trek scanStep (hits q, (), (false, []))

theorem firstScan_poly : Poly firstScan := by
  have hstart : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      (hits q, (), (false, ([] : Tally)))) := by
    have hconst : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
        (((), (false, ([] : Tally))) : Unit × (Bool × Tally))) := by fun_prop
    exact hits_poly.pair hconst
  have htrek : Poly (trek scanStep) :=
    polyTrek scanStep scanStep_poly 6 (by
      intro u s c
      exact scanStep_size_le u s c)
  exact hstart.compose htrek

/-- Appending a cons after a tally prefix commutes with the cons. -/
theorem tally_append_cons (n : ℕ) (t : Tally) :
    tally n ++ () :: t = () :: (tally n ++ t) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [tally_succ, List.cons_append]
    rw [ih]

/-- Frozen state stays frozen through a `trek` scan. -/
theorem trek_scanStep_frozen (l : List Tally) (t : Tally) :
    trek scanStep (l, (), (true, t)) = (true, t) := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih =>
    change trek scanStep (l, (), scanStep ((), (true, t), c)) = (true, t)
    have h : scanStep ((), (true, t), c) = (true, t) := by
      unfold scanStep
      simp [lenOneTest]
    rw [h]
    exact ih t

/-- With no length-`1` entry the found flag stays `false`. -/
theorem trek_scanStep_not_found {l : List Tally}
    (h : ∀ c ∈ l, c.length ≠ 1) (t : Tally) :
    (trek scanStep (l, (), (false, t))).1 = false := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih =>
    change (trek scanStep (l, (), scanStep ((), (false, t), c))).1 = false
    have hc : c.length ≠ 1 := h c (List.mem_cons_self)
    have hstep : scanStep ((), (false, t), c) = (false, () :: t) := by
      unfold scanStep
      have hd : lenOneTest c = false := by
        rw [lenOneTest, decide_eq_false_iff_not]
        exact hc
      simp [hd]
    rw [hstep]
    exact ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) (() :: t)

/-- First length-`1` hit at position `k` (generalised over the initial
count tally `t`): the scan ends at `(true, tally k ++ t)`. -/
theorem trek_scanStep_first {l : List Tally} {k : ℕ}
    (hpre : ∀ j < k, l[j]?.map List.length ≠ some 1)
    (hhit : l[k]?.map List.length = some 1) (t : Tally) :
    trek scanStep (l, (), (false, t)) = (true, tally k ++ t) := by
  induction l generalizing k t with
  | nil =>
    simp at hhit
  | cons c l ih =>
    change trek scanStep (l, (), scanStep ((), (false, t), c)) = _
    by_cases hk0 : k = 0
    · subst hk0
      have hc : c.length = 1 := by
        have hh := hhit
        simp at hh
        exact hh
      have hstep : scanStep ((), (false, t), c) = (true, t) := by
        unfold scanStep
        simp [lenOneTest, hc]
      rw [hstep, trek_scanStep_frozen]
      simp [tally]
    · have hk1 : 0 < k := by omega
      have hc : c.length ≠ 1 := by
        have hh := hpre 0 hk1
        simp at hh
        by_contra hcon
        exact hh (by simp [hcon])
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstep : scanStep ((), (false, t), c) = (false, () :: t) := by
        unfold scanStep
        have hd : lenOneTest c = false := by
          rw [lenOneTest, decide_eq_false_iff_not]
          exact hc
        simp [hd]
      rw [hstep]
      have ih' := ih (k := k') (t := () :: t)
        (by
          intro j hj
          have hh := hpre (j + 1) (by omega)
          simp only [List.getElem?_cons_succ] at hh
          exact hh)
        (by simpa using hhit)
      rw [ih']
      have hsucc : tally (k' + 1) ++ t = tally k' ++ () :: t := by
        rw [tally_succ, List.cons_append]
        exact (tally_append_cons k' t).symm
      rw [hsucc]

/-! ## The first-index wire -/

/-- **`firstCount`**: the first hit index as a tally, or `tally 0` when
no outer position is a hit. -/
def firstCount (q : Tally × List (List Tally) × List (List Tally)) : Tally :=
  bif (firstScan q).1 then (firstScan q).2 else []

/-- **`firstCount` is `Poly`**, uniformly in the prime tally and both label
encodings (all parameters vary). -/
theorem firstCount_poly : Poly firstCount := by
  have htest : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      (firstScan q).1) :=
    firstScan_poly.fstCompose
  have hval : Poly (fun q : Tally × List (List Tally) × List (List Tally) =>
      (firstScan q).2) :=
    firstScan_poly.sndCompose
  have h0 : Poly (fun _ : Tally × List (List Tally) × List (List Tally) =>
      ([] : Tally)) := by fun_prop
  have h := htest.choose hval h0
  unfold firstCount
  exact h

/-! ## Semantics: `firstCount` computes `StrokeAnchor.indexOf` -/

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- Length readback of a hit at position `i` in the encoded hit list. -/
theorem hits_getElem?_map_length (ref alt : Pt r) (i : Fin (2 * p - 1)) :
    (hits (tally p, encLabel ref.lab, encLabel alt.lab))[i.val]?.map List.length =
      some (if hammingDist (ref.lab i) (alt.lab i) = p then 1 else 0) := by
  have hget : (hits (tally p, encLabel ref.lab, encLabel alt.lab))[i.val]? =
      some (hitOne (tally p, (encWord (ref.lab i), encWord (alt.lab i)))) := by
    rw [hits_enc, List.getElem?_eq_getElem (by simpa using i.isLt), List.getElem_ofFn]
  rw [hget]
  simp [hitOne_enc_length]

/-- **Semantics of the wire.** For arbitrary `p k hp r ref alt`,
`firstCount (tally p, encLabel ref.lab, encLabel alt.lab)` is exactly
`tally (StrokeAnchor.indexOf r ref alt).val`, the first outer index at
which `alt` and `ref` are at inner Hamming distance `p`, or `0` when
there is none. -/
theorem firstCount_tally (ref alt : Pt r) :
    firstCount (tally p, encLabel ref.lab, encLabel alt.lab) =
        tally (AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
          r ref alt).val ∧
      (firstCount (tally p, encLabel ref.lab, encLabel alt.lab)).length =
        (AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
          r ref alt).val := by
  -- The scan predicate used by `StrokeAnchor.indexOf`.
  set pred : Fin (2 * p - 1) → Bool :=
    fun a => decide (hammingDist (alt.lab a) (ref.lab a) = p) with hpred
  have hfin : List.finRange (2 * p - 1) = List.ofFn id := by
    rw [List.ofFn_id]
  by_cases hex : ∃ i : Fin (2 * p - 1),
      hammingDist (alt.lab i) (ref.lab i) = p
  · -- A hit exists: `find?` is `some b`, minimal at `b`.
    obtain ⟨i₀, hi₀⟩ := hex
    have hsome : ((List.finRange (2 * p - 1)).find? pred).isSome :=
      List.find?_isSome.mpr ⟨i₀, List.mem_finRange i₀, by simp [hpred, hi₀]⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    have hb' : (List.ofFn id).find? pred = some b := by
      rwa [hfin] at hb
    obtain ⟨hpb, i, hfi, hmin⟩ := List.find?_ofFn_eq_some.mp hb'
    simp only [id_eq] at hfi
    subst hfi
    have hidx : AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
        r ref alt = i := by
      unfold AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
      rw [hb]
      rfl
    have hpb' : hammingDist (alt.lab i) (ref.lab i) = p := by
      have hh : pred i = true := hpb
      simpa [hpred] using hh
    have hpre : ∀ j < i.val,
        (hits (tally p, encLabel ref.lab, encLabel alt.lab))[j]?.map
            List.length ≠ some 1 := by
      intro j hj hj1
      set jj : Fin (2 * p - 1) := ⟨j, lt_trans hj i.isLt⟩ with hjj
      have hget := hits_getElem?_map_length ref alt jj
      rw [hget] at hj1
      have hdist1 : hammingDist (ref.lab jj) (alt.lab jj) = p := by
        simp at hj1
        exact hj1
      have hmin' := hmin jj hj
      simp only [id_eq] at hmin'
      have hnot : ¬ pred jj = true := hmin'
      have hdist2 : hammingDist (alt.lab jj) (ref.lab jj) ≠ p := by
        intro hd
        apply hnot
        simp [hpred, hd]
      exact hdist2 (by rw [hammingDist_comm]; exact hdist1)
    have hhit : (hits (tally p, encLabel ref.lab, encLabel alt.lab))[i.val]?.map
        List.length = some 1 := by
      rw [hits_getElem?_map_length]
      have hd : hammingDist (ref.lab i) (alt.lab i) = p := by
        rw [hammingDist_comm]
        exact hpb'
      simp [hd]
    have hscan : firstScan (tally p, encLabel ref.lab, encLabel alt.lab) =
        (true, tally i.val) := by
      unfold firstScan
      have hh := trek_scanStep_first hpre hhit ([] : Tally)
      simpa using hh
    have hfc : firstCount (tally p, encLabel ref.lab, encLabel alt.lab) =
        tally i.val := by
      unfold firstCount
      rw [hscan]
      simp
    rw [hidx]
    exact ⟨hfc, by rw [hfc, tally_length]⟩
  · -- No hit: `find?` is `none`, so `indexOf` defaults to `0`, and the
    -- scan never sets the found flag.
    push_neg at hex
    have hnone : (List.finRange (2 * p - 1)).find? pred = none := by
      rw [List.find?_eq_none]
      intro a _
      simp [hpred, hex a]
    have hidx : AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
        r ref alt = ⟨0, by omega⟩ := by
      unfold AdaptiveTape.NativeSite.AstraMint.StrokeAnchor.indexOf
      rw [hnone]
      rfl
    have hmiss : ∀ c ∈ hits (tally p, encLabel ref.lab, encLabel alt.lab),
        c.length ≠ 1 := by
      intro c hc hc1
      rw [hits_enc] at hc
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
      have hlen : c.length =
          if hammingDist (ref.lab i) (alt.lab i) = p then 1 else 0 := by
        rw [← hi]
        exact hitOne_enc_length (ref.lab i) (alt.lab i)
      rw [hlen] at hc1
      have hd : hammingDist (ref.lab i) (alt.lab i) = p := by
        by_contra hd
        simp [hd] at hc1
      exact hex i (by rw [hammingDist_comm]; exact hd)
    have hscan1 : (firstScan (tally p,
        encLabel ref.lab, encLabel alt.lab)).1 = false := by
      unfold firstScan
      exact trek_scanStep_not_found hmiss []
    have hfc : firstCount (tally p, encLabel ref.lab, encLabel alt.lab) =
        ([] : Tally) := by
      unfold firstCount
      simp [hscan1]
    rw [hidx]
    exact ⟨hfc, by rw [hfc]; rfl⟩

#print axioms firstCount_poly
#print axioms firstCount_tally

end AdaptiveTape.StrokeMinor.StrokeIndexWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

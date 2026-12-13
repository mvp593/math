/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAnchor
import AdaptiveNativeStrokeEntryWire
import AdaptiveNativePolyAt

/-!
# Effective compact control for the live-mask test on encoded stroke points

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), this file builds, for arbitrary `p, k` and rectangle key `r`
(nothing specialised, no hardcoded `m, p`), a single `Code.Poly` function

`maskAny : List (Bool × List (List Tally)) × Tally × List Tally → Bool`

testing whether any encoded point in the list has, at the given tally
index, a word tally-equal to the supplied word.  Construction:

1. `getRow` picks the `idx.length`-th row of an encoded label
   (`OAI.Computability.IntegerMultiplication.Code.Iter.pick`, `Easy`); on `EntryWire.encLabel v` at `tally i.val`
   it is exactly `EntryWire.encWord (v i)`.
2. `ptHit` tests one encoded point: row length equals the target word
   length (`Iter.linked`) and the `EntryWire.innerDistOf` length is `0`
   (the tally-length-zero test), conjoined as a `Bool`.  On encodings this
   is the word equality `v i = w`, via `innerDistOf_encWord_length`.
3. `ptHit` is pushed over the point list with common data
   `(index tally, target word)` (`Poly.push`); hits are mapped to unit
   tallies, summed with `EntryWire.sumTalliesE`, and the result is `true`
   iff the sum is nonzero.

Main theorem `maskAny_pointsList_iff_live`: on
`(StrokeAnchor.pointsList r).map (fun j => (j.side, EntryWire.encLabel
j.lab))`, with index tally `tally i.val` and target `EntryWire.encWord w`,
`maskAny` is `true` iff `AstraPivot.Pt.live r (i, w)`, i.e. iff some point
of the rectangle has label word `w` at coordinate `i` (`StrokeAnchor`
enumerates every point, by `mem_pointsList`).

Namespace `AdaptiveTape.StrokeMinor.StrokeMaskWireSlim32`.  No downstream
imports, no dependence on other workers' scratch files.  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeMaskWireSlim32

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.Interchange

/-! ## Generic row lookup (`Iter.pick` for rows) -/

/-- The `q.2.length`-th row of a list of rows, defaulting to `[]`. -/
def getRow (q : List (List Tally) × Tally) : List Tally :=
  (q.1[q.2.length]?).getD []

theorem getElem?_getD_eq_headD_drop_rows (l : List (List Tally)) (n : ℕ) :
    (l[n]?).getD [] = (l.drop n).headD [] := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => simpa using ih l

theorem getRow_eq_pick :
    getRow = OAI.Computability.IntegerMultiplication.Code.Iter.pick ([] : List Tally) := by
  funext q
  rw [getRow, OAI.Computability.IntegerMultiplication.Code.Iter.pick,
    getElem?_getD_eq_headD_drop_rows]

/-- **`getRow` is `Poly`**: it is `OAI.Computability.IntegerMultiplication.Code.Iter.pick []`, hence `Easy`. -/
theorem getRow_poly : Poly getRow := by
  rw [getRow_eq_pick]
  exact (OAI.Computability.IntegerMultiplication.Code.Iter.facile ([] : List Tally)).poly

theorem getRow_ofFn {n : ℕ} {f : Fin n → List Tally} {i : Fin n} :
    getRow (List.ofFn f, tally i.val) = f i := by
  have h : (List.ofFn f)[i.val]? = some (f i) := by
    simp
  simp [getRow, h]

theorem getRow_encLabel {p a : ℕ} (v : Label p a) (i : Fin (2 * p - 1)) :
    getRow (encLabel v, tally i.val) = encWord (v i) := by
  rw [encLabel]
  exact getRow_ofFn

/-! ## Scalar zero-length test on a tally, as a `Bool` -/

/-- `true` iff the tally is empty. -/
def lenZeroTally (t : Tally) : Bool := decide (t.length = 0)

theorem lenZeroTally_poly : Poly lenZeroTally := by
  have hp : Easy (fun t : Tally => (t, ([] : Tally))) :=
    Easy.identity.pair (Easy.const [])
  have h : Easy (lenZeroTally) := hp.compose Iter.linked
  exact h.poly

theorem lenZeroTally_iff (t : Tally) : lenZeroTally t = true ↔ t.length = 0 := by
  simp [lenZeroTally]

/-! ## The per-point hit test -/

/-- One encoded point hits: its row at the index tally has the same
length as the target word and zero inner distance from it. -/
def ptHit (q : (Tally × List Tally) × (Bool × List (List Tally))) : Bool :=
  decide ((getRow (q.2.2, q.1.1)).length = q.1.2.length) &&
    lenZeroTally (innerDistOf (getRow (q.2.2, q.1.1), q.1.2))

theorem ptHit_poly : Poly ptHit := by
  have hrow : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
      getRow (q.2.2, q.1.1)) := by
    have hprep : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
        ((q.2.2, q.1.1) : List (List Tally) × Tally)) := by
      have h : Easy (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
          ((q.2.2, q.1.1) : List (List Tally) × Tally)) := by fun_prop
      exact h.poly
    exact hprep.compose getRow_poly
  have htgt : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
      q.1.2) := by
    have h : Easy (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
        q.1.2) := by fun_prop
    exact h.poly
  have hlen : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
      decide ((getRow (q.2.2, q.1.1)).length = q.1.2.length)) :=
    (hrow.pair htgt).compose Iter.linked.poly
  have hzero : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
      lenZeroTally (innerDistOf (getRow (q.2.2, q.1.1), q.1.2))) :=
    ((hrow.pair htgt).compose innerDistOf_poly).compose lenZeroTally_poly
  have hand : Poly (fun q : (Tally × List Tally) × (Bool × List (List Tally)) =>
      (decide ((getRow (q.2.2, q.1.1)).length = q.1.2.length) &&
        lenZeroTally (innerDistOf (getRow (q.2.2, q.1.1), q.1.2)))) :=
    (hlen.pair hzero).compose (Easy.finite (fun b : Bool × Bool => b.1 && b.2)).poly
  exact hand

/-! ## Word equality from Hamming distance zero -/

theorem hammingDist_eq_zero_iff {p a : ℕ} {x y : Word p a} :
    hammingDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext j
    by_contra hj
    have hpos : 0 < hammingDist x y := by
      unfold hammingDist
      rw [Finset.card_pos]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  · intro h
    rw [h]
    unfold hammingDist
    simp

theorem ptHit_enc_iff {p a : ℕ} (v : Label p a) (w : Word p a)
    (i : Fin (2 * p - 1)) (b : Bool) :
    ptHit ((tally i.val, encWord w), (b, encLabel v)) = true ↔ v i = w := by
  have hrow : getRow (encLabel v, tally i.val) = encWord (v i) :=
    getRow_encLabel v i
  have hlen : (encWord (v i)).length = (encWord w).length := by
    simp [encWord_length]
  have hdist := innerDistOf_encWord_length (v i) w
  simp only [ptHit, hrow]
  rw [show decide ((encWord (v i)).length = (encWord w).length) = true from by
    simp [hlen]]
  simp only [Bool.true_and]
  rw [lenZeroTally_iff, hdist, hammingDist_eq_zero_iff]

/-! ## The mask wire: any hit over the encoded point list -/

/-- Unit tally for a hit, empty otherwise. -/
def boolTally1 (b : Bool) : Tally := bif b then tally 1 else []

theorem boolTally1_poly : Poly boolTally1 :=
  (Easy.finite boolTally1).poly

theorem boolTally1_length (b : Bool) :
    (boolTally1 b).length = if b then 1 else 0 := by
  cases b <;> simp [boolTally1]

/-- **`maskAny`**: `true` iff some encoded point hits at the index tally
against the target word. -/
def maskAny (q : List (Bool × List (List Tally)) × Tally × List Tally) : Bool :=
  !lenZeroTally (sumTalliesE
    ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1))

theorem maskAny_poly : Poly maskAny := by
  have hprep : Poly (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
      (((q.2.1, q.2.2), q.1) :
        (Tally × List Tally) × List (Bool × List (List Tally)))) := by
    have h : Easy (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
        (((q.2.1, q.2.2), q.1) :
          (Tally × List Tally) × List (Bool × List (List Tally)))) := by fun_prop
    exact h.poly
  have hpush : Poly (polyPush ptHit) :=
    Poly.push (([] : Tally), ([] : List Tally)) ((false, ([] : List (List Tally))))
      ptHit_poly
  have hhits : Poly (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
      polyPush ptHit ((q.2.1, q.2.2), q.1)) :=
    hprep.compose hpush
  have htallies : Poly (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
      (polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1) :=
    hhits.compose (Poly.maps boolTally1 boolTally1_poly)
  have hsum : Poly (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
      sumTalliesE ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)) :=
    htallies.compose sumTalliesE_poly
  have hnot : Poly (fun q : List (Bool × List (List Tally)) × Tally × List Tally =>
      !lenZeroTally (sumTalliesE
        ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1))) :=
    hsum.compose lenZeroTally_poly |>.compose (Easy.finite (fun b : Bool => !b)).poly
  exact hnot

theorem sumBoolTally1_gen (l : List Bool) (acc : Tally) :
    (trek indStepE (l.map boolTally1, (), acc)).length =
      acc.length + (sumTalliesE (l.map boolTally1)).length := by
  induction l generalizing acc with
  | nil => simp [sumTalliesE, trek]
  | cons b bs ih =>
    simp only [List.map_cons]
    have hstep : (trek indStepE (boolTally1 b :: bs.map boolTally1, (), acc)).length =
        (trek indStepE (bs.map boolTally1, (), boolTally1 b ++ acc)).length := rfl
    rw [hstep, ih]
    have hsum : (sumTalliesE (boolTally1 b :: bs.map boolTally1)).length =
        (boolTally1 b).length + (sumTalliesE (bs.map boolTally1)).length := by
      have hgen : ∀ (acc2 : Tally),
          (trek indStepE (boolTally1 b :: bs.map boolTally1, (), acc2)).length =
            acc2.length + (boolTally1 b).length +
              (sumTalliesE (bs.map boolTally1)).length := by
        intro acc2
        have hs : (trek indStepE (boolTally1 b :: bs.map boolTally1, (), acc2)).length =
            (trek indStepE (bs.map boolTally1, (), boolTally1 b ++ acc2)).length := rfl
        rw [hs]
        have := ih (acc := boolTally1 b ++ acc2)
        rw [this]
        simp only [List.length_append]
        omega
      simpa [sumTalliesE] using hgen ([] : Tally)
    rw [hsum]
    simp only [List.length_append]
    omega

theorem sum_boolTally1_ne_zero_iff {l : List Bool} :
    (sumTalliesE (l.map boolTally1)).length ≠ 0 ↔ true ∈ l := by
  have hcons : ∀ (b : Bool) (bs : List Bool),
      (sumTalliesE (boolTally1 b :: bs.map boolTally1)).length =
        (boolTally1 b).length + (sumTalliesE (bs.map boolTally1)).length := by
    intro b bs
    have h := sumBoolTally1_gen (b :: bs) ([] : Tally)
    simp only [List.map_cons, sumTalliesE, List.length_nil, Nat.zero_add] at h
    have hs : (trek indStepE (boolTally1 b :: bs.map boolTally1, (), ([] : Tally))).length =
        (trek indStepE (bs.map boolTally1, (), boolTally1 b ++ ([] : Tally))).length := rfl
    -- use length formula instead
    have hlen1 := sumTalliesE_length (boolTally1 b :: bs.map boolTally1)
    have hlen2 := sumTalliesE_length (bs.map boolTally1)
    rw [hlen1, hlen2]
    simp
  induction l with
  | nil => simp [sumTalliesE_length]
  | cons b bs ih =>
    simp only [List.map_cons]
    rw [hcons b bs, boolTally1_length]
    cases b with
    | false => simp [ih]
    | true => simp

theorem maskAny_eq_true_iff (q : List (Bool × List (List Tally)) × Tally × List Tally) :
    maskAny q = true ↔
      ∃ e ∈ q.1, ptHit ((q.2.1, q.2.2), e) = true := by
  have hpush : polyPush ptHit ((q.2.1, q.2.2), q.1) =
      q.1.map (fun e => ptHit ((q.2.1, q.2.2), e)) := rfl
  have hlen0 : lenZeroTally (sumTalliesE
      ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)) = false ↔
      (sumTalliesE
        ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)).length ≠ 0 := by
    simp [lenZeroTally]
  constructor
  · intro h
    have hne : (sumTalliesE
        ((q.1.map (fun e => ptHit ((q.2.1, q.2.2), e))).map boolTally1)).length ≠ 0 := by
      rw [← hpush] at *
      have hfalse : lenZeroTally (sumTalliesE
          ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)) = false := by
        have h2 : (!lenZeroTally (sumTalliesE
            ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1))) = true := h
        cases hv : lenZeroTally (sumTalliesE
            ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)) with
        | false => rfl
        | true => simp [hv] at h2
      exact hlen0.mp hfalse
    rw [sum_boolTally1_ne_zero_iff] at hne
    obtain ⟨e, he, hhit⟩ := List.mem_map.mp hne
    exact ⟨e, he, hhit⟩
  · rintro ⟨e, he, hhit⟩
    have hmem : true ∈ q.1.map (fun e => ptHit ((q.2.1, q.2.2), e)) :=
      List.mem_map.mpr ⟨e, he, hhit⟩
    have hne : (sumTalliesE
        ((q.1.map (fun e => ptHit ((q.2.1, q.2.2), e))).map boolTally1)).length ≠ 0 :=
      (sum_boolTally1_ne_zero_iff).mpr hmem
    rw [← hpush] at hne
    have hfalse : lenZeroTally (sumTalliesE
        ((polyPush ptHit ((q.2.1, q.2.2), q.1)).map boolTally1)) = false :=
      hlen0.mpr hne
    simp [maskAny, hfalse]

/-! ## Specialisation to `StrokeAnchor.pointsList` and `Pt.live` -/

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- **Main theorem**: on the encoded `StrokeAnchor.pointsList r`, with
index tally `tally i.val` and target word `encWord w`, `maskAny` is
`true` iff `AstraPivot.Pt.live r (i, w)` — some rectangle point has
label word `w` at coordinate `i`. -/
theorem maskAny_pointsList_iff_live (i : Fin (2 * p - 1)) (w : Word p (2 ^ k)) :
    maskAny ((StrokeAnchor.pointsList r).map
        (fun j => (j.side, encLabel j.lab)), tally i.val, encWord w) = true ↔
      AstraPivot.Pt.live r (i, w) := by
  rw [maskAny_eq_true_iff]
  constructor
  · rintro ⟨e, he, hhit⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    rw [ptHit_enc_iff] at hhit
    exact ⟨j, hhit⟩
  · rintro ⟨j, hj⟩
    refine ⟨(j.side, encLabel j.lab), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨j, StrokeAnchor.mem_pointsList j, rfl⟩
    · exact (ptHit_enc_iff j.lab w i j.side).mpr hj

#print axioms getRow_poly
#print axioms ptHit_poly
#print axioms ptHit_enc_iff
#print axioms maskAny_poly
#print axioms maskAny_eq_true_iff
#print axioms maskAny_pointsList_iff_live

end AdaptiveTape.StrokeMinor.StrokeMaskWireSlim32
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

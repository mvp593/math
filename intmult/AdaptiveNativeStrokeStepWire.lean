/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinorSize
import AdaptiveNativePolyMul
import OAI.Computability.IntegerMultiplication.Code.Iter

/-!
# Poly step wire for `AdaptiveNativeStrokeMinor.step` on the tally encoding

Per chapters 03–04 of `intmult-handoff/completion-proof`, the native
minor iteration is `step = locate` then `grow` (bordering): if no
residual coefficient is nonzero the code is unchanged, otherwise the
first nonzero pivot is bordered in by `grow`.

This file proves the *compact polynomial control* for that one step on
the tally encoding `AdaptiveTape.StrokeMinor.SizeMass.encode`
(`List Tally × List Tally × List (List Tally)`), uniformly in all
parameters (`N`, `p`, `n`, the context type `C` with a `Codec`, the
matrix `A`, the code `c`, and the supplied `find`/`grow` wires; nothing
is hardcoded):

* `stepWire find grow : C × Enc → Enc` is defined by `bif` on the
  nonemptiness of `find (z, enc)`: nonempty sends the head pair to
  `grow`, empty keeps `enc`.  It is assembled only from `Poly.choose`,
  `Poly.pair`/`compose`, the `Easy` emptiness test (`Iter.linked`,
  lengths only) and the `Easy` head (`Iter.leader`), in the checked
  tally style of `AdaptiveNativePolyMul`/`AdaptiveNativePolyAt` and
  `NativePrice`.
* `stepWire_poly`: if both supplied wires are `Poly`, so is `stepWire`.
* `stepWire_correct`: on `enc = SizeMass.encode c` with `c` arbitrary,
  if `find` returns
  `(locate A c (List.finRange N)).toList.map (fun xy =>
    (tally xy.1.val, tally xy.2.val))`
  and `grow` returns `SizeMass.encode (StrokeMinor.grow A c x y)` on
  the matching tallies, then `stepWire` returns `encode c` when
  `locate` is `none`, and `encode (StrokeMinor.grow A c x y)` when
  `locate` is `some (x, y)` — i.e. exactly
  `encode (step A (List.finRange N) ⟨n, c⟩).2`
  (`stepWire_encode_step`).
* `stepWire_size_le`: for `n < N` the output size is at most
  `50 * (N + p + 1)^3`, by `SizeMass.encode_size_le` /
  `SizeMass.grow_encode_size_le`.

No downstream or WalshVisit imports; no `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StepWireSlim30

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code.Iter
open OAI.Computability.NearSquareRoot.Interchange

/-- The tally encoding type of a minor code
(`SizeMass.encode`'s codomain), at any height. -/
abbrev Enc := List Tally × List Tally × List (List Tally)

/-! ## Emptiness test for the found-pair list (Easy, lengths only) -/

/-- `decide (l.length = 0)` is `Easy` on pair lists: pair with `[]`
and compare lengths (`Iter.linked`), as in the upstream `FindWire`. -/
theorem pairListIsEmpty_easy :
    Easy (fun l : List (Tally × Tally) => decide (l.length = 0)) := by
  have hp : Easy (fun l : List (Tally × Tally) =>
      (l, ([] : List (Tally × Tally)))) :=
    Easy.identity.pair (Easy.const [])
  have hl : Easy (fun p : List (Tally × Tally) × List (Tally × Tally) =>
      decide (p.1.length = p.2.length)) :=
    Iter.linked (X := Tally × Tally) (Y := Tally × Tally)
  exact hp.compose hl

/-! ## The step wire -/

variable {C : Type*} [Codec C]

/-- One `locate`-then-`grow` step on `(z, enc)`: run `find`; on a
nonempty result send its head pair (the first nonzero pivot) to
`grow`, on an empty result keep `enc` unchanged. -/
def stepWire
    (find : C × Enc → List (Tally × Tally))
    (grow : (C × Enc) × Tally × Tally → Enc)
    (q : C × Enc) : Enc :=
  bif !(decide ((find q).length = 0))
    then grow ((q.1, q.2), (find q).headD (([] : Tally), ([] : Tally)))
    else q.2

/-- **`stepWire` is `Poly`** whenever the supplied `find` and `grow`
wires are: the test is `Poly.choose`'s boolean, the then-branch is
`grow` after preparing `((z, enc), head (find (z, enc)))`
(`Iter.leader` for the head), the else-branch is the projection. -/
theorem stepWire_poly
    {find : C × Enc → List (Tally × Tally)}
    {grow : (C × Enc) × Tally × Tally → Enc}
    (hfind : Poly find) (hgrow : Poly grow) :
    Poly (stepWire find grow) := by
  have htest : Poly (fun q : C × Enc => decide ((find q).length = 0)) :=
    hfind.compose pairListIsEmpty_easy.poly
  have hnot : Poly (fun q : C × Enc => !(decide ((find q).length = 0))) :=
    htest.compose (Easy.finite (fun b : Bool => !b)).poly
  have hhead : Poly (fun q : C × Enc =>
      (find q).headD (([] : Tally), ([] : Tally))) :=
    hfind.compose (Iter.leader (([] : Tally), ([] : Tally))).poly
  have hself : Poly (fun q : C × Enc => ((q.1, q.2) : C × Enc)) := by
    have h : Easy (fun q : C × Enc => ((q.1, q.2) : C × Enc)) := by fun_prop
    exact h.poly
  have hpair : Poly (fun q : C × Enc =>
      ((q.1, q.2), (find q).headD (([] : Tally), ([] : Tally)))) :=
    hself.pair hhead
  have hgBranch : Poly (fun q : C × Enc =>
      grow ((q.1, q.2), (find q).headD (([] : Tally), ([] : Tally)))) :=
    hpair.compose hgrow
  have hencBranch : Poly (fun q : C × Enc => q.2) := by
    have h : Easy (fun q : C × Enc => q.2) := by fun_prop
    exact h.poly
  unfold stepWire
  exact hnot.choose hgBranch hencBranch

/-! ## Correctness on an arbitrary code -/

variable {N p n : ℕ} [Fact p.Prime]

/-- **Correctness of the step wire**: for every `A`, code `c` (any
height `n`) and context `z`, if `find` returns the tally-mapped
`locate A c (List.finRange N)` and `grow` returns
`SizeMass.encode (StrokeMinor.grow A c x y)` on the tallies of `x, y`,
then `stepWire find grow (z, SizeMass.encode c)` is `encode c` if
`locate` finds nothing, and `encode (grow A c x y)` if it finds
`some (x, y)`. -/
theorem stepWire_correct
    {find : C × Enc → List (Tally × Tally)}
    {grow : (C × Enc) × Tally × Tally → Enc}
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (c : MinorROM.Code (Fin N) (ZMod p) n)
    (z : C)
    (hfind : find (z, SizeMass.encode c) =
      (_root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N)).toList.map
        (fun xy => (tally xy.1.val, tally xy.2.val)))
    (hgrow : ∀ x y : Fin N,
      grow ((z, SizeMass.encode c), (tally x.val, tally y.val)) =
        SizeMass.encode (_root_.AdaptiveTape.StrokeMinor.grow A c x y)) :
    stepWire find grow (z, SizeMass.encode c) =
      match _root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N) with
      | none => SizeMass.encode c
      | some xy =>
          SizeMass.encode (_root_.AdaptiveTape.StrokeMinor.grow A c xy.1 xy.2) := by
  cases hloc : _root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N) with
  | none =>
    have hf0 : find (z, SizeMass.encode c) = [] := by
      rw [hfind, hloc]
      rfl
    simp [stepWire, hf0, hloc]
  | some xy =>
    have hf1 : find (z, SizeMass.encode c) =
        [(tally xy.1.val, tally xy.2.val)] := by
      rw [hfind, hloc]
      rfl
    have h := hgrow xy.1 xy.2
    simp [stepWire, hf1, hloc, h]

/-- The step wire computes exactly the encoding of the actual
`StrokeMinor.step` from `⟨n, c⟩`: correctness on arbitrary `c`. -/
theorem stepWire_encode_step
    {find : C × Enc → List (Tally × Tally)}
    {grow : (C × Enc) × Tally × Tally → Enc}
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (c : MinorROM.Code (Fin N) (ZMod p) n)
    (z : C)
    (hfind : find (z, SizeMass.encode c) =
      (_root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N)).toList.map
        (fun xy => (tally xy.1.val, tally xy.2.val)))
    (hgrow : ∀ x y : Fin N,
      grow ((z, SizeMass.encode c), (tally x.val, tally y.val)) =
        SizeMass.encode (_root_.AdaptiveTape.StrokeMinor.grow A c x y)) :
    stepWire find grow (z, SizeMass.encode c) =
      SizeMass.encode
        (_root_.AdaptiveTape.StrokeMinor.step A (List.finRange N) ⟨n, c⟩).2 := by
  rw [stepWire_correct A c z hfind hgrow]
  cases hloc : _root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N) with
  | none =>
      simp only [_root_.AdaptiveTape.StrokeMinor.step]
      rw [hloc]
  | some xy =>
      simp only [_root_.AdaptiveTape.StrokeMinor.step]
      rw [hloc]

/-- **Size control**: for `n < N`, every output of the step wire on a
valid encoding has `SizeMass.encode`-size at most
`50 * (N + p + 1)^3` (both the keep branch and the `grow` branch). -/
theorem stepWire_size_le
    {find : C × Enc → List (Tally × Tally)}
    {grow : (C × Enc) × Tally × Tally → Enc}
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (c : MinorROM.Code (Fin N) (ZMod p) n)
    (z : C) (hn : n < N)
    (hfind : find (z, SizeMass.encode c) =
      (_root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N)).toList.map
        (fun xy => (tally xy.1.val, tally xy.2.val)))
    (hgrow : ∀ x y : Fin N,
      grow ((z, SizeMass.encode c), (tally x.val, tally y.val)) =
        SizeMass.encode (_root_.AdaptiveTape.StrokeMinor.grow A c x y)) :
    size (stepWire find grow (z, SizeMass.encode c)) ≤ 50 * (N + p + 1) ^ 3 := by
  rw [stepWire_correct A c z hfind hgrow]
  cases hloc : _root_.AdaptiveTape.StrokeMinor.locate A c (List.finRange N) with
  | none =>
    simp only [hloc]
    exact SizeMass.encode_size_le c (by omega)
  | some xy =>
    simp only [hloc]
    exact SizeMass.grow_encode_size_le A c hn xy.1 xy.2

#print axioms pairListIsEmpty_easy
#print axioms stepWire_poly
#print axioms stepWire_correct
#print axioms stepWire_encode_step
#print axioms stepWire_size_le

end AdaptiveTape.StrokeMinor.StepWireSlim30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

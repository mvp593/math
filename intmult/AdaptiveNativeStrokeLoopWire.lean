/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinorSize
import AdaptiveNativeStrokeGetWire
import AdaptiveNativePolyMul

/-!
# Poly loop wire for `AdaptiveNativeStrokeMinor.loop` (LoopWire30)

Per chapters 03 (§3: scalar reductions mod `p`, bounded state) and 04
(§1: a finite loop concatenates its visited indices, proved by induction
on the ordered visits; the local price is a polynomial bound in the input
size) of `intmult-handoff/completion-proof`, this file builds the
polynomial compact control (`Code.Poly`) iterating an abstract encoded
`step` for all varying `N`, `p`, `M` (nothing hardcoded):

* `sizeTallyEnc`: the `size` of an encoded minor `(rows, cols, middle)`
  realised as a tally (`Poly`/`Easy`), so a size comparison becomes a
  length comparison `Code.Iter.small`;
* `stepWire step q`: the raw successor `step q` when its size is at most
  the cap `capTally (pTall, NTall)` (length `50*(N+p+1)^3+2`, the bound of
  `SizeMass.loop_encode_size_le`), and the current state unchanged
  otherwise — the truncating safeguard.  It is `Poly` whenever `step` is,
  by `Poly.choose` on the size test;
* `loopWire step (tally p, tally N, M)`: the `N`-fold guarded iterate
  from the empty encoding `([],[],[])`, `Poly` by `Poly.fold_left` over
  the `tally N` ruler, the cap bounding every prefix iterate by a fixed
  polynomial in the input size.

Correctness: assuming `step` is `Poly` and correct on each valid loop
state (it sends the encoding of `loop A (List.finRange N) t`, `t < N`, to
that of `t+1`), the cap never fires on the valid trajectory — by
`loop_encode_size_le` — so `loopWire` returns
`encode (loop A (List.finRange N) N).2`.

No downstream or WalshVisit imports, no new worker dependencies.
-/

namespace AdaptiveTape.StrokeMinor.LoopWire30

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.StrokeMinor.GetWire28
open AdaptiveTape.StrokeMinor.SizeMass
open AdaptiveTape.NativePoly
open AdaptiveTape.NativePrice
open OAI.Computability.NearSquareRoot.Interchange

variable {N p : ℕ} [Fact p.Prime]

/-- The encoded minor state type: `(rows, cols, middle)` tallies. -/
abbrev Enc := List Tally × List Tally × List (List Tally)

/-- The common input data: `(tally p, tally N, M)`. -/
abbrev Data := Tally × Tally × List (List Tally)

/-- Input to one encoded step: common data paired with the current state. -/
abbrev StepIn := Data × Enc

/-! ## The size of an encoded state as a tally -/

/-- `size` of a list of tallies, as a length formula. -/
theorem size_list_tally (l : List Tally) :
    size l = 2 * l.flatten.length + 2 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [size_cons, size_tally, List.flatten_cons, List.length_append,
      List.length_cons, ih]
    omega

/-- `size` of a tally matrix, as a length formula. -/
theorem size_mid (m : List (List Tally)) :
    size m = 2 * m.length + 2 * m.flatten.length +
      2 * m.flatten.flatten.length + 1 := by
  induction m with
  | nil => simp
  | cons r m ih =>
    have hflat : (r :: m).flatten = r ++ m.flatten := rfl
    have hflat2 : (r ++ m.flatten).flatten = r.flatten ++ m.flatten.flatten :=
      List.flatten_append
    simp only [size_cons, size_list_tally, ih, List.length_cons, hflat, hflat2,
      List.length_append]
    omega

/-- The `size` of an encoded minor, as the length of an explicit tally
built by `Easy` appends of rulers of the flattened components.  The
tally length is `size rows + size cols + size middle + 2 = size e`. -/
def sizeTallyEnc (e : Enc) : Tally :=
  ((ruler e.1.flatten ++ ruler e.1.flatten ++ ruler e.1 ++ ruler e.1 ++
      tally 1) ++
    (ruler e.2.1.flatten ++ ruler e.2.1.flatten ++ ruler e.2.1 ++
      ruler e.2.1 ++ tally 1) ++
    (ruler e.2.2 ++ ruler e.2.2 ++ ruler e.2.2.flatten ++
      ruler e.2.2.flatten ++ ruler e.2.2.flatten.flatten ++
      ruler e.2.2.flatten.flatten ++ tally 1)) ++
    tally 2

@[fun_prop]
theorem sizeTallyEnc_easy : Easy sizeTallyEnc := by
  unfold sizeTallyEnc
  fun_prop

theorem sizeTallyEnc_poly : Poly sizeTallyEnc := sizeTallyEnc_easy.poly

theorem sizeTallyEnc_length (e : Enc) :
    (sizeTallyEnc e).length = size e := by
  have hrows := size_list_tally e.1
  have hcols := size_list_tally e.2.1
  have hmid := size_mid e.2.2
  simp only [sizeTallyEnc, List.length_append, ruler_length, tally_length,
    size_prod]
  omega

/-! ## The cap tally from `(tally p, tally N)` -/

/-- The explicit cap `tally (50*(N+p+1)^3 + 2)`, as a fixed tally
polynomial in the two parameter tallies `(pTall, NTall)`, built from
`addTally`/`mulTally` (chapter 03 §3 tally arithmetic). -/
def capTally (q : Tally × Tally) : Tally :=
  addTally (mulTally (tally 50,
    mulTally (mulTally (addTally (addTally (q.2, q.1), tally 1),
        addTally (addTally (q.2, q.1), tally 1)),
      addTally (addTally (q.2, q.1), tally 1))), tally 2)

@[fun_prop]
theorem capTally_poly : Poly capTally := by
  unfold capTally
  fun_prop

theorem capTally_length (q : Tally × Tally) :
    (capTally q).length = 50 * (q.2.length + q.1.length + 1) ^ 3 + 2 := by
  simp only [capTally, addTally_length', mulTally_length', tally_length]
  ring

theorem capTally_tally_length (pp nn : ℕ) :
    (capTally (tally pp, tally nn)).length = 50 * (nn + pp + 1) ^ 3 + 2 := by
  rw [capTally_length]
  simp

/-! ## The guarded step -/

/-- The truncating safeguard around an abstract encoded `step`: the raw
successor if its size is at most the cap for `(pTall, NTall)`, else the
current state unchanged. -/
def stepWire (step : StepIn → Enc) (q : StepIn) : Enc :=
  bif OAI.Computability.IntegerMultiplication.Code.Iter.small
      (sizeTallyEnc (step q), capTally (q.1.1, q.1.2.1) ++ [()])
    then step q else q.2

/-- **The guarded step is `Poly`** whenever `step` is: the size test is
`Poly` (`Iter.small` of the `Poly` size tally of the successor and the
`Poly` cap tally), and the result is a `Poly.choose`. -/
theorem stepWire_poly {step : StepIn → Enc} (hstep : Poly step) :
    Poly (stepWire step) := by
  have hsize : Poly (fun q : StepIn => sizeTallyEnc (step q)) :=
    hstep.compose sizeTallyEnc_poly
  have hcap : Poly (fun q : StepIn =>
      capTally (q.1.1, q.1.2.1) ++ [()]) := by
    have hpair : Poly (fun q : StepIn => ((q.1.1, q.1.2.1) : Tally × Tally)) := by
      fun_prop
    have hc := hpair.compose capTally_poly
    have happ : Poly (fun q : StepIn =>
        capTally (q.1.1, q.1.2.1) ++ [()]) := by
      have hconst : Poly (fun _ : StepIn => ([()] : List Unit)) := by fun_prop
      exact hc.app hconst
    exact happ
  have htest : Poly (fun q : StepIn =>
      OAI.Computability.IntegerMultiplication.Code.Iter.small
        (sizeTallyEnc (step q), capTally (q.1.1, q.1.2.1) ++ [()])) :=
    (hsize.pair hcap).compose
      OAI.Computability.IntegerMultiplication.Code.Iter.small_easy.poly
  show Poly (fun q : StepIn =>
    bif OAI.Computability.IntegerMultiplication.Code.Iter.small
        (sizeTallyEnc (step q), capTally (q.1.1, q.1.2.1) ++ [()])
      then step q else q.2)
  exact htest.choose hstep (by fun_prop)

/-- **Size cap for the guarded step**: every output has size at most
`max (cap length) (size of the current state)`. -/
theorem stepWire_size_le {step : StepIn → Enc} (q : StepIn) :
    size (stepWire step q) ≤
      max (capTally (q.1.1, q.1.2.1)).length (size q.2) := by
  unfold stepWire
  cases h : OAI.Computability.IntegerMultiplication.Code.Iter.small
      (sizeTallyEnc (step q), capTally (q.1.1, q.1.2.1) ++ [()]) with
  | true =>
    simp only [h, Bool.cond_true]
    have hlt : (sizeTallyEnc (step q)).length <
        (capTally (q.1.1, q.1.2.1) ++ [()]).length := by
      unfold OAI.Computability.IntegerMultiplication.Code.Iter.small at h
      simpa using h
    rw [sizeTallyEnc_length] at hlt
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    exact (by omega : size (step q) ≤
      max (capTally (q.1.1, q.1.2.1)).length (size q.2))
  | false =>
    simp only [h, Bool.cond_false]
    exact Nat.le_max_right _ _

/-- The guard accepts exactly the successors within the cap. -/
theorem stepWire_eq_of_size_le {step : StepIn → Enc} {q : StepIn}
    (h : size (step q) ≤ (capTally (q.1.1, q.1.2.1)).length) :
    stepWire step q = step q := by
  unfold stepWire
  have hlt : OAI.Computability.IntegerMultiplication.Code.Iter.small
      (sizeTallyEnc (step q), capTally (q.1.1, q.1.2.1) ++ [()]) = true := by
    unfold OAI.Computability.IntegerMultiplication.Code.Iter.small
    rw [sizeTallyEnc_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact decide_eq_true_eq.mpr (by omega)
  simp only [hlt, Bool.cond_true]

/-- Iterating the guarded step keeps every state within
`max (cap length) (initial size)`. -/
theorem guarded_iterate_size_le {step : StepIn → Enc} (D : Data) :
    ∀ (n : ℕ) (cur : Enc),
      size ((fun c => stepWire step (D, c))^[n] cur) ≤
        max (capTally (D.1, D.2.1)).length (size cur) := by
  intro n
  induction n with
  | zero =>
    intro cur
    simp
  | succ n ih =>
    intro cur
    have h1 : size (stepWire step (D, cur)) ≤
        max (capTally (D.1, D.2.1)).length (size cur) :=
      stepWire_size_le (D, cur)
    have hstep : (fun c => stepWire step (D, c))^[n + 1] cur =
        stepWire step (D, (fun c => stepWire step (D, c))^[n] cur) := by
      exact Function.iterate_succ_apply' _ _ _
    have h2 := ih cur
    have h4 : size (stepWire step (D, (fun c => stepWire step (D, c))^[n] cur)) ≤
        max (capTally (D.1, D.2.1)).length
          (size ((fun c => stepWire step (D, c))^[n] cur)) :=
      stepWire_size_le (D, (fun c => stepWire step (D, c))^[n] cur)
    rw [hstep]
    exact h4.trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _, h2⟩)

/-! ## The bounded fold and the loop iterator -/

/-- One fold step for `Poly.fold_left`: keep the data, replace the state
by the guarded successor. -/
def stepAcc (step : StepIn → Enc) (x : (Data × Enc) × Unit) : Data × Enc :=
  (x.1.1, stepWire step x.1)

theorem stepAcc_poly {step : StepIn → Enc} (hstep : Poly step) :
    Poly (stepAcc step) := by
  have h1 : Poly (fun x : (Data × Enc) × Unit => x.1.1) := by fun_prop
  have hfst : Poly (fun x : (Data × Enc) × Unit => x.1) := by fun_prop
  have h2 : Poly (fun x : (Data × Enc) × Unit => stepWire step x.1) :=
    hfst.compose (stepWire_poly hstep)
  show Poly (fun x : (Data × Enc) × Unit => (x.1.1, stepWire step x.1))
  exact h1.pair h2

theorem foldl_stepAcc {step : StepIn → Enc} (l : List Unit) (D : Data)
    (cur : Enc) :
    l.foldl (fun x y => stepAcc step (x, y)) (D, cur) =
      (D, (fun c => stepWire step (D, c))^[l.length] cur) := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih _

/-- Every prefix fold iterate is bounded by a fixed polynomial
(`500 * (size + 1)^3`) in the input size: the cap is cubic in the
parameter tally lengths (chapter 04 §2 local price). -/
theorem fold_bound {step : StepIn → Enc}
    (s : List Unit × (Data × Enc)) (l : List Unit) (hl : l <+: s.1) :
    size (l.foldl (fun x y => stepAcc step (x, y)) s.2) ≤
      500 * (size s + 1) ^ 3 := by
  obtain ⟨l0, D, cur⟩ := s
  rw [foldl_stepAcc]
  set S := size (l0, (D, cur)) with hS
  have hD : size D ≤ S := by
    have h := size_pos cur
    simp only [size_prod] at hS ⊢
    omega
  have hcur : size cur ≤ S := by
    have h := size_pos D
    simp only [size_prod] at hS ⊢
    omega
  have hp_len : D.1.length ≤ S := by
    have e := size_tally D.1
    simp only [size_prod] at hS hD
    omega
  have hn_len : D.2.1.length ≤ S := by
    have e := size_tally D.2.1
    simp only [size_prod] at hS hD
    omega
  have hT : S + 1 ≤ (S + 1) ^ 3 := by
    calc S + 1 = (S + 1) ^ 1 := (pow_one _).symm
      _ ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hcap : (capTally (D.1, D.2.1)).length ≤ 400 * (S + 1) ^ 3 + 2 := by
    rw [capTally_length]
    have hsum : D.2.1.length + D.1.length + 1 ≤ 2 * (S + 1) := by omega
    have hpow : (D.2.1.length + D.1.length + 1) ^ 3 ≤ (2 * (S + 1)) ^ 3 :=
      Nat.pow_le_pow_left hsum 3
    have h2 : (2 * (S + 1)) ^ 3 = 8 * (S + 1) ^ 3 := by ring
    have hcap_eq : (capTally (D.1, D.2.1)).length =
        50 * (D.2.1.length + D.1.length + 1) ^ 3 + 2 := capTally_length _
    dsimp only []
    omega
  have hiter := guarded_iterate_size_le (step := step) D l.length cur
  have hiter_le : size ((fun c => stepWire step (D, c))^[l.length] cur) ≤
      400 * (S + 1) ^ 3 + 2 + S :=
    hiter.trans (Nat.max_le.mpr ⟨by omega, by omega⟩)
  have hsz : size (D, (fun c => stepWire step (D, c))^[l.length] cur) =
      size D + size ((fun c => stepWire step (D, c))^[l.length] cur) + 1 :=
    size_prod _
  rw [hsz]
  omega

/-- The `N`-fold guarded iteration from the empty encoding: the
iterator on `(tally p, tally N, M)`. -/
def loopWire (step : StepIn → Enc) (q : Data) : Enc :=
  (fun cur => stepWire step (q, cur))^[q.2.1.length] ([], [], [])

/-- **`loopWire` is `Poly`** whenever `step` is: a `Poly.fold_left` over
the `tally N` ruler with the cap of `fold_bound` bounding every prefix
iterate. -/
theorem loopWire_poly {step : StepIn → Enc} (hstep : Poly step) :
    Poly (loopWire step) := by
  have hfold : Poly (fun i : List Unit × (Data × Enc) =>
      i.1.foldl (fun x y => stepAcc step (x, y)) i.2) :=
    Poly.fold_left (stepAcc_poly hstep) 500 3 fold_bound
  have hprep : Poly (fun q : Data => (q.2.1, (q, (([], [], []) : Enc)))) := by
    fun_prop
  have hcomp : Poly (fun q : Data =>
      (q.2.1.foldl (fun x y => stepAcc step (x, y)) (q, (([], [], []) : Enc))).2) :=
    (hprep.compose hfold).sndCompose
  have heq : (fun q : Data =>
        (q.2.1.foldl (fun x y => stepAcc step (x, y))
          (q, (([], [], []) : Enc))).2) = loopWire step := by
    funext q
    rw [foldl_stepAcc]
    rfl
  exact heq ▸ hcomp

/-! ## Correctness on the valid loop trajectory -/

/-- The empty encoding is `([], [], [])`. -/
theorem encode_empty : encode (empty (Fin N) (ZMod p)) = (([], [], []) : Enc) := by
  simp [encode, empty]

/-- On each valid state the guard never fires: the guarded `t`-fold
iterate from the empty encoding is the encoding of the actual
`t`-th `loop` state, for `t ≤ N`. -/
theorem guarded_iterate_eq_encode_loop
    {step : StepIn → Enc}
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hcorrect : ∀ t : ℕ, t < N →
      step ((tally p, tally N, encodeMatZMod A),
          encode (loop A (List.finRange N) t).2) =
        encode (loop A (List.finRange N) (t + 1)).2) :
    ∀ t : ℕ, t ≤ N →
      (fun cur => stepWire step
          ((tally p, tally N, encodeMatZMod A), cur))^[t] (([], [], []) : Enc) =
        encode (loop A (List.finRange N) t).2 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [loop, encode_empty]
  | succ t ih =>
    intro ht
    have htN : t < N := by omega
    rw [Function.iterate_succ_apply']
    rw [ih (by omega)]
    have hstep_eq := hcorrect t htN
    have hcap : size (step ((tally p, tally N, encodeMatZMod A),
          encode (loop A (List.finRange N) t).2)) ≤
        (capTally (tally p, tally N)).length := by
      rw [hstep_eq, capTally_tally_length]
      have h := loop_encode_size_le A (List.finRange N) (t := t + 1) (by omega)
      omega
    rw [stepWire_eq_of_size_le hcap]
    exact hstep_eq

/-- **Main theorem**: for all varying `N`, `p` with `[Fact p.Prime]` and
every `A : Matrix (Fin N) (Fin N) (ZMod p)`, given an encoded `step` that
is `Poly` and correct on each valid loop state, the iterator
`loopWire step` is `Poly` on `(tally p, tally N, M)` and returns
`encode (loop A (List.finRange N) N).2` at
`M = GetWire28.encodeMatZMod A`. -/
theorem loopWire_poly_and_encode_loop
    {step : StepIn → Enc} (hstep : Poly step)
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hcorrect : ∀ t : ℕ, t < N →
      step ((tally p, tally N, encodeMatZMod A),
          encode (loop A (List.finRange N) t).2) =
        encode (loop A (List.finRange N) (t + 1)).2) :
    Poly (loopWire step) ∧
      loopWire step (tally p, tally N, encodeMatZMod A) =
        encode (loop A (List.finRange N) N).2 := by
  refine ⟨loopWire_poly hstep, ?_⟩
  unfold loopWire
  simp only [tally_length]
  exact guarded_iterate_eq_encode_loop A hcorrect N le_rfl

#print axioms stepWire_poly
#print axioms stepWire_size_le
#print axioms loopWire_poly
#print axioms loopWire_poly_and_encode_loop

end AdaptiveTape.StrokeMinor.LoopWire30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

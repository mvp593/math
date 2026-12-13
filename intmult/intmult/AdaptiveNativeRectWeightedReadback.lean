/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectClock
import Mathlib.Algebra.CharP.LinearMaps

/-!
# Guarded weighted predictor on the rectangular stage bank

Starting from `RectStageInput.run_packet` in `AdaptiveNativeRectClock`
(the semantically identified rectangular stage slice: production
`packetFlat`, consecutive `bankStrips`, `rectTemplate` with real stage
coefficients `a, c, q, L, V`), this module proves same-command exact
integer readback of the guarded weighted rectangular predictor cycle
that `run_packet` already executes.

The rectangular weighted recurrence is the generalization of the square
producer `AdaptiveSignedClockProducer.signedClockTick` already present
as `PackedSignedClock.Rect.rectTick` / `rectProduce` /
`produce_full_cycle_read` (grade `g.shifts`, left selector over
`ZMod shifts`, right selector over `ZMod clocks`, phase `q ^ i.val` by
the unchanged left selector), executed on tape by
`rectLiveCycle`/`rectCompactReadback` with the `GenFits`/`RectStepFits`
guards.  What was missing was (i) the identification of the initial
rectangular bank of the *staged* source
`rectWithNativeRows (RectStageInput.rectTemplate i) (RectStageInput.bankStrips i)` with the production
cells, (ii) discharge of the magnitude guards (`GenFits`, per-step
`RectStepFits`) for the production widths `rectWidths i` and the real
coefficient stream, and (iii) transport of the padded
`rectCompactReadback_full_cycle` value through `trimFlat` to the exact
unpadded output index of `rectFlatSourceReadback`, i.e. the output of
the very command `run_packet` runs.

Residual named hypotheses, exactly: the cyclotomic side conditions of
`rectCompactReadback_full_cycle` — `cycle : h * p ^ e = shifts`,
`ExpChar _ p`, root `q ^ h = 1` and primitivity of `(1 - q ^ i)` in
`R` — are carried as hypotheses; no claim about the production
coefficient stream satisfying them is made here.  The fourth
former side condition `hdvd : clocks ∣ shifts` is *removed*: it is
false for general production coefficient streams (see the
production-premises note below) and was used only to rewrite the
initial right read at the reached selector
`x.j - (shifts : ZMod clocks)` back to `x`.  The exact corrected
statement keeps the stopped right product `cyclicProduct v shifts
x.j` applied to the initial staged bank value at the wrapped
coordinate `{ x with j := x.j - (shifts : ZMod clocks) }`.
Price:
`run_packet`/`rectFlatSource_bounded` are `BoundedTask` with explicit
time/room functions and the entry/trim passes are `Poly`; no sharp
uniform price is claimed.
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec AdaptiveTape.InterchangePivotHeader

noncomputable section

/-! ## Generic flat-index helpers -/

private theorem flatten_uniform_length {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rw [hx, ih', Nat.add_comm]

private theorem flatten_uniform_getElem {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) (pre k : ℕ)
    (hpre : pre < xs.length) (hk : k < w) :
    xs.flatten[pre * w + k]'(by
      rw [flatten_uniform_length xs w h]
      have h1 : pre * w + k < (pre + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * w ≤ xs.length * w :=
        Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre)
      omega) =
      (xs[pre]'hpre)[k]'(by rw [h _ (List.getElem_mem hpre)]; exact hk) := by
  induction xs generalizing pre with
  | nil => simp at hpre
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have hunif : ∀ y ∈ xs, y.length = w :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    cases pre with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hx]; exact hk)]
    | succ pre =>
      have hpre' : pre < xs.length := by
        simpa using hpre
      have hidx : (pre + 1) * w + k = w + (pre * w + k) := by ring
      have hsplit : ((pre + 1) * w + k) =
          (x ++ xs.flatten).length - xs.flatten.length + (pre * w + k) := by
        simp only [List.length_append, hx]
        omega
      -- Transport through getElem? to avoid dependent motive issues.
      have hlt : pre * w + k < xs.flatten.length := by
        rw [flatten_uniform_length xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hq : ((x ++ xs.flatten)[(pre + 1) * w + k]? ) =
          xs.flatten[pre * w + k]? := by
        have e2 : (pre + 1) * w + k = x.length + (pre * w + k) := by rw [hx]; ring
        rw [e2]
        have hrr : ∀ (as bs : List A) (i : ℕ), as.length ≤ i →
            (as ++ bs)[i]? = bs[i - as.length]? := fun as bs i hi =>
          List.getElem?_append_right hi
        rw [hrr x xs.flatten (x.length + (pre * w + k)) (Nat.le_add_right _ _)]
        simp
      have hmem : (pre + 1) * w + k < (x ++ xs.flatten).length := by
        simp only [List.length_append, hx]
        rw [flatten_uniform_length xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hget : (x ++ xs.flatten)[pre * w + w + k]'(by
            have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
            rw [e3]; exact hmem) =
          xs.flatten[pre * w + k]'hlt := by
        have h1 : (x ++ xs.flatten)[pre * w + w + k]? = xs.flatten[pre * w + k]? := by
          have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
          rw [e3]; exact hq
        have h2 : (x ++ xs.flatten)[pre * w + w + k]'(
            by have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
               rw [e3]; exact hmem) = xs.flatten[pre * w + k]'hlt := by
          have e4 := List.getElem?_eq_getElem (l := x ++ xs.flatten)
            (i := pre * w + w + k) (by
              have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
              rw [e3]; exact hmem)
          rw [e4, List.getElem?_eq_getElem hlt] at h1
          exact Option.some.inj h1
        exact h2
      simp only [Nat.succ_mul, List.flatten_cons, List.getElem_cons_succ]
      rw [hget]
      exact ih hunif pre hpre'

private theorem cutUniform_shape {A : Type} (xs : List A) (n w : ℕ)
    (h : xs.length = n * w) :
    let rows := cutUniform (tally n, tally w, xs)
    rows.length = n ∧ (∀ r ∈ rows, r.length = w) ∧ rows.flatten = xs := by
  induction n generalizing xs with
  | zero => simp [cutUniform, fill_eq, Piecework.segment, List.length_eq_zero_iff.mp (by simpa using h)]
  | succ n ih =>
    have rem : (xs.drop w).length = n * w := by simp [h, Nat.succ_mul]
    have take : (xs.take w).length = w := by simp [h, Nat.succ_mul]
    have sub := ih _ rem
    simp only [cutUniform, fill_eq, tally_length, List.replicate_succ,
      Piecework.segment, cutLists] at sub ⊢
    rcases sub with ⟨len, uniform, flat⟩
    simpa [take, len, flat, List.take_append_drop] using uniform

/-! ## The staged rectangular source and its initial bank -/

/-- The staged rectangular source of a production stage: the template
with `bankStrips` installed.  This is the source `run_packet` outputs. -/
def rectStageSource {cutoff parameter : ℕ} (i : RectStageInput cutoff parameter) :
    RectFlatSource :=
  rectWithNativeRows (RectStageInput.rectTemplate i) (RectStageInput.bankStrips i)
    (RectStageInput.bankStrips_length i)
    (fun row hr => by
      exact RectStageInput.bankStrips_row_length i row hr)

theorem rectStageSource_strips {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    (rectStageSource i).strips =
      liftRows ((RectStageInput.rectWidths i).2, RectStageInput.bankStrips i) := rfl

/-- Live-cell readback of the rectangular source bank: at a coordinate
whose fragment index is live (`frag < width`), the padded bank contains
exactly the corresponding strip cell. -/
theorem rectSourceBank_read_live (p : RectFlatSource)
    (x : PackedSignedClock.Rect.Coord p.g)
    (hpresent : x.batch.val * (p.g.labels * p.g.stride) +
      x.label.val * p.g.stride + (x.i.val * p.g.clocks + x.j.val) < p.g.width) :
    (rectSourceBank p).read p.g (x.addr p.g) =
      (p.strips[x.pre.val]'(by rw [p.stripCount]; exact x.pre.isLt))[(x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val]'(by
          rw [p.stripWidth _ (List.getElem_mem _)]
          by_cases hs : p.g.suffix = 0
          · have ht := x.tail.isLt; simp [hs] at ht
          · have h2 : ((x.batch.val * (p.g.labels * p.g.stride) +
              x.label.val * p.g.stride +
              (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val) <
              p.g.width * p.g.suffix := by
              have ht := x.tail.isLt
              nlinarith [hpresent, ht,
                Nat.mul_le_mul_right p.g.suffix hpresent]
            exact h2) := by
  have haddr : (x.addr p.g).val =
      x.pre.val * rectPaddedStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val) := by
    simp only [PackedSignedClock.Rect.Coord.addr, fragmentAddress,
      rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.paddedWidth]
    ring
  have hlen : (rectSourcePadded p).flatten.length = p.g.cells := by
    rw [flatten_uniform_length _ _ (rectSourcePadded_width p),
      rectSourcePadded, List.length_map, p.stripCount]
    simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
      PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc]
  have hbank : (rectSourceBank p).read p.g (x.addr p.g) =
      (rectSourcePadded p).flatten[(x.addr p.g).val]'(hlen.symm ▸ x.addr.isLt) := by
    simp [PackedSignedClock.Rect.Bank.read, rectSourceBank]
  rw [hbank]
  have haddr' : (rectSourcePadded p).flatten[(x.addr p.g).val]'(by rw [hlen]; exact x.addr.isLt) =
      (rectSourcePadded p).flatten[x.pre.val * rectPaddedStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]'(by
        rw [hlen]
        have h1 := haddr
        rw [← h1]
        exact x.addr.isLt) := by
    have e5 : (rectSourcePadded p).flatten[(x.addr p.g).val]? =
        (rectSourcePadded p).flatten[x.pre.val * rectPaddedStripWidth p.g +
          ((x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]? := by
      rw [haddr]
    have h6 := List.getElem?_eq_getElem (l := (rectSourcePadded p).flatten)
      (i := (x.addr p.g).val) (by rw [hlen]; exact x.addr.isLt)
    have h7 := List.getElem?_eq_getElem (l := (rectSourcePadded p).flatten)
      (i := x.pre.val * rectPaddedStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)) (by
        rw [hlen, ← haddr]; exact x.addr.isLt)
    rw [h6, h7] at e5
    exact Option.some.inj e5
  rw [haddr']
  have hflat := flatten_uniform_getElem (rectSourcePadded p)
    (rectPaddedStripWidth p.g) (rectSourcePadded_width p) x.pre.val
    ((x.batch.val * (p.g.labels * p.g.stride) +
      x.label.val * p.g.stride +
      (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)
    (by simp [rectSourcePadded, p.stripCount])
    (by
      have hrow : x.i.val * p.g.clocks + x.j.val < p.g.stride := by
        have hi := ZMod.val_lt x.i
        have hj := ZMod.val_lt x.j
        have hs := Nat.pos_of_ne_zero (NeZero.ne p.g.clocks)
        unfold PackedSignedClock.Rect.Geometry.stride at *
        have h1 := Nat.mul_le_mul_right p.g.clocks (show x.i.val + 1 ≤ p.g.shifts from hi)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) < p.g.paddedWidth := by
        have hb := x.batch.isLt
        have hl := x.label.isLt
        have ha := Nat.mul_le_mul_right (p.g.labels * p.g.stride)
          (show x.batch.val + 1 ≤ p.g.batches from hb)
        have hb2 := Nat.mul_le_mul_right p.g.stride
          (show x.label.val + 1 ≤ p.g.labels from hl)
        rw [Nat.add_mul, Nat.one_mul] at ha hb2
        unfold PackedSignedClock.Rect.Geometry.paddedWidth
        omega
      have h2 := x.tail.isLt
      simp only [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.paddedWidth] at *
      nlinarith [h1, h2, Nat.mul_le_mul_right p.g.suffix h1])
  rw [hflat]
  simp only [rectSourcePadded, List.getElem_map]
  rw [List.getElem_append_left]

/-! ## Magnitude guards for the staged rectangular source -/

open private cell_headroom signed_abs from AdaptiveSignedClockFlatEntry

/-- A rectangular tick cell computes by `compute` on `rectAtCell`. -/
private theorem rectLiveBankTick_compute
    (g : PackedSignedClock.Rect.Geometry) [NeZero g.shifts] [NeZero g.clocks]
    (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (input : PackedSignedClock.Rect.Bank g Signed) (k : Fin g.cells) :
    (rectLiveBankTick g controls input).read g k =
      compute (rectAtCell g input (generate ∘ controls)
        (PackedSignedClock.Rect.decode g k)) := by
  rw [rectLiveBankTick, PackedSignedClock.Rect.read_emit]
  simp only [rectLiveTick, rect_generated_rawClockWire, tick, List.getElem_map,
    rect_cells_wire, List.getElem_ofFn]

/-- Trajectory-independent accumulator budget for the rectangular live
cycle (rectangular analog of `stepFits_of_headroom`). -/
theorem rectStepFits_of_headroom
    (g : PackedSignedClock.Rect.Geometry) [NeZero g.shifts] [NeZero g.clocks]
    (controls : PackedSignedClock.Rect.Coord g → RawHeader)
    (initial : PackedSignedClock.Rect.Bank g Signed) (w : Tally) (M B d : ℕ)
    (width : ∀ x, (controls x).1 = w)
    (weights : ∀ x, value (generate (controls x)).2.1.2 ≤ B ∧
      value (generate (controls x)).2.2.2 ≤ B)
    (src : ∀ k, value (initial.read g k).2 ≤ M)
    (pos : 1 ≤ B) (room : M * (2 * B) ^ d < 2 ^ w.length) :
    ∀ n < d, RectStepFits g controls
      (rectLiveCycle g controls initial n) := by
  have localBound (input : PackedSignedClock.Rect.Bank g Signed)
      (x : PackedSignedClock.Rect.Coord g) (m : ℕ)
      (hm : ∀ k, value (input.read g k).2 ≤ m) :
      let p := rectAtCell g input (generate ∘ controls) x
      value p.2.1.2 * value p.1.2.1.2 + value p.2.2.2 * value p.1.2.2.2 ≤
        m * (2 * B) := by
    have h := Nat.add_le_add
      (Nat.mul_le_mul (hm ({x with i := x.i - 1}.addr g)) (weights x).1)
      (Nat.mul_le_mul (hm ({x with j := x.j - 1}.addr g)) (weights x).2)
    exact h.trans_eq (by ring)
  have cap (n : ℕ) (hn : n + 1 ≤ d) :
      M * (2 * B) ^ n * (2 * B) < 2 ^ w.length := by
    rw [Nat.mul_assoc, ← pow_succ]
    exact (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_right (by omega) hn)).trans_lt room
  have fits (n : ℕ) (hn : n + 1 ≤ d)
      (ind : ∀ k, value ((rectLiveCycle g controls initial n).read g k).2 ≤
        M * (2 * B) ^ n)
      (x : PackedSignedClock.Rect.Coord g) := by
    have le := localBound _ x _ ind
    have out := le.trans_lt (cap n hn)
    apply cell_headroom (rectAtCell g (rectLiveCycle g controls initial n)
      (generate ∘ controls) x)
    simpa only [rectAtCell, Function.comp_apply, generate, width] using out
  have inv (n : ℕ) (hn : n ≤ d) : ∀ k,
      value ((rectLiveCycle g controls initial n).read g k).2 ≤
        M * (2 * B) ^ n := by
    induction n with
    | zero => intro k; show value (initial.read g k).2 ≤ M * (2 * B) ^ 0; simpa using src k
    | succ n ih =>
      intro k
      rw [rectLiveCycle, rectLiveBankTick_compute, pow_succ, ← Nat.mul_assoc]
      exact (fits n hn (ih (by omega)) (PackedSignedClock.Rect.decode g k)).2.2.trans
        (localBound _ _ _ (ih (by omega)))
  intro n hn x
  exact ⟨(fits n hn (inv n hn.le) x).1, (fits n hn (inv n hn.le) x).2.1⟩

set_option maxHeartbeats 800000

/-- The production widths of a stage give the headroom needed by every
live tick: all five magnitude widths are covered by the native envelope
of the real coefficient stream, and `nativeWidth_headroom` bounds the
generated weights and the accumulated payload at grade `shifts`. -/
theorem rectStageSource_fits {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    let p := rectStageSource i
    let k := nativeEnvelope (i.coefficients.1 :: i.coefficients.2.1 ::
      i.coefficients.2.2.1 :: (i.coefficients.2.2.2.1 ++
        i.coefficients.2.2.2.2))
    (∀ x, GenFits (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V x)) ∧
    (∀ n < p.g.shifts, RectStepFits p.g
      (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
      (rectLiveCycle p.g (rectControl p.g p.width p.coeffWidth p.a p.c p.q p.L p.V)
        (rectSourceBank p) n)) := by
  intro p k
  have hwm : (p.coeffWidth, p.width) =
      nativeWidth (tally p.g.shifts, k) := rfl
  have ha : p.a = i.coefficients.1 := rfl
  have hc : p.c = i.coefficients.2.1 := rfl
  have hq : p.q = i.coefficients.2.2.1 := rfl
  have hmag : p.a.2.length ≤ k.length ∧ p.c.2.length ≤ k.length ∧
      p.q.2.length ≤ k.length ∧
      (∀ j, (p.L j).2.length ≤ k.length) ∧
      (∀ j, (p.V j).2.length ≤ k.length) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ha]; exact nativeEnvelope_covers _ _ (by simp)
    · rw [hc]; exact nativeEnvelope_covers _ _ (by simp)
    · rw [hq]; exact nativeEnvelope_covers _ _ (by simp)
    · intro j
      have hj : j.val < i.coefficients.2.2.2.1.length := ZMod.val_lt j
      have hm : i.coefficients.2.2.2.1[j.val] ∈
          i.coefficients.2.2.2.1 := List.getElem_mem hj
      have hget : RectStageInput.rectLeft i j =
          i.coefficients.2.2.2.1[j.val]'hj := by
        unfold RectStageInput.rectLeft
        exact List.getD_eq_getElem _ _ hj
      show (RectStageInput.rectLeft i j).2.length ≤ k.length
      rw [hget]
      apply nativeEnvelope_covers
      simp [hm]
    · intro j
      have hj : j.val < i.coefficients.2.2.2.2.length := ZMod.val_lt j
      have hm : i.coefficients.2.2.2.2[j.val] ∈
          i.coefficients.2.2.2.2 := List.getElem_mem hj
      have hget : RectStageInput.rectRight i j =
          i.coefficients.2.2.2.2[j.val]'hj := by
        unfold RectStageInput.rectRight
        exact List.getD_eq_getElem _ _ hj
      show (RectStageInput.rectRight i j).2.length ≤ k.length
      rw [hget]
      apply nativeEnvelope_covers
      simp [hm]
  have hB : 2 ^ k.length ≤ 2 ^ k.length := le_rfl
  have mag : ∀ s : Signed, s.2.length ≤ k.length → value s.2 ≤ 2 ^ k.length :=
    fun s hs => ((value_lt s.2).trans_le
      (Nat.pow_le_pow_right (by decide) hs)).le
  have hcw : p.coeffWidth = (nativeWidth (tally p.g.shifts, k)).1 :=
    congrArg Prod.fst hwm
  have hpw : p.width = (nativeWidth (tally p.g.shifts, k)).2 :=
    congrArg Prod.snd hwm
  have coeff : (2 ^ k.length) ^ (p.g.shifts + 2) < 2 ^ p.coeffWidth.length := by
    have h := (nativeWidth_headroom (tally p.g.shifts) k).1
    rw [hcw]
    simpa only [tally_length] using h
  have payload : 1 * (2 * (2 ^ k.length) ^ (p.g.shifts + 2)) ^ p.g.shifts <
      2 ^ p.width.length := by
    have h := (nativeWidth_headroom (tally p.g.shifts) k).2
    rw [hpw]
    simpa only [tally_length, Nat.one_mul] using h
  have hposw : 0 < p.width.length := by
    rw [hpw]
    have h := (nativeWidth_lengths (tally p.g.shifts) k).2
    omega
  have gen : ∀ x, GenFits (rectControl p.g p.width p.coeffWidth p.a p.c p.q
      p.L p.V x) := by
    intro x
    have left : value p.a.2 * value (p.L (x.i - 1)).2 ≤
        (2 ^ k.length) ^ (p.g.shifts + 2) := by
      have h := Nat.mul_le_mul (mag p.a hmag.1) (mag (p.L (x.i - 1)) (hmag.2.2.2.1 _))
      exact h.trans ((by rw [pow_two] :
        (2 ^ k.length) * (2 ^ k.length) = (2 ^ k.length) ^ 2).le.trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega)))
    have right : value p.c.2 * value (p.V (x.j - 1)).2 * (2 ^ k.length) ^ x.i.val ≤
        (2 ^ k.length) ^ (p.g.shifts + 2) := by
      have h := Nat.mul_le_mul (mag p.c hmag.2.1) (mag (p.V (x.j - 1)) (hmag.2.2.2.2 _))
      have exp : x.i.val ≤ p.g.shifts := (ZMod.val_lt x.i).le
      calc value p.c.2 * value (p.V (x.j - 1)).2 * (2 ^ k.length) ^ x.i.val
          ≤ (2 ^ k.length) ^ 2 * (2 ^ k.length) ^ p.g.shifts := by
            rw [pow_two]
            exact Nat.mul_le_mul h (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) exp)
        _ = _ := by rw [← pow_add, Nat.add_comm]
    apply genFits_of_headroom _ _ (Nat.one_le_pow _ _ (by decide))
      (mag _ hmag.2.2.1)
    · simpa only [rectControl, leftArgs] using left.trans_lt coeff
    · simpa only [rectControl, rightArgs, List.length_replicate] using
        right.trans_lt coeff
  refine ⟨gen, ?_⟩
  apply rectStepFits_of_headroom p.g _ (rectSourceBank p) p.width 1
    ((2 ^ k.length) ^ (p.g.shifts + 2)) p.g.shifts (fun _ => rfl) ?_ ?_
    (Nat.one_le_pow _ _ (Nat.pow_pos (by decide))) payload
  · intro x
    have hv := generate_value _ (gen x)
    constructor
    · rw [← signed_abs, hv.1, Int.natAbs_mul, signed_abs, signed_abs]
      have h := Nat.mul_le_mul (mag p.a hmag.1) (mag (p.L (x.i - 1)) (hmag.2.2.2.1 _))
      exact h.trans ((by rw [pow_two] :
        (2 ^ k.length) * (2 ^ k.length) = (2 ^ k.length) ^ 2).le.trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega)))
    · rw [← signed_abs, hv.2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
        signed_abs, signed_abs, signed_abs]
      simp only [rectControl, rightArgs, List.length_replicate]
      have h := Nat.mul_le_mul (Nat.mul_le_mul (mag p.c hmag.2.1)
        (mag (p.V (x.j - 1)) (hmag.2.2.2.2 _))) (Nat.pow_le_pow_left (mag p.q hmag.2.2.1) x.i.val)
      exact h.trans (by
        have h2 : (2 ^ k.length) ^ 2 * (2 ^ k.length) ^ x.i.val ≤
            (2 ^ k.length) ^ (p.g.shifts + 2) := by
          have exp : x.i.val ≤ p.g.shifts := (ZMod.val_lt x.i).le
          calc (2 ^ k.length) ^ 2 * (2 ^ k.length) ^ x.i.val
              ≤ (2 ^ k.length) ^ 2 * (2 ^ k.length) ^ p.g.shifts :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) exp)
            _ = _ := by rw [← pow_add, Nat.add_comm]
        have h3 : (2 ^ k.length) * (2 ^ k.length) * (2 ^ k.length) ^ x.i.val =
            (2 ^ k.length) ^ 2 * (2 ^ k.length) ^ x.i.val := by rw [pow_two]
        exact h3 ▸ h2)
  · intro kk
    have hlen : (rectSourcePadded p).flatten.length = p.g.cells := by
      rw [flatten_uniform_length _ _ (rectSourcePadded_width p),
        rectSourcePadded, List.length_map, p.stripCount]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc]
    have hk : kk.val < (rectSourcePadded p).flatten.length :=
      hlen.symm ▸ kk.isLt
    have mem : (rectSourcePadded p).flatten[kk.val] ∈
        (rectSourcePadded p).flatten := List.getElem_mem hk
    obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp mem
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    have hread : (rectSourceBank p).read p.g kk =
        (rectSourcePadded p).flatten[kk.val]'hk := by
      simp [PackedSignedClock.Rect.Bank.read, rectSourceBank]
    rw [hread]
    rcases List.mem_append.mp hm with h | h
    · have hy2 : ys ∈ liftRows (p.width, RectStageInput.bankStrips i) := hy
      rw [liftRows_eq] at hy2
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hy2
      obtain ⟨t, _, ht⟩ := List.mem_map.mp h
      rw [← ht, liftBit_value _ _ hposw]
      cases nativeBit t <;> decide
    · simp only [rectSourcePad, fill_eq, List.mem_replicate] at h
      rw [h.2, (flatZero_exact p.width).2]
      exact Nat.zero_le _

/-! ## Trim transport: padded readback index to unpadded output index -/

/-- The padded rectangular readback has `cells` entries. -/
theorem rectCompactReadback_length (p : RectFlatSource) :
    (rectCompactReadback (rectSourceCycle p)).length = p.g.cells := by
  unfold rectCompactReadback rectCompactFinal rectCycleState rectRawClockWire
  simp only [rect_flat_serialize, List.length_ofFn]
  rfl

/-- The unpadded rectangular readback has exactly the live strip cells. -/
theorem rectFlatSourceReadback_length (p : RectFlatSource) :
    (rectFlatSourceReadback p).length =
      p.g.prefixes * rectLiveStripWidth p.g := by
  have hshape := cutUniform_shape (rectCompactReadback (rectSourceCycle p))
    p.g.prefixes (rectPaddedStripWidth p.g) (by
      rw [rectCompactReadback_length]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc])
  obtain ⟨hlen, hwidth, hflat⟩ := hshape
  have htrim : rectFlatSourceReadback p =
      ((cutUniform (tally p.g.prefixes, tally (rectPaddedStripWidth p.g),
        rectCompactReadback (rectSourceCycle p))).map
        (List.take (rectLiveStripWidth p.g))).flatten := by
    unfold rectFlatSourceReadback rectTrimHeader
    have h := trimFlat_exact
      (cutUniform (tally p.g.prefixes, tally (rectPaddedStripWidth p.g),
        rectCompactReadback (rectSourceCycle p)))
      p.g.prefixes (rectLiveStripWidth p.g) (rectPaddedStripWidth p.g) hlen hwidth
    rw [hflat] at h
    exact h
  rw [htrim]
  rw [flatten_uniform_length _ (rectLiveStripWidth p.g) (by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [List.length_take, hwidth z hz]
    have hle : rectLiveStripWidth p.g ≤ rectPaddedStripWidth p.g :=
      Nat.mul_le_mul_right p.g.suffix p.g.cover
    rw [Nat.min_eq_left hle])]
  rw [List.length_map, hlen]

/-- Same-command exact readback transport: the trimmed output cell at
the live index `pre * liveWidth + frag * suffix + tail` equals the
padded readback cell at `x.addr p.g`. -/
theorem rectFlatSourceReadback_getElem (p : RectFlatSource)
    (x : PackedSignedClock.Rect.Coord p.g)
    (hpresent : x.batch.val * (p.g.labels * p.g.stride) +
      x.label.val * p.g.stride + (x.i.val * p.g.clocks + x.j.val) < p.g.width) :
    ∃ h : x.pre.val * rectLiveStripWidth p.g +
        (x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
        (rectFlatSourceReadback p).length,
      (rectFlatSourceReadback p)[x.pre.val * rectLiveStripWidth p.g +
        (x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val]'h =
      (rectCompactReadback (rectSourceCycle p))[(x.addr p.g).val]'(by
        rw [rectCompactReadback_length]; exact x.addr.isLt) := by
  have hshape := cutUniform_shape (rectCompactReadback (rectSourceCycle p))
    p.g.prefixes (rectPaddedStripWidth p.g) (by
      rw [rectCompactReadback_length]
      simp [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.cells,
        PackedSignedClock.Rect.Geometry.paddedWidth, Nat.mul_assoc])
  obtain ⟨hlen, hwidth, hflat⟩ := hshape
  set rows := cutUniform (tally p.g.prefixes, tally (rectPaddedStripWidth p.g),
    rectCompactReadback (rectSourceCycle p)) with hrows
  have htrim : rectFlatSourceReadback p =
      (rows.map (List.take (rectLiveStripWidth p.g))).flatten := by
    unfold rectFlatSourceReadback rectTrimHeader
    have h := trimFlat_exact rows p.g.prefixes (rectLiveStripWidth p.g)
      (rectPaddedStripWidth p.g) hlen hwidth
    rw [hflat] at h
    exact h
  have hle : rectLiveStripWidth p.g ≤ rectPaddedStripWidth p.g :=
    Nat.mul_le_mul_right p.g.suffix p.g.cover
  have htake_width : ∀ y ∈ rows.map (List.take (rectLiveStripWidth p.g)),
      y.length = rectLiveStripWidth p.g := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [List.length_take, hwidth z hz, Nat.min_eq_left hle]
  have hpre : x.pre.val < rows.length := by rw [hlen]; exact x.pre.isLt
  have hfrag_lt : (x.batch.val * (p.g.labels * p.g.stride) +
        x.label.val * p.g.stride +
        (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
      rectLiveStripWidth p.g := by
    have ht := x.tail.isLt
    simp only [rectLiveStripWidth]
    by_cases hs : p.g.suffix = 0
    · have := x.tail.isLt; simp [hs] at this
    · nlinarith [hpresent, ht, Nat.mul_le_mul_right p.g.suffix hpresent]
  refine ⟨?_, ?_⟩
  · rw [rectFlatSourceReadback_length]
    have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
        x.label.val * p.g.stride +
        (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
        rectLiveStripWidth p.g := hfrag_lt
    have h2 : (x.pre.val + 1) * rectLiveStripWidth p.g ≤
        p.g.prefixes * rectLiveStripWidth p.g :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x.pre.isLt)
    nlinarith [h1, h2]
  have hgoal : (rectFlatSourceReadback p)[x.pre.val * rectLiveStripWidth p.g +
        (x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val]'(by
        rw [htrim, flatten_uniform_length _ _ htake_width]
        simp only [List.length_map, hlen]
        have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
            rectLiveStripWidth p.g := hfrag_lt
        have h2 : (x.pre.val + 1) * rectLiveStripWidth p.g ≤
            p.g.prefixes * rectLiveStripWidth p.g :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x.pre.isLt)
        nlinarith [h1, h2]) =
      ((rows.map (List.take (rectLiveStripWidth p.g))).flatten)[
        x.pre.val * rectLiveStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]'(by
        rw [flatten_uniform_length _ _ htake_width]
        simp only [List.length_map, hlen]
        have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
            rectLiveStripWidth p.g := hfrag_lt
        have h2 : (x.pre.val + 1) * rectLiveStripWidth p.g ≤
            p.g.prefixes * rectLiveStripWidth p.g :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x.pre.isLt)
        nlinarith [h1, h2]) := by
    simp only [htrim, Nat.add_assoc]
  rw [hgoal]
  have haddr : (x.addr p.g).val =
      x.pre.val * rectPaddedStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val) := by
    simp only [PackedSignedClock.Rect.Coord.addr, fragmentAddress,
      rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.paddedWidth]
    ring
  have hleft := flatten_uniform_getElem (rows.map (List.take (rectLiveStripWidth p.g)))
    (rectLiveStripWidth p.g) htake_width x.pre.val
    ((x.batch.val * (p.g.labels * p.g.stride) +
      x.label.val * p.g.stride +
      (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)
    (by simp [hlen]) hfrag_lt
  have hright := flatten_uniform_getElem rows (rectPaddedStripWidth p.g) hwidth
    x.pre.val
    ((x.batch.val * (p.g.labels * p.g.stride) +
      x.label.val * p.g.stride +
      (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)
    hpre (by
      have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) < p.g.paddedWidth := by
        have hrow : x.i.val * p.g.clocks + x.j.val < p.g.stride := by
          have hi := ZMod.val_lt x.i
          have hj := ZMod.val_lt x.j
          have h1 := Nat.mul_le_mul_right p.g.clocks
            (show x.i.val + 1 ≤ p.g.shifts from hi)
          rw [Nat.add_mul, Nat.one_mul] at h1
          unfold PackedSignedClock.Rect.Geometry.stride at *
          omega
        have hb := x.batch.isLt
        have hl := x.label.isLt
        have ha := Nat.mul_le_mul_right (p.g.labels * p.g.stride)
          (show x.batch.val + 1 ≤ p.g.batches from hb)
        have hb2 := Nat.mul_le_mul_right p.g.stride
          (show x.label.val + 1 ≤ p.g.labels from hl)
        rw [Nat.add_mul, Nat.one_mul] at ha hb2
        unfold PackedSignedClock.Rect.Geometry.paddedWidth
        omega
      have ht := x.tail.isLt
      simp only [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.paddedWidth] at *
      nlinarith [h1, ht, Nat.mul_le_mul_right p.g.suffix h1])
  have hidx : ((rows.map (List.take (rectLiveStripWidth p.g))).flatten)[
        x.pre.val * rectLiveStripWidth p.g +
        ((x.batch.val * (p.g.labels * p.g.stride) +
          x.label.val * p.g.stride +
          (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]'(by
        rw [flatten_uniform_length _ _ htake_width]
        have h1 : x.pre.val * rectLiveStripWidth p.g +
            ((x.batch.val * (p.g.labels * p.g.stride) +
              x.label.val * p.g.stride +
              (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val) <
            (x.pre.val + 1) * rectLiveStripWidth p.g := by
          have h := hfrag_lt
          have e : (x.pre.val + 1) * rectLiveStripWidth p.g =
              x.pre.val * rectLiveStripWidth p.g + rectLiveStripWidth p.g := by ring
          rw [e]
          omega
        have h2 : (x.pre.val + 1) * rectLiveStripWidth p.g ≤
            (rows.map (List.take (rectLiveStripWidth p.g))).length *
              rectLiveStripWidth p.g := by
          simp only [List.length_map, hlen]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x.pre.isLt)
        omega) =
      (rectCompactReadback (rectSourceCycle p))[(x.addr p.g).val]'(by
        rw [rectCompactReadback_length]; exact x.addr.isLt) := by
    rw [hleft]
    simp only [List.getElem_map, List.getElem_take]
    rw [← hright]
    have h5 : rows.flatten[x.pre.val * rectPaddedStripWidth p.g +
          ((x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]'(by
        rw [flatten_uniform_length _ _ hwidth]
        have hrow : x.i.val * p.g.clocks + x.j.val < p.g.stride := by
          have hi := ZMod.val_lt x.i
          have hj := ZMod.val_lt x.j
          have h1 := Nat.mul_le_mul_right p.g.clocks
            (show x.i.val + 1 ≤ p.g.shifts from hi)
          rw [Nat.add_mul, Nat.one_mul] at h1
          unfold PackedSignedClock.Rect.Geometry.stride at *
          omega
        have h1 : (x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) < p.g.paddedWidth := by
          have hb := x.batch.isLt
          have hl := x.label.isLt
          have ha := Nat.mul_le_mul_right (p.g.labels * p.g.stride)
            (show x.batch.val + 1 ≤ p.g.batches from hb)
          have hb2 := Nat.mul_le_mul_right p.g.stride
            (show x.label.val + 1 ≤ p.g.labels from hl)
          rw [Nat.add_mul, Nat.one_mul] at ha hb2
          unfold PackedSignedClock.Rect.Geometry.paddedWidth
          omega
        have ht := x.tail.isLt
        have h2 : (x.pre.val + 1) * rectPaddedStripWidth p.g ≤
            rows.length * rectPaddedStripWidth p.g := by
          rw [hlen]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x.pre.isLt)
        have h3 : (x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val <
            rectPaddedStripWidth p.g := by
          simp only [rectPaddedStripWidth, PackedSignedClock.Rect.Geometry.paddedWidth] at *
          nlinarith [h1, ht, Nat.mul_le_mul_right p.g.suffix h1]
        have e : (x.pre.val + 1) * rectPaddedStripWidth p.g =
            x.pre.val * rectPaddedStripWidth p.g + rectPaddedStripWidth p.g := by ring
        rw [e] at h2
        omega) =
        (rectCompactReadback (rectSourceCycle p))[x.pre.val * rectPaddedStripWidth p.g +
          ((x.batch.val * (p.g.labels * p.g.stride) +
            x.label.val * p.g.stride +
            (x.i.val * p.g.clocks + x.j.val)) * p.g.suffix + x.tail.val)]'(by
        rw [rectCompactReadback_length, ← haddr]
        exact x.addr.isLt) := by
      simp only [hflat]
    rw [h5]
    congr 1
    exact haddr.symm
  exact hidx

/-! ## Main staged exact readback -/

/-- **Same-command exact readback for one rectangular stage slice.**
For every live coordinate `x` of the staged source
`rectStageSource i` (the source `RectStageInput.run_packet` outputs),
the unpadded command output `rectFlatSourceReadback (rectStageSource i)`
at the live index equals, in any coefficient ring `R` meeting the
named cyclotomic side conditions, the guarded weighted full-cycle
value: the `val a ^ shifts`-weighted left cyclic product plus the
`val c ^ shifts`-weighted right cyclic product of the *initial staged
bank cell*, where the initial bank cell is then identified with the
production `packetFlat` cell at `fragmentAddress`.  The guards
(`GenFits`, per-step `RectStepFits`) are discharged by
`rectStageSource_fits` from the real stage coefficients and
`rectWidths i`; they are not hypotheses.  The remaining hypotheses are
exactly those of `rectCompactReadback_full_cycle`: `cycle`,
`ExpChar`, `root`, `primitive`, plus `hp : 0 < h` and the liveness
of `x`.

**Production-premises trace (why `hdvd` is gone and the others
remain).**  In production, `shifts = i.coefficients.2.2.2.1.length`
and `clocks = i.coefficients.2.2.2.2.length` are the lengths of two
independent `Signed` lists on the (free) `RectStageInput`
structure, and `q = i.coefficients.2.2.1` is a free `Signed`.
`mkStageHeader`/`stageRegime`/`stageWire` only assemble
`(packetHeader i, (tally fragment, tally reserve))` with the nine
`StageParams` tallies `(m, p, k, q, a, N, ord, half, slotWidth)`
from `generateStageData` — note the *name collisions only*: the
production stage prime `stagePrime parameter w =
adaptivePrimeForArity (stageArity parameter w)` (a prime `> 2`) and
alphabet `stageAlphabet parameter w = 2 ^ stageRadixExponent
parameter w` are tally fields of the header wire, **not** the
`p`, `h`, `q` of the cyclotomic premises, which quantify over the
coefficient stream `i.coefficients`.  No production constructor
constrains `coefficients` beyond positivity of its two list
lengths and `batchFits` (`labels * (shifts * clocks) ≤ 2^fragment`);
in particular `clocks ∣ shifts` is false in general (e.g. lengths
`shifts = 2`, `clocks = 3` satisfy every `RectStageInput` field
with `labels = 1`, `fragment = 3`), `h * p ^ e = shifts` is
unsatisfiable for `shifts = 1` (needs `h ≥ 1`, `p^e ≥ 1`, so
`h * p^e ≥ 1` with equality only at `h = 1, p^e = 1`) and in
general is a genuine arithmetic constraint on the free length,
and `root`/`primitive` constrain the free integer
`signedMagnitudeValue q` in the *arbitrary* ring `R` (e.g. false
for `q = (false, [()])` i.e. value `1` in `R = ℤ` with `h = 1`:
`1^1 = 1` holds but `primitive` is vacuous; for `q` of value `2`,
`h = 2`: `2^2 ≠ 1` in `ℤ`).  Structural positivity alone therefore
discharges **none** of `cycle`, `root`, `primitive`.  `ExpChar _ p`
is the only premise that can be discharged by *choosing* its
data: at any production cutoff take `R` of exponential
characteristic `p` (e.g. `p = 1` over a characteristic-zero `R`
such as `ℤ`, via `ExpChar.zero` / `expChar_one`); then `cycle`
reads `h = shifts`.  The corrected `hdvd`-free statement below is
exact for every production `RectStageInput` given them, with
precisely `hp`, `cycle`, `ExpChar`, `root`, `primitive`,
`hpresent` remaining
(see also `rectStageSource_readback_exact_of_dvd` for the old
`x.j` form under the explicit, generally false, `hdvd`). -/
theorem rectStageSource_readback_exact {cutoff parameter : ℕ}
    {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h)
    (i : RectStageInput cutoff parameter)
    (cycle : h * p ^ e = (rectStageSource i).g.shifts)
    [ExpChar (Module.End R (ZMod (rectStageSource i).g.shifts →
      ZMod (rectStageSource i).g.clocks → R)) p]
    (root : (signedMagnitudeValue (rectStageSource i).q : R) ^ h = 1)
    (primitive : ∀ j, 0 < j → j < h →
      IsUnit (1 - (signedMagnitudeValue (rectStageSource i).q : R) ^ j))
    (x : PackedSignedClock.Rect.Coord (rectStageSource i).g)
    (hpresent : x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
        (rectStageSource i).g.width) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod (rectStageSource i).g.shifts → Module.End R R :=
      fun j => val ((rectStageSource i).L j) • LinearMap.id
    let v : ZMod (rectStageSource i).g.clocks → Module.End R R :=
      fun j => val ((rectStageSource i).V j) • LinearMap.id
    ∃ hb : x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val <
        (rectFlatSourceReadback (rectStageSource i)).length,
      val ((rectFlatSourceReadback (rectStageSource i))[
        x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val]'hb) =
        val (rectStageSource i).a ^ (rectStageSource i).g.shifts •
          cyclicProduct l (rectStageSource i).g.shifts x.i
            (val ((rectSourceBank (rectStageSource i)).read
              (rectStageSource i).g (x.addr (rectStageSource i).g))) +
          val (rectStageSource i).c ^ (rectStageSource i).g.shifts •
            cyclicProduct v (rectStageSource i).g.shifts x.j
              (val ((rectSourceBank (rectStageSource i)).read
                (rectStageSource i).g
                (({ x with j := x.j - ((rectStageSource i).g.shifts :
                    ZMod (rectStageSource i).g.clocks) } :
                  PackedSignedClock.Rect.Coord (rectStageSource i).g).addr
                    (rectStageSource i).g))) := by
  intro val l v
  obtain ⟨gen, fit⟩ := rectStageSource_fits i
  obtain ⟨hb, htrim⟩ := rectFlatSourceReadback_getElem (rectStageSource i) x hpresent
  obtain ⟨hpc, hfull⟩ := rectCompactReadback_full_cycle
    (rectStageSource i).g e hp cycle
    (rectStageSource i).width (rectStageSource i).coeffWidth
    (rectStageSource i).a (rectStageSource i).c (rectStageSource i).q
    (rectStageSource i).L (rectStageSource i).V
    (rectSourceBank (rectStageSource i)) root primitive gen fit x
  refine ⟨hb, ?_⟩
  rw [htrim]
  exact hfull

/-- The old `x.j` form of `rectStageSource_readback_exact`, retained
only under the explicit divisibility
`hdvd : (rectStageSource i).g.clocks ∣ (rectStageSource i).g.shifts`,
which is **false for general production coefficient streams** (see
the production-premises trace on `rectStageSource_readback_exact`):
it is _not_ discharged at any production cutoff, and no production
constructor (`mkStageHeader`/`stageRegime`/`stageWire`) implies it.
The unconditional exact form is `rectStageSource_readback_exact`
above, with the right selector at `x.j - (shifts : ZMod clocks)`. -/
theorem rectStageSource_readback_exact_of_dvd {cutoff parameter : ℕ}
    {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h)
    (i : RectStageInput cutoff parameter)
    (cycle : h * p ^ e = (rectStageSource i).g.shifts)
    (hdvd : (rectStageSource i).g.clocks ∣ (rectStageSource i).g.shifts)
    [ExpChar (Module.End R (ZMod (rectStageSource i).g.shifts →
      ZMod (rectStageSource i).g.clocks → R)) p]
    (root : (signedMagnitudeValue (rectStageSource i).q : R) ^ h = 1)
    (primitive : ∀ j, 0 < j → j < h →
      IsUnit (1 - (signedMagnitudeValue (rectStageSource i).q : R) ^ j))
    (x : PackedSignedClock.Rect.Coord (rectStageSource i).g)
    (hpresent : x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
        (rectStageSource i).g.width) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod (rectStageSource i).g.shifts → Module.End R R :=
      fun j => val ((rectStageSource i).L j) • LinearMap.id
    let v : ZMod (rectStageSource i).g.clocks → Module.End R R :=
      fun j => val ((rectStageSource i).V j) • LinearMap.id
    ∃ hb : x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val <
        (rectFlatSourceReadback (rectStageSource i)).length,
      val ((rectFlatSourceReadback (rectStageSource i))[
        x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val]'hb) =
        val (rectStageSource i).a ^ (rectStageSource i).g.shifts •
          cyclicProduct l (rectStageSource i).g.shifts x.i
            (val ((rectSourceBank (rectStageSource i)).read
              (rectStageSource i).g (x.addr (rectStageSource i).g))) +
          val (rectStageSource i).c ^ (rectStageSource i).g.shifts •
            cyclicProduct v (rectStageSource i).g.shifts x.j
              (val ((rectSourceBank (rectStageSource i)).read
                (rectStageSource i).g (x.addr (rectStageSource i).g))) := by
  have hwrap := rectStageSource_readback_exact e hp i cycle root primitive x hpresent
  obtain ⟨hb, hbv⟩ := hwrap
  refine ⟨hb, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hcast : ((rectStageSource i).g.shifts :
      ZMod (rectStageSource i).g.clocks) = 0 := by rw [hk]; simp
  rw [hcast, sub_zero] at hbv
  exact hbv

/-! ## Production specialization of the cyclotomic premises

**Producer trace (pinned lane code).**  No production constructor
assigns the `Coefficients` field of a `RectStageInput`: the structure
(`AdaptiveNativeRectClock`) carries only positivity fields
(`shiftsPositive`, `clocksPositive`) and `batchFits` on that field;
`RectStageInput.ofStageInput` merely copies `i.coefficients` from the
square `StageInput`; and the stage header wire is assembled from
`(packet, fragment, reserve, params)` (`stageWire`/`mkStageHeader`/
`stageRegime`, with the nine `generateStageData` tallies), never from
`coefficients`.  The only coefficient *producer* in pinned code,
`CoefficientProducer` (`AdaptiveNativeChartFront`), is a `BoundedTask`
producing a `ChartCoefficientSchedule = List (ChartFraction × Tally)`
(rational chart schedules: `rowSchedule`/`scheduleOfChart`/
`liveSchedule`/`pivotCatalogSchedule`) — a different type from
`Coefficients = Signed × Signed × Signed × List Signed × List Signed`,
and no instance of it is wired to `RectStageInput.coefficients`.
Hence `q = i.coefficients.2.2.1`, the shift list and the clock list
are **free data** in production: the generator obligation is exactly
whatever condition on `signedMagnitudeValue q` the specialized
theorem below names, and no positivity/`batchFits` argument can
discharge it.

**Specialization.**  Take `h = shifts`, `p = P` (a prime supplied as
data), `e = 0`, `R = ZMod P`.  Then `cycle : shifts * P^0 = shifts`
is `Nat.mul_one`, and `ExpChar (Module.End (ZMod P)
(ZMod shifts → ZMod clocks → ZMod P)) P` is discharged from the ring
choice: `Module.charP_end` gives `CharP` of the endomorphism ring
(the constant-`1` function is torsion-free over `ZMod P` whenever
both radices are nonzero, which `RectStageInput` positivity gives),
and `ExpChar.prime` turns prime characteristic into exponential
characteristic.  The remaining hypotheses are the two conditions on
the free integer `n = signedMagnitudeValue q` in `ZMod P`: the root
condition `n ^ shifts = 1` and primitivity
`∀ j, 0 < j → j < shifts → IsUnit (1 - n ^ j)` — together exactly
that `n` has multiplicative order `shifts` in `ZMod P`.  This is the
weakest form available at `h = shifts`: for a field, primitivity is
`n ^ j ≠ 1` for `0 < j < shifts`, so `n = 1` in `ZMod P` works only
when `shifts = 1` (otherwise `1 - 1 = 0` is not a unit in a nontrivial
ring), and in characteristic zero `n ^ shifts = 1` forces
`n = ±1`, for which primitivity fails whenever `shifts > 2`
(`n = 1`: `1 - n = 0`; `n = -1`, `shifts` even: `1 - n ^ 2 = 0`).
The `shifts = 1`, `n = 1` case is recorded separately over `ℤ`
below (`rectStageSource_readback_exact_production_one`). -/

private theorem charP_end_zmod {P s c : ℕ} [NeZero s] [NeZero c] :
    CharP (Module.End (ZMod P) (ZMod s → ZMod c → ZMod P)) P := by
  apply Module.charP_end
  refine ⟨fun _ _ => 1, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro a ha
  rw [Ideal.mem_torsionOf_iff] at ha
  have h2 := congrFun (congrFun ha (0 : ZMod s)) (0 : ZMod c)
  simpa using h2

private theorem expChar_end_zmod_prime {P s c : ℕ} [NeZero s] [NeZero c]
    (hP : P.Prime) :
    ExpChar (Module.End (ZMod P) (ZMod s → ZMod c → ZMod P)) P := by
  haveI : CharP (Module.End (ZMod P) (ZMod s → ZMod c → ZMod P)) P :=
    charP_end_zmod
  exact ExpChar.prime hP

private theorem expChar_end_int_one_zmod {s c : ℕ} [NeZero s] [NeZero c] :
    ExpChar (Module.End ℤ (ZMod s → ZMod c → ℤ)) 1 := by
  have ht : ∃ x : (ZMod s → ZMod c → ℤ), Ideal.torsionOf ℤ _ x = ⊥ := by
    refine ⟨fun _ _ => 1, ?_⟩
    rw [Ideal.torsionOf_eq_bot_iff_of_isTorsionFree]
    · intro h
      have h2 := congrFun (congrFun h (0 : ZMod s)) (0 : ZMod c)
      simp at h2
  haveI : CharP (Module.End ℤ (ZMod s → ZMod c → ℤ)) 0 :=
    Module.charP_end ht
  haveI : CharZero (Module.End ℤ (ZMod s → ZMod c → ℤ)) :=
    CharP.charP_to_charZero _
  exact expChar_one _

/-- **Production specialization of `rectStageSource_readback_exact`**
at `R = ZMod P`, `h = shifts`, `p = P`, `e = 0`.  `cycle` and
`ExpChar` are discharged; the only remaining data conditions are
`root` and `primitive` on the free production coefficient
`q = i.coefficients.2.2.1` in `ZMod P` (multiplicative order exactly
`shifts`), plus liveness of `x`.  The conclusion is the corrected
stopped-product form (right selector at
`x.j - (shifts : ZMod clocks)`); `hdvd` is not assumed. -/
theorem rectStageSource_readback_exact_production {cutoff parameter P : ℕ}
    (hP : P.Prime)
    (i : RectStageInput cutoff parameter)
    (root : (signedMagnitudeValue (rectStageSource i).q : ZMod P) ^
        (rectStageSource i).g.shifts = 1)
    (primitive : ∀ j, 0 < j → j < (rectStageSource i).g.shifts →
      IsUnit (1 - (signedMagnitudeValue (rectStageSource i).q : ZMod P) ^ j))
    (x : PackedSignedClock.Rect.Coord (rectStageSource i).g)
    (hpresent : x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
        (rectStageSource i).g.width) :
    let val : Signed → ZMod P := fun s => (signedMagnitudeValue s : ZMod P)
    let l : ZMod (rectStageSource i).g.shifts → Module.End (ZMod P) (ZMod P) :=
      fun j => val ((rectStageSource i).L j) • LinearMap.id
    let v : ZMod (rectStageSource i).g.clocks → Module.End (ZMod P) (ZMod P) :=
      fun j => val ((rectStageSource i).V j) • LinearMap.id
    ∃ hb : x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val <
        (rectFlatSourceReadback (rectStageSource i)).length,
      val ((rectFlatSourceReadback (rectStageSource i))[
        x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val]'hb) =
        val (rectStageSource i).a ^ (rectStageSource i).g.shifts •
          cyclicProduct l (rectStageSource i).g.shifts x.i
            (val ((rectSourceBank (rectStageSource i)).read
              (rectStageSource i).g (x.addr (rectStageSource i).g))) +
          val (rectStageSource i).c ^ (rectStageSource i).g.shifts •
            cyclicProduct v (rectStageSource i).g.shifts x.j
              (val ((rectSourceBank (rectStageSource i)).read
                (rectStageSource i).g
                (({ x with j := x.j - ((rectStageSource i).g.shifts :
                    ZMod (rectStageSource i).g.clocks) } :
                  PackedSignedClock.Rect.Coord (rectStageSource i).g).addr
                    (rectStageSource i).g))) := by
  haveI : NeZero (rectStageSource i).g.shifts :=
    ⟨(rectStageSource i).shiftsPositive⟩
  haveI : NeZero (rectStageSource i).g.clocks :=
    ⟨(rectStageSource i).clocksPositive⟩
  haveI : ExpChar (Module.End (ZMod P)
      (ZMod (rectStageSource i).g.shifts →
        ZMod (rectStageSource i).g.clocks → ZMod P)) P :=
    expChar_end_zmod_prime hP
  exact rectStageSource_readback_exact (R := ZMod P)
    (h := (rectStageSource i).g.shifts) (p := P) 0
    (Nat.pos_of_ne_zero (rectStageSource i).shiftsPositive) i (by simp)
    root primitive x hpresent

/-- **The `q`-value-`1` production case over `ℤ`.**  When
`shifts = 1`, the tuple `R = ℤ`, `h = 1`, `p = 1`, `e = 0` discharges
`cycle` and `ExpChar` (characteristic-zero endomorphism ring, via
`Module.charP_end`), primitivity is vacuous, and the sole coefficient
condition is the generator obligation
`signedMagnitudeValue q = 1` in `ℤ` (e.g. `q = (false, [true])`) on
the free production coefficient.  For `shifts > 1` this tuple cannot
work in any nontrivial ring (`1 - 1 ^ 1 = 0` is not a unit), which is
why the general production form above keeps `root`/`primitive` in
`ZMod P`. -/
theorem rectStageSource_readback_exact_production_one {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter)
    (hshifts : (rectStageSource i).g.shifts = 1)
    (hq : (signedMagnitudeValue (rectStageSource i).q : ℤ) = 1)
    (x : PackedSignedClock.Rect.Coord (rectStageSource i).g)
    (hpresent : x.batch.val * ((rectStageSource i).g.labels *
        (rectStageSource i).g.stride) +
      x.label.val * (rectStageSource i).g.stride +
      (x.i.val * (rectStageSource i).g.clocks + x.j.val) <
        (rectStageSource i).g.width) :
    let val : Signed → ℤ := fun s => (signedMagnitudeValue s : ℤ)
    let l : ZMod (rectStageSource i).g.shifts → Module.End ℤ ℤ :=
      fun j => val ((rectStageSource i).L j) • LinearMap.id
    let v : ZMod (rectStageSource i).g.clocks → Module.End ℤ ℤ :=
      fun j => val ((rectStageSource i).V j) • LinearMap.id
    ∃ hb : x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val <
        (rectFlatSourceReadback (rectStageSource i)).length,
      val ((rectFlatSourceReadback (rectStageSource i))[
        x.pre.val * rectLiveStripWidth (rectStageSource i).g +
        (x.batch.val * ((rectStageSource i).g.labels *
            (rectStageSource i).g.stride) +
          x.label.val * (rectStageSource i).g.stride +
          (x.i.val * (rectStageSource i).g.clocks + x.j.val)) *
          (rectStageSource i).g.suffix + x.tail.val]'hb) =
        val (rectStageSource i).a ^ (rectStageSource i).g.shifts •
          cyclicProduct l (rectStageSource i).g.shifts x.i
            (val ((rectSourceBank (rectStageSource i)).read
              (rectStageSource i).g (x.addr (rectStageSource i).g))) +
          val (rectStageSource i).c ^ (rectStageSource i).g.shifts •
            cyclicProduct v (rectStageSource i).g.shifts x.j
              (val ((rectSourceBank (rectStageSource i)).read
                (rectStageSource i).g
                (({ x with j := x.j - ((rectStageSource i).g.shifts :
                    ZMod (rectStageSource i).g.clocks) } :
                  PackedSignedClock.Rect.Coord (rectStageSource i).g).addr
                    (rectStageSource i).g))) := by
  haveI : NeZero (rectStageSource i).g.shifts :=
    ⟨(rectStageSource i).shiftsPositive⟩
  haveI : NeZero (rectStageSource i).g.clocks :=
    ⟨(rectStageSource i).clocksPositive⟩
  haveI : ExpChar (Module.End ℤ
      (ZMod (rectStageSource i).g.shifts →
        ZMod (rectStageSource i).g.clocks → ℤ)) 1 :=
    expChar_end_int_one_zmod
  exact rectStageSource_readback_exact (R := ℤ) (h := 1) (p := 1) 0
    (by norm_num) i (by simp [hshifts]) (by simp [hq])
    (fun j hj1 hj2 => by omega) x hpresent

/-- Ledger/time shape: the staged exact-readback command is the
`run_packet` command.  `RectStageInput.run_packet` gives a bounded
task (explicit `time`/`room` functions from its construction, through
`Poly` entry/trim passes) from the production header tuple to
`send (rectFlatSourceReadback (rectStageSource i))`; the exact values
in that output are `rectStageSource_readback_exact` above.  No sharp
uniform price is claimed: the time/room functions are those produced
by `run_packet`/`rectFlatSource_bounded`, whose entry and trim passes
are `Poly`. -/
theorem rectStageSource_run_packet_shape {cutoff parameter : ℕ}
    {I : Type*} (inputs : I → RectStageInput cutoff parameter) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally (RectStageInput.prodPrefixes (inputs i)),
        tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        RectStageInput.packetFlat (inputs i),
        rectClockControls (RectStageInput.rectTemplate (inputs i))))
      (fun i => send (rectFlatSourceReadback (rectStageSource (inputs i)))) := by
  obtain ⟨time, room, hrun⟩ := RectStageInput.run_packet inputs
  exact ⟨time, room, hrun⟩

#print axioms rectStageSource_readback_exact
#print axioms rectStageSource_readback_exact_production
#print axioms rectStageSource_readback_exact_production_one
#print axioms rectStageSource_readback_exact_of_dvd
#print axioms rectStageSource_fits
#print axioms rectStageSource_run_packet_shape
#print axioms rectSourceBank_read_live

end

end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

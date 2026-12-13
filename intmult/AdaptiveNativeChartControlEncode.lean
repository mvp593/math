/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartSelectedControls
import OAI.Computability.IntegerMultiplication.Wave.Ordinal
import OAI.Computability.IntegerMultiplication.Carry.Small
import OAI.Computability.IntegerMultiplication.Carry.Accum

/-! Encode a supplied chart cell in native packet order. The wire supplies the
individual coordinate ranks and local radices, never a precomputed row rank. -/
namespace AdaptiveTape.InterchangeNativeChartControlEncode

open OAI.Computability.IntegerMultiplication
open Code Bits Carry Strip Strip.Dims Loom Wave
open OAI.Computability.NearSquareRoot
open Space InterchangeROMBinary AdaptivePacketSlice
open InterchangeNativeFrame InterchangeNativeChartLayout InterchangeNativeChartSelectedControls

noncomputable section

variable {cutoff parameter : ℕ}

/-- Horner step for a big-endian axis order, using little-endian words. -/
def pushAxis (p : Word × (Word × Word)) : Word :=
  Bits.add (times0 (p.1, p.2.1), p.2.2)

private theorem pushAxis_poly : Poly pushAxis := by
  unfold pushAxis
  exact (((Easy.fst.poly.pair (by fun_prop)).compose polyTime).pair
    (by fun_prop)).compose swift

@[simp] theorem pushAxis_value (x r y : Word) :
    value (pushAxis (x, r, y)) = value x * value r + value y := by
  simp only [pushAxis, Bits.add_val, tm_value]

abbrev Axis := Word × Word
abbrev ControlInput := Tally × (Word × Axis × Axis × Axis × Axis)

/-- Incidence count, then the prefix rank and the four remaining physical axes
(destination, gap, source, suffix). Each axis is `(radix, coordinate rank)`. -/
def controlInput (G : NativeGeometry cutoff parameter) (q : Selection G) : ControlInput :=
  let s := G.slot q.packet
  let wing := Adic.line 2 s.width
  let axis {A : Type} (a : Series A) (x : A) := (born a.count, born (a.index x).val)
  (tally q.keys, born ((layout s.before).index q.cell.1.1.1).val,
    axis wing q.cell.2.1, axis (layout s.gap) q.cell.1.1.2,
    axis wing q.cell.2.2, axis (layout s.suffix) q.cell.1.2)

private def flat (p : ControlInput) : Word :=
  pushAxis (pushAxis (pushAxis (pushAxis (p.2.1, p.2.2.1), p.2.2.2.1),
    p.2.2.2.2.1), p.2.2.2.2.2)

private theorem flat_poly : Poly flat := by
  have a : Poly (fun p : ControlInput => pushAxis (p.2.1, p.2.2.1)) :=
    (by fun_prop : Poly (fun p : ControlInput => (p.2.1, p.2.2.1))).compose pushAxis_poly
  have b : Poly (fun p : ControlInput => pushAxis (pushAxis (p.2.1, p.2.2.1), p.2.2.2.1)) :=
    (a.pair (by fun_prop)).compose pushAxis_poly
  have c : Poly (fun p : ControlInput => pushAxis (pushAxis (pushAxis (p.2.1, p.2.2.1),
      p.2.2.2.1), p.2.2.2.2.1)) := (b.pair (by fun_prop)).compose pushAxis_poly
  exact (c.pair (by fun_prop)).compose pushAxis_poly

private theorem cut_eq_born (s : Word) : cut s = born (value s) := by
  induction s with
  | nil => simp [cut]
  | cons b s ih =>
    rw [cuts, ih]
    cases e : value s with
    | zero =>
      have one : born 1 = [true] := by rw [birth (by decide : 0 < 1)]; simp [parity]
      rw [value_cons, e]; cases b <;> simp [digit, tack, one]
    | succ n =>
      have pos : 0 < value (b :: s) := by rw [value_cons, e]; omega
      rw [birth pos]
      have nz : (born (n+1)).isEmpty = false := by simp [birth (Nat.succ_pos n)]
      have bite : parity (digit b + 2*(n+1)) = b := by cases b <;> simp [digit, parity]
      have half : (digit b + 2*(n+1))/2 = n+1 := by have := digit_le b; omega
      simp only [tack, nz, Bool.false_and, Bool.cond_false, value_cons, e, bite, half]

/-- What is run on tape: convert the unary key count and normalize the flattened word. -/
def encode (p : ControlInput) : Word × Word := (born p.1.length, cut (flat p))

theorem encode_poly : Poly encode :=
  (Easy.fst.compose easy_chart).poly.pair (flat_poly.compose polyCut)

theorem encode_correct (G : NativeGeometry cutoff parameter) (q : Selection G) :
    encode (controlInput G q) = (born q.keys, born (ordinal G q)) := by
  apply Prod.ext
  · simp [encode, controlInput]
  · simp only [encode]
    rw [cut_eq_born]
    apply congrArg born
    let s := G.slot q.packet
    let a := layout s.before
    let b := Adic.line 2 s.width
    let c := layout s.gap
    let d := layout s.suffix
    change value (flat (controlInput G q)) =
      ((a.cart (b.cart (c.cart (b.cart d)))).index
        (q.cell.1.1.1, q.cell.2.1, q.cell.1.1.2, q.cell.2.2, q.cell.1.2)).val
    simp only [flat, controlInput, pushAxis_value, birthValue, cart_rank, Series.count_cart]
    dsimp only [a, b, c, d, s]
    ring

/-- Width includes all coordinate and radix bits, the unary key count, and
serialization overhead. Neither total bank volume nor a row rank in unary is used. -/
def controlWidth (G : NativeGeometry cutoff parameter) (q : Selection G) : ℕ :=
  size (controlInput G q)

theorem encode_bounded (G : NativeGeometry cutoff parameter) :
    ∃ C e : ℕ,
      let t (q : Selection G) := C * (controlWidth G q + 1) ^ e
      BoundedTask t (fun q => controlWidth G q + t q)
        (fun q => send (controlInput G q)) (fun q => send (born q.keys, born (ordinal G q))) := by
  obtain ⟨_, ⟨e, C, h⟩, run⟩ := encode_poly
  have task := (BoundedTask.of_time (run.mono h)).on (controlInput G)
  exact ⟨C, e, task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q => congrArg send (encode_correct G q))⟩

#print axioms pushAxis_value
#print axioms encode_poly
#print axioms encode_correct
#print axioms encode_bounded

end
end AdaptiveTape.InterchangeNativeChartControlEncode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockLiveTick

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

variable (g : Geometry) [NeZero g.side]

theorem liveTick_length (input : Bank g Signed) (controls : Coord g → RawHeader) :
    (liveTick (rawClockWire g input controls)).length = g.cells := by
  simp [liveTick, generated_rawClockWire, tick, cells_wire]

def liveBankTick (controls : Coord g → RawHeader) (input : Bank g Signed) : Bank g Signed :=
  emit g fun k => (liveTick (rawClockWire g input controls))[k.val]'(by rw [liveTick_length]; exact k.isLt)

def liveCycle (controls : Coord g → RawHeader) (initial : Bank g Signed) : ℕ → Bank g Signed
  | 0 => initial
  | n + 1 => liveBankTick g controls (liveCycle controls initial n)

def StepFits (controls : Coord g → RawHeader) (input : Bank g Signed) : Prop := ∀ x,
  MagnitudesFit (firstArgs (atCell g input (generate ∘ controls) x)) ∧
    MagnitudesFit (secondArgs (atCell g input (generate ∘ controls) x))

/-- The reduction from the signed tape integers into the coefficient ring
is explicit. The full-cycle binomial identity need not hold over `ℤ`. -/
theorem liveCycle_rows {R : Type} [CommRing R]
    (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed)
    (initial : Bank g Signed) (d : ℕ)
    (gen : ∀ x, GenFits (control g width coeffWidth a c q L V x))
    (fit : ∀ n < d, StepFits g (control g width coeffWidth a c q L V)
      (liveCycle g (control g width coeffWidth a c q L V) initial n))
    (x : Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    (rows g (emit g (fun k => val ((liveCycle g (control g width coeffWidth a c q L V) initial d).read g k))) x) =
      signedClockProduce (val q) (val a) (val c) (fun i => val (L i) • LinearMap.id)
        (fun j => val (V j) • LinearMap.id) (rows g (emit g (fun k => val (initial.read g k))) x) d := by
  let ctrl := control g width coeffWidth a c q L V
  let val : Signed → R := fun s => (signedMagnitudeValue s : R)
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := ih (fun n hn => fit n (by omega))
    funext i j
    let y : Coord g := {x with i := i, j := j}
    let input := liveCycle g ctrl initial d
    have f := fit d (Nat.lt_succ_self d) y
    obtain ⟨_, read⟩ := liveTick_read g input width coeffWidth a c q L V y (gen y) f.1 f.2
    rw [signedClockProduce, ← prev, signedClockTick_apply, liveCycle]
    simp only [rows, read_emit]
    change val ((liveBankTick g ctrl input).read g (y.addr g)) = _
    have readEq : (liveBankTick g ctrl input).read g (y.addr g) =
        (liveTick (rawClockWire g input ctrl))[(y.addr g).val]'(by rw [liveTick_length]; exact (y.addr g).isLt) :=
      read_emit _ _ _
    unfold val
    rw [readEq, read]
    simp only [PackedSignedClock.tick_read, signedClockTick_apply, LinearMap.smul_apply,
      LinearMap.id_apply, rows, read_emit, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, y]
    rfl


theorem liveCycle_full_read {R : Type} [CommRing R] {h p : ℕ} (e : ℕ)
    (hp : 0 < h) (cycle : h * p ^ e = g.side) [ExpChar (Module.End R (ClockRows g.side R)) p]
    (width coeffWidth : Tally) (a c q : Signed) (L V : ZMod g.side → Signed)
    (initial : Bank g Signed)
    (root : (signedMagnitudeValue q : R) ^ h = 1)
    (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - (signedMagnitudeValue q : R) ^ i))
    (gen : ∀ x, GenFits (control g width coeffWidth a c q L V x))
    (fit : ∀ n < g.side, StepFits g (control g width coeffWidth a c q L V)
      (liveCycle g (control g width coeffWidth a c q L V) initial n))
    (x : Coord g) :
    let val : Signed → R := fun s => (signedMagnitudeValue s : R)
    let l : ZMod g.side → Module.End R R := fun i => val (L i) • LinearMap.id
    let v : ZMod g.side → Module.End R R := fun j => val (V j) • LinearMap.id
    val ((liveCycle g (control g width coeffWidth a c q L V) initial g.side).read g (x.addr g)) =
      val a ^ g.side • cyclicProduct l g.side x.i (val (initial.read g (x.addr g))) +
      val c ^ g.side • cyclicProduct v g.side x.j (val (initial.read g (x.addr g))) := by
  dsimp only
  let val : Signed → R := fun s => (signedMagnitudeValue s : R)
  let l : ZMod g.side → Module.End R R := fun i => val (L i) • LinearMap.id
  let v : ZMod g.side → Module.End R R := fun j => val (V j) • LinearMap.id
  let init := rows g (emit g (fun k => val (initial.read g k))) x
  have finish {b : ℕ} [NeZero b] [ExpChar (Module.End R (ClockRows b R)) p]
      (eq : h * p ^ e = b) (l v : ZMod b → Module.End R R)
      (comm : ∀ i j, Commute (v j) (l i)) (input : ClockRows b R) (i j : ZMod b) :
      signedClockProduce (val q) (val a) (val c) l v input b i j =
        val a ^ b • cyclicProduct l b i (input i j) +
        val c ^ b • cyclicProduct v b j (input i j) := by
    subst b
    exact signedClockProduce_full_cycle e _ _ _ hp root primitive l v comm input i j
  have comm (i j : ZMod g.side) : Commute (v j) (l i) := by
    apply LinearMap.ext
    intro z
    simp only [Module.End.mul_apply, l, v, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
  have hr := congrFun (congrFun (liveCycle_rows (R := R) g width coeffWidth a c q L V initial g.side gen fit x) x.i) x.j
  have hi : init x.i x.j = val (initial.read g (x.addr g)) := by
    cases x
    simp [init, rows, val]
  change val ((liveCycle g (control g width coeffWidth a c q L V) initial g.side).read g (x.addr g)) =
    val a ^ g.side • cyclicProduct l g.side x.i (val (initial.read g (x.addr g))) +
    val c ^ g.side • cyclicProduct v g.side x.j (val (initial.read g (x.addr g)))
  rw [← hi, ← finish cycle l v comm init x.i x.j]
  convert hr using 2
  · cases x; simp [rows, val]

#print axioms liveTick_length
#print axioms liveCycle_rows
#print axioms liveCycle_full_read

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

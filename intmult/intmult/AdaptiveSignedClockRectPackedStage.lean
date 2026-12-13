/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockProducer
import AdaptiveSignedClockPackedStage

namespace AdaptiveTape
namespace PackedSignedClock
namespace Rect

/-! # Rectangular packed signed clock (parallel to the square clock)

The square `PackedSignedClock.Geometry` forces both selectors over one
`side : ZMod side` and covers `labels * (side * side)`.  This module is
the parallel rectangular rebuild: separate left radix `shifts` and right
radix `clocks`, cover `labels * (shifts * clocks)`, rectangular
`Coord`/`decode`/`addr`, rectangular `Bank`/`tick`, and the produced
rows identified with the *square* producer's `ClockRows` at the common
grade `shifts` (the number of ticks in the full cycle).  The square
geometry embeds as the corollary `shifts = clocks = side`.  Every proof
below reuses the square machinery (`fragmentAddress`,
`decodeFragmentAddress`, `signedClockTick`) with `side * side` replaced
by `stride = shifts * clocks`, which is the only change: the address
lemmas are generic in the row count. -/

/-- Live ranges for a rectangular bank whose final batch is completed
with zero records.  The suffix includes all spectators following the
two clock selectors. -/
structure Geometry where
  prefixes : ℕ
  width : ℕ
  batches : ℕ
  labels : ℕ
  shifts : ℕ
  clocks : ℕ
  suffix : ℕ
  cover : width ≤ batches * (labels * (shifts * clocks))

namespace Geometry

/-- The rectangular within-label row count: `J = R * C`. -/
def stride (g : Geometry) : ℕ := g.shifts * g.clocks

end Geometry

/-- Build the bank from the live rectangular dimensions, adding at most
one partial batch. -/
def Geometry.live (prefixes width labels shifts clocks suffix : ℕ)
    (usable : labels * (shifts * clocks) ≤ width)
    (positive : 0 < labels * (shifts * clocks)) : Geometry where
  prefixes := prefixes
  width := width
  batches := width / (labels * (shifts * clocks)) +
    if width % (labels * (shifts * clocks)) = 0 then 0 else 1
  labels := labels
  shifts := shifts
  clocks := clocks
  suffix := suffix
  cover := (fragmentPadding width (labels * (shifts * clocks)) positive usable).1

variable (g : Geometry) [NeZero g.shifts] [NeZero g.clocks]

def Geometry.paddedWidth := g.batches * (g.labels * g.stride)

def Geometry.cells := g.prefixes * g.paddedWidth * g.suffix

omit [NeZero g.shifts] [NeZero g.clocks] in
theorem Geometry.live_paddedWidth_lt (prefixes width labels shifts clocks suffix : ℕ)
    (usable : labels * (shifts * clocks) ≤ width)
    (positive : 0 < labels * (shifts * clocks)) :
    (Geometry.live prefixes width labels shifts clocks suffix usable positive).paddedWidth <
      2 * width :=
  (fragmentPadding width (labels * (shifts * clocks)) positive usable).2

/-- The square geometry embeds with `shifts = clocks = side`. -/
def Geometry.ofSquare (s : AdaptiveTape.PackedSignedClock.Geometry) : Geometry where
  prefixes := s.prefixes
  width := s.width
  batches := s.batches
  labels := s.labels
  shifts := s.side
  clocks := s.side
  suffix := s.suffix
  cover := s.cover

theorem stride_ofSquare (s : AdaptiveTape.PackedSignedClock.Geometry) :
    (Geometry.ofSquare s).stride = s.side * s.side := rfl

theorem paddedWidth_ofSquare (s : AdaptiveTape.PackedSignedClock.Geometry) :
    (Geometry.ofSquare s).paddedWidth = s.paddedWidth := rfl

/-- Coordinate convention: prefix, batch, label, left selector over
`ZMod shifts`, right selector over `ZMod clocks`, suffix, in decreasing
order of significance. -/
structure Coord where
  pre : Fin g.prefixes
  batch : Fin g.batches
  label : Fin g.labels
  i : ZMod g.shifts
  j : ZMod g.clocks
  tail : Fin g.suffix

private theorem row_lt (i : ZMod g.shifts) (j : ZMod g.clocks) :
    i.val * g.clocks + j.val < g.stride := by
  have h := Nat.mul_le_mul_right g.clocks (show i.val + 1 ≤ g.shifts from ZMod.val_lt i)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold Geometry.stride
  have := ZMod.val_lt j
  omega

private theorem frag_lt (x : Coord g) :
    x.batch.val * (g.labels * g.stride) + x.label.val * g.stride +
      (x.i.val * g.clocks + x.j.val) < g.paddedWidth := by
  have a := Nat.mul_le_mul_right (g.labels * g.stride)
    (show x.batch.val + 1 ≤ g.batches from x.batch.isLt)
  have b := Nat.mul_le_mul_right g.stride
    (show x.label.val + 1 ≤ g.labels from x.label.isLt)
  rw [Nat.add_mul, Nat.one_mul] at a b
  have := row_lt g x.i x.j
  exact Nat.lt_of_lt_of_le (by omega) a

def Coord.addr (x : Coord g) : Fin g.cells :=
  ⟨fragmentAddress g.paddedWidth g.labels g.stride g.suffix
      x.pre x.batch x.label (x.i.val * g.clocks + x.j.val) x.tail,
    fragmentAddress_lt _ _ _ _ _ _ _ _ _ _ x.pre.isLt x.tail.isLt (frag_lt g x)⟩

/-- Uniform inverse of the mixed-radix address.  All positivity
obligations follow from the existence of a live cell, including on
empty geometries. -/
def decode (k : Fin g.cells) : Coord g := by
  have hk : k.val < g.prefixes * g.paddedWidth * g.suffix := k.isLt
  have hn : g.paddedWidth ≠ 0 := by intro h; simp [h] at hk
  have hl : g.labels ≠ 0 := by intro h; apply hn; simp [Geometry.paddedWidth, h]
  have hs : g.suffix ≠ 0 := by intro h; simp [h] at hk
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.shifts)
  have hc := Nat.pos_of_ne_zero (NeZero.ne g.clocks)
  have bounds := decodeFragmentAddress g.prefixes g.paddedWidth
    g.batches g.labels g.stride g.suffix k
    (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hl) (Nat.mul_pos hb hc)
    (Nat.pos_of_ne_zero hs) (Nat.le_refl _) hk
  exact ⟨⟨_, bounds.1⟩, ⟨_, bounds.2.1⟩, ⟨_, bounds.2.2.1⟩,
    (((k.val / g.suffix % g.paddedWidth) % (g.labels * g.stride) %
      g.stride / g.clocks : ℕ) : ZMod g.shifts),
    (((k.val / g.suffix % g.paddedWidth) % (g.labels * g.stride) %
      g.stride % g.clocks : ℕ) : ZMod g.clocks), ⟨_, bounds.2.2.2.2.1⟩⟩

private theorem splitPair (a b n : ℕ) (hn : 0 < n) (hb : b < n) :
    (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.mul_add_mod,
    Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

@[simp] theorem decode_addr (x : Coord g) : decode g (x.addr g) = x := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.shifts)
  have hc := Nat.pos_of_ne_zero (NeZero.ne g.clocks)
  have hr := row_lt g x.i x.j
  have hj := ZMod.val_lt x.j
  let frag := x.batch.val * (g.labels * g.stride) +
    x.label.val * g.stride + (x.i.val * g.clocks + x.j.val)
  have hf : frag < g.paddedWidth := frag_lt g x
  obtain ⟨a, z⟩ := splitPair (x.pre.val * g.paddedWidth + frag) x.tail.val g.suffix
    (Nat.zero_lt_of_lt x.tail.isLt) x.tail.isLt
  obtain ⟨p, f⟩ := splitPair x.pre.val frag g.paddedWidth (Nat.zero_lt_of_lt hf) hf
  obtain ⟨t, l, r⟩ := joinFragment g.labels g.stride x.batch x.label
    (x.i.val * g.clocks + x.j.val) (Nat.mul_pos hb hc) x.label.isLt hr
  obtain ⟨i, j⟩ := splitPair x.i.val x.j.val g.clocks hc hj
  change (⟨_, _, _, _, _, _⟩ : Coord g) = x
  cases x with
  | mk pre batch label left right tail =>
    congr 1
    · apply Fin.ext; change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix / g.paddedWidth) = _
      rw [a]; exact p
    · apply Fin.ext
      change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth / (g.labels * g.stride)) = _
      rw [a, f]; exact t
    · apply Fin.ext
      change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * g.stride) / g.stride) = _
      rw [a, f]; exact l
    · change (((((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * g.stride) % g.stride / g.clocks : ℕ)) : ZMod g.shifts) = _
      rw [a, f, r, i, ZMod.natCast_zmod_val]
    · change (((((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * g.stride) % g.stride % g.clocks : ℕ)) : ZMod g.clocks) = _
      rw [a, f, r, j, ZMod.natCast_zmod_val]
    · apply Fin.ext; exact z

@[simp] theorem addr_decode (k : Fin g.cells) : (decode g k).addr g = k := by
  have hk : k.val < g.prefixes * g.paddedWidth * g.suffix := k.isLt
  have hn : g.paddedWidth ≠ 0 := by intro h; simp [h] at hk
  have hl : g.labels ≠ 0 := by intro h; apply hn; simp [Geometry.paddedWidth, h]
  have hs : g.suffix ≠ 0 := by intro h; simp [h] at hk
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.shifts)
  have hc := Nat.pos_of_ne_zero (NeZero.ne g.clocks)
  have bounds := decodeFragmentAddress g.prefixes g.paddedWidth g.batches g.labels
    g.stride g.suffix k (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hl)
    (Nat.mul_pos hb hc) (Nat.pos_of_ne_zero hs) (Nat.le_refl _) hk
  let row := k.val / g.suffix % g.paddedWidth % (g.labels * g.stride) % g.stride
  have hd : row / g.clocks < g.shifts := (Nat.div_lt_iff_lt_mul hc).mpr bounds.2.2.2.1
  have hrow : ((row / g.clocks : ℕ) : ZMod g.shifts).val * g.clocks +
      ((row % g.clocks : ℕ) : ZMod g.clocks).val = row := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, ZMod.val_natCast, Nat.mod_mod,
      Nat.mul_comm, Nat.div_add_mod]
  apply Fin.ext
  change fragmentAddress g.paddedWidth g.labels g.stride g.suffix
    (k.val / g.suffix / g.paddedWidth) (k.val / g.suffix % g.paddedWidth /
      (g.labels * g.stride)) (k.val / g.suffix % g.paddedWidth %
      (g.labels * g.stride) / g.stride)
    (((row / g.clocks : ℕ) : ZMod g.shifts).val * g.clocks +
     ((row % g.clocks : ℕ) : ZMod g.clocks).val) (k.val % g.suffix) = k.val
  rw [hrow]
  exact bounds.2.2.2.2.2

/-- Incoming edge routing is computed from each destination address.  It
changes exactly one selector, including wraparound through zero. -/
def leftSource (k : Fin g.cells) : Fin g.cells :=
  let x := decode g k
  ({ x with i := x.i - 1 }).addr g

def rightSource (k : Fin g.cells) : Fin g.cells :=
  let x := decode g k
  ({ x with j := x.j - 1 }).addr g

def leftRoute : Equiv.Perm (Fin g.cells) where
  toFun := leftSource g
  invFun k := let x := decode g k; ({ x with i := x.i + 1 }).addr g
  left_inv k := by simp [leftSource]; exact addr_decode g k
  right_inv k := by simp [leftSource]; exact addr_decode g k

def rightRoute : Equiv.Perm (Fin g.cells) where
  toFun := rightSource g
  invFun k := let x := decode g k; ({ x with j := x.j + 1 }).addr g
  left_inv k := by simp [rightSource]; exact addr_decode g k
  right_inv k := by simp [rightSource]; exact addr_decode g k

/-- One contiguous rectangular bank, with no per-record coordinate or
routing table. -/
structure Bank (A : Type*) where
  data : Array A
  size_eq : data.size = g.cells

def Bank.read {A : Type*} (bank : Bank g A) (k : Fin g.cells) : A :=
  bank.data[k.val]'(by rw [bank.size_eq]; exact k.isLt)

def emit {A : Type*} (f : Fin g.cells → A) : Bank g A :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

omit [NeZero g.shifts] [NeZero g.clocks] in
@[simp] theorem read_emit {A : Type*} (f : Fin g.cells → A) (k : Fin g.cells) :
    (emit g f).read g k = f k := by simp [Bank.read, emit]

section
variable {R : Type*} {M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Gather from the live width, zero-filling the last padded batch,
rectangularly. -/
def gather (read : ℕ → M) : Bank g M := emit g fun k =>
  let x := decode g k
  fragmentGather (A := M) read 0 g.width g.labels g.stride g.suffix
    x.pre x.batch x.label (x.i.val * g.clocks + x.j.val) x.tail

/-- Execute a tick on rectangular packed records; both routed reads use
the unchanged input bank.  Padding participates in the tick like every
other row.  The left selector runs over `ZMod shifts` and the right
selector over `ZMod clocks`; there is no common `side`. -/
def tick (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (input : Bank g M) : Bank g M :=
  emit g fun k =>
    let x := decode g k
    a • L (x.i - 1) (input.read g (leftSource g k)) +
      (c * q ^ x.i.val) • V (x.j - 1) (input.read g (rightSource g k))

/-- The rectangular row of a bank at a coordinate, as an element of the
rectangular row space `ZMod shifts → ZMod clocks → M`. -/
def rows (input : Bank g M) (x : Coord g) :
    ZMod g.shifts → ZMod g.clocks → M :=
  fun i j => input.read g (({ x with i := i, j := j } : Coord g).addr g)

/-- **The one rectangular signed-clock tick theorem** (packed-bank
level).  Every destination record of the rectangular bank tick is the
rectangular tick applied to the rectangular row at the destination's
own selectors: the left predecessor read runs over `ZMod shifts` and
the right predecessor read over `ZMod clocks`, with the phase carried
by the unchanged left selector.  No common radix exists. -/
theorem tick_read (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (input : Bank g M) (x : Coord g) :
    (tick g q a c L V input).read g (x.addr g) =
      a • L (x.i - 1) (rows g input x (x.i - 1) x.j) +
        (c * q ^ x.i.val) • V (x.j - 1) (rows g input x x.i (x.j - 1)) := by
  simp [tick, leftSource, rightSource, rows]

/-- The rectangular row operator: left advance over `ZMod shifts` and
(phased) right advance over `ZMod clocks`. -/
def rectTick (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) :
    Module.End R (ZMod g.shifts → ZMod g.clocks → M) where
  toFun x i j := a • L (i - 1) (x (i - 1) j) + (c * q ^ i.val) • V (j - 1) (x i (j - 1))
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply]
    rw [map_add, map_add, smul_add, smul_add, add_add_add_comm]
  map_smul' a' x := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [map_smul, map_smul, smul_comm, smul_comm, smul_add, smul_comm a a',
      smul_comm (c * q ^ i.val) a']

theorem rectTick_apply (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (x : ZMod g.shifts → ZMod g.clocks → M)
    (i : ZMod g.shifts) (j : ZMod g.clocks) :
    rectTick g q a c L V x i j =
      a • L (i - 1) (x (i - 1) j) + (c * q ^ i.val) • V (j - 1) (x i (j - 1)) := rfl

/-- Iterating the rectangular tick. -/
def rectProduce (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (x : ZMod g.shifts → ZMod g.clocks → M) :
    ℕ → ZMod g.shifts → ZMod g.clocks → M
  | 0 => x
  | d + 1 => rectTick g q a c L V (rectProduce q a c L V x d)

theorem rectProduce_eq_pow (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (x : ZMod g.shifts → ZMod g.clocks → M)
    (d : ℕ) :
    rectProduce g q a c L V x d = (rectTick g q a c L V ^ d) x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [rectProduce, ih, pow_succ', Module.End.mul_apply]

/-- The rectangular rows gathered from a live flat source. -/
def fragmentRectRows (read : ℕ → M) (width labels suffix pre batch label offset : ℕ) :
    ZMod g.shifts → ZMod g.clocks → M :=
  fun i j =>
    let row := i.val * g.clocks + j.val
    if batch * (labels * g.stride) + label * g.stride + row < width then
      read (fragmentAddress width labels g.stride suffix pre batch label row offset)
    else 0

@[simp] theorem rows_gather (read : ℕ → M) (x : Coord g) :
    rows g (gather g read) x =
      fragmentRectRows g read g.width g.labels g.suffix x.pre x.batch x.label x.tail := by
  funext i j
  simp [rows, gather, fragmentGather, fragmentRectRows]

/-- Iterating the actual rectangular flat-bank tick starts from the live
gathered source, not from an oracle for intermediate query rows. -/
def produce (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (read : ℕ → M) : ℕ → Bank g M
  | 0 => gather g read
  | d + 1 => tick g q a c L V (produce q a c L V read d)

theorem produce_rows (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (read : ℕ → M) (d : ℕ) (x : Coord g) :
    rows g (produce g q a c L V read d) x =
      rectProduce g q a c L V
        (fragmentRectRows g read g.width g.labels g.suffix x.pre x.batch x.label x.tail) d := by
  induction d with
  | zero => exact rows_gather g read x
  | succ d ih =>
    funext i j
    rw [produce, rectProduce]
    change (tick g q a c L V (produce g q a c L V read d)).read g
      (({ x with i := i, j := j } : Coord g).addr g) = _
    rw [tick_read, rectTick_apply]
    have h1 : rows g (produce g q a c L V read d) { x with i := i, j := j } (i - 1) j =
        rectProduce g q a c L V
          (fragmentRectRows g read g.width g.labels g.suffix x.pre x.batch x.label x.tail) d
            (i - 1) j := by
      have := congrFun (congrFun ih (i - 1)) j
      simpa [rows] using this
    have h2 : rows g (produce g q a c L V read d) { x with i := i, j := j } i (j - 1) =
        rectProduce g q a c L V
          (fragmentRectRows g read g.width g.labels g.suffix x.pre x.batch x.label x.tail) d
            i (j - 1) := by
      have := congrFun (congrFun ih i) (j - 1)
      simpa [rows] using this
    rw [h1, h2]

/-- The rectangular left advance (over `ZMod shifts`) and right advance
(over `ZMod clocks`) as separate operators on rectangular rows. -/
def leftRectAdvance (L : ZMod g.shifts → Module.End R M) :
    Module.End R (ZMod g.shifts → ZMod g.clocks → M) where
  toFun x i j := L (i - 1) (x (i - 1) j)
  map_add' x y := by funext i j; exact map_add _ _ _
  map_smul' a x := by funext i j; exact map_smul _ _ _

def rightRectAdvance (q : R) (V : ZMod g.clocks → Module.End R M) :
    Module.End R (ZMod g.shifts → ZMod g.clocks → M) where
  toFun x i j := q ^ i.val • V (j - 1) (x i (j - 1))
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply]
    change q ^ i.val • V (j - 1) (x i (j - 1) + y i (j - 1)) = _
    rw [map_add, smul_add]
  map_smul' a x := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply]
    change q ^ i.val • V (j - 1) (a • x i (j - 1)) = _
    rw [map_smul, smul_comm (q ^ i.val) a]

theorem rectTick_eq_add (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) :
    rectTick g q a c L V = a • leftRectAdvance g L + c • rightRectAdvance g q V := by
  apply LinearMap.ext
  intro x
  funext i j
  show a • L (i - 1) (x (i - 1) j) + (c * q ^ i.val) • V (j - 1) (x i (j - 1)) =
    a • (leftRectAdvance g L) x i j + c • (rightRectAdvance g q V) x i j
  simp only [leftRectAdvance, rightRectAdvance, LinearMap.coe_mk, AddHom.coe_mk,
    smul_smul, mul_comm c (q ^ i.val)]

/-- The rectangular cyclic product over the left axis, reused from the
square producer at grade `shifts`. -/
theorem leftRectAdvance_pow_apply (L : ZMod g.shifts → Module.End R M) (d : ℕ)
    (x : ZMod g.shifts → ZMod g.clocks → M) (i : ZMod g.shifts) (j : ZMod g.clocks) :
    (leftRectAdvance g L ^ d) x i j = cyclicProduct L d i (x (i - d) j) := by
  induction d generalizing i with
  | zero => simp [cyclicProduct, Module.End.one_apply]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    change L (i - 1) ((leftRectAdvance g L ^ d) x (i - 1) j) = _
    rw [ih, cyclicProduct, Module.End.mul_apply, Nat.cast_succ, sub_sub, add_comm 1 (d : ZMod g.shifts)]

theorem rightRectAdvance_one_pow_apply (V : ZMod g.clocks → Module.End R M) (d : ℕ)
    (x : ZMod g.shifts → ZMod g.clocks → M) (i : ZMod g.shifts) (j : ZMod g.clocks) :
    (rightRectAdvance g (1 : R) V ^ d) x i j = cyclicProduct V d j (x i (j - d)) := by
  induction d generalizing j with
  | zero => simp [cyclicProduct, Module.End.one_apply]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (1 : R) ^ i.val • V (j - 1) ((rightRectAdvance g (1 : R) V ^ d) x i (j - 1)) = _
    rw [one_pow, one_smul, ih, cyclicProduct, Module.End.mul_apply, Nat.cast_succ,
      sub_sub, add_comm 1 (d : ZMod g.clocks)]

/-- **Rectangular phase commutation.**  The right advance phases by the
*left* index, whose modulus is `shifts`; hence the root hypothesis is
`q ^ shifts = 1` (not `q ^ clocks = 1`).  The phase at the left-axis
wraparound uses `cyclicPhase_succ` at `b := shifts`. -/
theorem advances_phase_rect (q : R) (root : q ^ g.shifts = 1)
    (L : ZMod g.shifts → Module.End R M) (V : ZMod g.clocks → Module.End R M)
    (hcomm : ∀ i j, Commute (V j) (L i)) :
    rightRectAdvance g q V * leftRectAdvance g L =
      q • (leftRectAdvance g L * rightRectAdvance g q V) := by
  apply LinearMap.ext
  intro x
  funext i j
  change q ^ i.val • V (j - 1) (L (i - 1) (x (i - 1) (j - 1))) =
    q • L (i - 1) (q ^ (i - 1).val • V (j - 1) (x (i - 1) (j - 1)))
  have hmix := LinearMap.congr_fun (hcomm (i - 1) (j - 1)).eq (x (i - 1) (j - 1))
  rw [Module.End.mul_apply, Module.End.mul_apply] at hmix
  have hcycle : q ^ i.val = q ^ (i - 1).val * q := by
    have hindex : i.val = ((i - 1).val + 1) % g.shifts := by
      conv_lhs => rw [← sub_add_cancel i (1 : ZMod g.shifts), ZMod.val_add,
        ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [hindex, cyclicPhase_succ (ZMod.val_lt _) root]
  rw [hmix, map_smul, smul_smul, hcycle, mul_comm q]

theorem rightRectAdvance_pow_apply (q : R) (V : ZMod g.clocks → Module.End R M) (d : ℕ)
    (x : ZMod g.shifts → ZMod g.clocks → M) (i : ZMod g.shifts) (j : ZMod g.clocks) :
    (rightRectAdvance g q V ^ d) x i j =
      (q ^ i.val) ^ d • (rightRectAdvance g 1 V ^ d) x i j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' (rightRectAdvance g q V), pow_succ' (rightRectAdvance g 1 V)]
    change q ^ i.val • V (j - 1) ((rightRectAdvance g q V ^ d) x i (j - 1)) =
      (q ^ i.val) ^ (d + 1) • (1 : R) ^ i.val •
        V (j - 1) ((rightRectAdvance g 1 V ^ d) x i (j - 1))
    rw [ih, map_smul, smul_smul, ← pow_succ', one_pow, one_smul]

/-- **Rectangular right full cycle, general exponent.**  For any `n`
with `q ^ n = 1`, the phased right advance raised to `n` equals the
unphased one: `(q ^ i.val) ^ n = (q ^ n) ^ i.val = 1`.  (Stated at
arbitrary `n` so the application at `n = h * p ^ e` never needs to
rewrite an exponent occurring in a dependent type.) -/
theorem rightRectAdvance_pow_eq_of_root (q : R) {n : ℕ} (root : q ^ n = 1)
    (V : ZMod g.clocks → Module.End R M) :
    rightRectAdvance g q V ^ n = rightRectAdvance g (1 : R) V ^ n := by
  apply LinearMap.ext
  intro x
  funext i j
  rw [rightRectAdvance_pow_apply, ← pow_mul, mul_comm i.val n, pow_mul, root,
    one_pow, one_smul]

/-- **Rectangular right full cycle.**  After `shifts` ticks the phase
`q ^ (i.val * shifts) = 1` (root at the *left* modulus `shifts`), so the
phased right advance equals the unphased one at grade `shifts`;
the right cyclic product then runs `shifts` steps over `ZMod clocks`. -/
theorem rightRectAdvance_full_cycle (q : R) (root : q ^ g.shifts = 1)
    (V : ZMod g.clocks → Module.End R M) :
    rightRectAdvance g q V ^ g.shifts = rightRectAdvance g (1 : R) V ^ g.shifts :=
  rightRectAdvance_pow_eq_of_root g q root V

/-- **Rectangular full cycle.**  At grade `g.shifts` (the left radix),
the rectangular tick separates into the two unphased child cycles,
provided `g.shifts = h * p ^ e` with `ExpChar _ p`, `0 < h`, `q ^ h = 1`
and every proper phase difference `(1 - q^i)`, `0 < i < h`, a unit.
Root/primitivity are at `h`, where `h * p ^ e = g.shifts`. -/
theorem rectTick_full_cycle {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    [NeZero (h * p ^ e)]
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → M)) p]
    (cycle : h * p ^ e = g.shifts)
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L : ZMod g.shifts → Module.End R M) (V : ZMod g.clocks → Module.End R M)
    (hcomm : ∀ i j, Commute (V j) (L i)) :
    rectTick g q a c L V ^ g.shifts =
      a ^ g.shifts • leftRectAdvance g L ^ g.shifts +
        c ^ g.shifts • rightRectAdvance g (1 : R) V ^ g.shifts := by
  have hrootn : q ^ (h * p ^ e) = 1 := by rw [pow_mul, root, one_pow]
  have cycle_root : q ^ g.shifts = 1 := by rwa [cycle] at hrootn
  have phase : (c • rightRectAdvance g q V) * (a • leftRectAdvance g L) =
      q • ((a • leftRectAdvance g L) * (c • rightRectAdvance g q V)) := by
    show (c • rightRectAdvance g q V) * (a • leftRectAdvance g L) =
      q • ((a • leftRectAdvance g L) * (c • rightRectAdvance g q V))
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      advances_phase_rect g q cycle_root L V hcomm, smul_smul]
    congr 1
    ring
  have hpow' : (rightRectAdvance g q V) ^ (h * p ^ e) =
      (rightRectAdvance g (1 : R) V) ^ (h * p ^ e) :=
    rightRectAdvance_pow_eq_of_root g q hrootn V
  have key : (a • leftRectAdvance g L + c • rightRectAdvance g q V) ^ (h * p ^ e) =
      a ^ (h * p ^ e) • leftRectAdvance g L ^ (h * p ^ e) +
        c ^ (h * p ^ e) • rightRectAdvance g (1 : R) V ^ (h * p ^ e) := by
    rw [add_pow_of_phase_char e hp root primitive phase, smul_pow, smul_pow, hpow']
  rw [rectTick_eq_add]
  have h1 : (a • leftRectAdvance g L + c • rightRectAdvance g q V) ^ g.shifts =
      (a • leftRectAdvance g L + c • rightRectAdvance g q V) ^ (h * p ^ e) := by
    rw [cycle]
  rw [h1, key, cycle]

/-- **Rectangular full-cycle readback.**  After `g.shifts` rectangular
ticks, every live cell is the sum of the two child cyclic products,
the left over `g.shifts` steps from `x.i` and the right over
`g.shifts` steps from `x.j`.  This is the rectangular analogue of
`produce_full_cycle_read`. -/
theorem produce_full_cycle_read {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    (cycle : h * p ^ e = g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → M)) p]
    (hdvd : g.clocks ∣ g.shifts)
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L : ZMod g.shifts → Module.End R M) (V : ZMod g.clocks → Module.End R M)
    (hcomm : ∀ i j, Commute (V j) (L i))
    (read : ℕ → M) (x : Coord g)
    (present : x.batch.val * (g.labels * g.stride) +
      x.label.val * g.stride + (x.i.val * g.clocks + x.j.val) < g.width) :
    let source := fragmentAddress g.width g.labels g.stride g.suffix
      x.pre x.batch x.label (x.i.val * g.clocks + x.j.val) x.tail
    (produce g q a c L V read g.shifts).read g (x.addr g) =
      a ^ g.shifts • cyclicProduct L g.shifts x.i (read source) +
        c ^ g.shifts • cyclicProduct V g.shifts x.j (read source) := by
  have hz : NeZero (h * p ^ e) := ⟨cycle ▸ NeZero.ne g.shifts⟩
  change rows g (produce g q a c L V read g.shifts) x x.i x.j = _
  rw [produce_rows]
  have hfull := rectTick_full_cycle g e q a c hp cycle root primitive L V hcomm
  rw [rectProduce_eq_pow, hfull]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    leftRectAdvance_pow_apply, rightRectAdvance_one_pow_apply]
  have hleft : (x.i - (g.shifts : ZMod g.shifts)) = x.i := by simp
  have hright : (x.j - (g.shifts : ZMod g.clocks)) = x.j := by
    obtain ⟨k, hk⟩ := hdvd
    have hcast : (g.shifts : ZMod g.clocks) = 0 := by
      rw [hk]
      simp
    rw [hcast, sub_zero]
  rw [hleft, hright]
  simp only [fragmentRectRows]
  rw [if_pos present]

/-- **Rectangular full-cycle readback without a divisibility side
condition (row form).**  The tick separates at grade `g.shifts`
(`cycle`), but the two child cyclic products read the initial row
at the genuinely reached selectors: left at `x.i` (unchanged, since
`g.shifts = 0` in `ZMod g.shifts`) and right at
`x.j - (g.shifts : ZMod g.clocks)`.  In row form this needs **no**
`hdvd` hypothesis at all: `hdvd : g.clocks ∣ g.shifts` in
`produce_full_cycle_read` was used only to rewrite that reached
selector (and the corresponding initial-row read) back to `x.j`,
and that divisibility is false for general production coefficient
streams (no production constructor links the two coefficient-list
lengths).  Running to grade `Nat.lcm g.shifts g.clocks` instead
would _not_ rescue separation: `add_pow_of_phase_char` separates
only at grades `h * p ^ e`, and `h * p ^ e = lcm` is exactly the
false `cycle` premise again.  Stated on rows (rather than through
`fragmentRectRows`/`produce`) so that no liveness case split at the
wrapped selector is needed: the initial value is simply the row
entry `init x.i (x.j - (g.shifts : ZMod g.clocks))`, which may be
the zero padding of `fragmentRectRows` when the wrapped fragment
index is not live — exactly as the tick computes it. -/
theorem rectProduce_full_cycle_rows {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    (cycle : h * p ^ e = g.shifts)
    [ExpChar (Module.End R (ZMod g.shifts → ZMod g.clocks → M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L : ZMod g.shifts → Module.End R M) (V : ZMod g.clocks → Module.End R M)
    (hcomm : ∀ i j, Commute (V j) (L i))
    (init : ZMod g.shifts → ZMod g.clocks → M) (x : Coord g) :
    rectProduce g q a c L V init g.shifts x.i x.j =
      a ^ g.shifts • cyclicProduct L g.shifts x.i (init x.i x.j) +
        c ^ g.shifts • cyclicProduct V g.shifts x.j
          (init x.i (x.j - (g.shifts : ZMod g.clocks))) := by
  have hz : NeZero (h * p ^ e) := ⟨cycle ▸ NeZero.ne g.shifts⟩
  rw [rectProduce_eq_pow]
  have hfull := rectTick_full_cycle g e q a c hp cycle root primitive L V hcomm
  rw [hfull]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    leftRectAdvance_pow_apply, rightRectAdvance_one_pow_apply]
  have hleft : (x.i - (g.shifts : ZMod g.shifts)) = x.i := by simp
  rw [hleft]

/-- Square specialization, as a corollary only: when `g.shifts = g.clocks
= s.side`, the rectangular tick at grade `s.side` agrees with the square
tick on the embedded geometry. -/
theorem tick_read_square (q a c : R) (L : ZMod g.shifts → Module.End R M)
    (V : ZMod g.clocks → Module.End R M) (input : Bank g M) (x : Coord g)
    (hsq : g.shifts = g.clocks) :
    (tick g q a c L V input).read g (x.addr g) =
      a • L (x.i - 1) (rows g input x (x.i - 1) x.j) +
        (c * q ^ x.i.val) • V (x.j - 1) (rows g input x x.i (x.j - 1)) :=
  tick_read g q a c L V input x

end

#print axioms addr_decode
#print axioms leftRoute
#print axioms rightRoute
#print axioms tick_read
#print axioms produce_rows
#print axioms rectTick_full_cycle
#print axioms produce_full_cycle_read

end Rect
end PackedSignedClock
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

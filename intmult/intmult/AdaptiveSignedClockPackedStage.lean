/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockProducer

namespace AdaptiveTape
namespace PackedSignedClock

/-- Live ranges for a bank whose final batch is completed with zero records.
The suffix includes all spectators following the two clock selectors. -/
structure Geometry where
  prefixes : ℕ
  width : ℕ
  batches : ℕ
  labels : ℕ
  side : ℕ
  suffix : ℕ
  cover : width ≤ batches * (labels * (side * side))

/-- Build the bank from the live dimensions, adding at most one partial
batch. No externally supplied routing or padded dimension is needed. -/
def Geometry.live (prefixes width labels side suffix : ℕ)
    (usable : labels * (side * side) ≤ width) (positive : 0 < labels * (side * side)) :
    Geometry where
  prefixes := prefixes
  width := width
  batches := width / (labels * (side * side)) +
    if width % (labels * (side * side)) = 0 then 0 else 1
  labels := labels
  side := side
  suffix := suffix
  cover := (fragmentPadding width (labels * (side * side)) positive usable).1

variable (g : Geometry) [NeZero g.side]

def Geometry.paddedWidth := g.batches * (g.labels * (g.side * g.side))

def Geometry.cells := g.prefixes * g.paddedWidth * g.suffix

omit [NeZero g.side] in
theorem Geometry.live_paddedWidth_lt (prefixes width labels side suffix : ℕ)
    (usable : labels * (side * side) ≤ width) (positive : 0 < labels * (side * side)) :
    (Geometry.live prefixes width labels side suffix usable positive).paddedWidth < 2 * width :=
  (fragmentPadding width (labels * (side * side)) positive usable).2

/-- Coordinate convention: prefix, batch, label, left selector, right
selector, suffix, in decreasing order of significance. -/
structure Coord where
  pre : Fin g.prefixes
  batch : Fin g.batches
  label : Fin g.labels
  i : ZMod g.side
  j : ZMod g.side
  tail : Fin g.suffix

private theorem row_lt (i j : ZMod g.side) : i.val * g.side + j.val < g.side * g.side := by
  have h := Nat.mul_le_mul_right g.side (show i.val + 1 ≤ g.side from ZMod.val_lt i)
  rw [Nat.add_mul, Nat.one_mul] at h
  have := ZMod.val_lt j
  omega

private theorem frag_lt (x : Coord g) :
    x.batch.val * (g.labels * (g.side * g.side)) + x.label.val * (g.side * g.side) +
      (x.i.val * g.side + x.j.val) < g.paddedWidth := by
  have a := Nat.mul_le_mul_right (g.labels * (g.side * g.side))
    (show x.batch.val + 1 ≤ g.batches from x.batch.isLt)
  have b := Nat.mul_le_mul_right (g.side * g.side)
    (show x.label.val + 1 ≤ g.labels from x.label.isLt)
  rw [Nat.add_mul, Nat.one_mul] at a b
  have := row_lt g x.i x.j
  exact Nat.lt_of_lt_of_le (by omega) a

def Coord.addr (x : Coord g) : Fin g.cells :=
  ⟨fragmentAddress g.paddedWidth g.labels (g.side * g.side) g.suffix
      x.pre x.batch x.label (x.i.val * g.side + x.j.val) x.tail,
    fragmentAddress_lt _ _ _ _ _ _ _ _ _ _ x.pre.isLt x.tail.isLt (frag_lt g x)⟩

/-- Uniform inverse of the mixed-radix address. All positivity obligations
follow from the existence of a live cell, including on empty geometries. -/
def decode (k : Fin g.cells) : Coord g := by
  have hk : k.val < g.prefixes * g.paddedWidth * g.suffix := k.isLt
  have hn : g.paddedWidth ≠ 0 := by intro h; simp [h] at hk
  have hl : g.labels ≠ 0 := by intro h; apply hn; simp [Geometry.paddedWidth, h]
  have hs : g.suffix ≠ 0 := by intro h; simp [h] at hk
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.side)
  have bounds := decodeFragmentAddress g.prefixes g.paddedWidth
    g.batches g.labels (g.side * g.side) g.suffix k
    (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hl) (Nat.mul_pos hb hb)
    (Nat.pos_of_ne_zero hs) (Nat.le_refl _) hk
  exact ⟨⟨_, bounds.1⟩, ⟨_, bounds.2.1⟩, ⟨_, bounds.2.2.1⟩,
    (((k.val / g.suffix % g.paddedWidth) % (g.labels * (g.side * g.side)) %
      (g.side * g.side) / g.side : ℕ) : ZMod g.side),
    (((k.val / g.suffix % g.paddedWidth) % (g.labels * (g.side * g.side)) %
      (g.side * g.side) % g.side : ℕ) : ZMod g.side), ⟨_, bounds.2.2.2.2.1⟩⟩

private theorem splitPair (a b n : ℕ) (hn : 0 < n) (hb : b < n) :
    (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.mul_add_mod,
    Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

@[simp] theorem decode_addr (x : Coord g) : decode g (x.addr g) = x := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.side)
  have hr := row_lt g x.i x.j
  have hj := ZMod.val_lt x.j
  let frag := x.batch.val * (g.labels * (g.side * g.side)) +
    x.label.val * (g.side * g.side) + (x.i.val * g.side + x.j.val)
  have hf : frag < g.paddedWidth := frag_lt g x
  obtain ⟨a, z⟩ := splitPair (x.pre.val * g.paddedWidth + frag) x.tail.val g.suffix
    (Nat.zero_lt_of_lt x.tail.isLt) x.tail.isLt
  obtain ⟨p, f⟩ := splitPair x.pre.val frag g.paddedWidth (Nat.zero_lt_of_lt hf) hf
  obtain ⟨t, l, r⟩ := joinFragment g.labels (g.side * g.side) x.batch x.label
    (x.i.val * g.side + x.j.val) (Nat.mul_pos hb hb) x.label.isLt hr
  obtain ⟨i, j⟩ := splitPair x.i.val x.j.val g.side hb hj
  change (⟨_, _, _, _, _, _⟩ : Coord g) = x
  cases x with
  | mk pre batch label left right tail =>
    congr 1
    · apply Fin.ext; change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix / g.paddedWidth) = _
      rw [a]; exact p
    · apply Fin.ext
      change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth / (g.labels * (g.side * g.side))) = _
      rw [a, f]; exact t
    · apply Fin.ext
      change (((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * (g.side * g.side)) / (g.side * g.side)) = _
      rw [a, f]; exact l
    · change (((((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * (g.side * g.side)) % (g.side * g.side) / g.side : ℕ)) : ZMod g.side) = _
      rw [a, f, r, i, ZMod.natCast_zmod_val]
    · change (((((pre.val * g.paddedWidth + frag) * g.suffix + tail.val) / g.suffix %
        g.paddedWidth % (g.labels * (g.side * g.side)) % (g.side * g.side) % g.side : ℕ)) : ZMod g.side) = _
      rw [a, f, r, j, ZMod.natCast_zmod_val]
    · apply Fin.ext; exact z

@[simp] theorem addr_decode (k : Fin g.cells) : (decode g k).addr g = k := by
  have hk : k.val < g.prefixes * g.paddedWidth * g.suffix := k.isLt
  have hn : g.paddedWidth ≠ 0 := by intro h; simp [h] at hk
  have hl : g.labels ≠ 0 := by intro h; apply hn; simp [Geometry.paddedWidth, h]
  have hs : g.suffix ≠ 0 := by intro h; simp [h] at hk
  have hb := Nat.pos_of_ne_zero (NeZero.ne g.side)
  have bounds := decodeFragmentAddress g.prefixes g.paddedWidth g.batches g.labels
    (g.side * g.side) g.suffix k (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hl)
    (Nat.mul_pos hb hb) (Nat.pos_of_ne_zero hs) (Nat.le_refl _) hk
  let row := k.val / g.suffix % g.paddedWidth % (g.labels * (g.side * g.side)) %
    (g.side * g.side)
  have hd : row / g.side < g.side := (Nat.div_lt_iff_lt_mul hb).mpr bounds.2.2.2.1
  have hrow : ((row / g.side : ℕ) : ZMod g.side).val * g.side +
      ((row % g.side : ℕ) : ZMod g.side).val = row := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, ZMod.val_natCast, Nat.mod_mod,
      Nat.mul_comm, Nat.div_add_mod]
  apply Fin.ext
  change fragmentAddress g.paddedWidth g.labels (g.side * g.side) g.suffix
    (k.val / g.suffix / g.paddedWidth) (k.val / g.suffix % g.paddedWidth /
      (g.labels * (g.side * g.side))) (k.val / g.suffix % g.paddedWidth %
      (g.labels * (g.side * g.side)) / (g.side * g.side))
    (((row / g.side : ℕ) : ZMod g.side).val * g.side +
     ((row % g.side : ℕ) : ZMod g.side).val) (k.val % g.suffix) = k.val
  rw [hrow]
  exact bounds.2.2.2.2.2

/-- Incoming edge routing is computed from each destination address. It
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

/-- One contiguous bank, with no per-record coordinate or routing table. -/
structure Bank (A : Type*) where
  data : Array A
  size_eq : data.size = g.cells

def Bank.read {A : Type*} (bank : Bank g A) (k : Fin g.cells) : A :=
  bank.data[k.val]'(by rw [bank.size_eq]; exact k.isLt)

def emit {A : Type*} (f : Fin g.cells → A) : Bank g A :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

omit [NeZero g.side] in
@[simp] theorem read_emit {A : Type*} (f : Fin g.cells → A) (k : Fin g.cells) :
    (emit g f).read g k = f k := by simp [Bank.read, emit]

section
variable {R : Type*} {M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Gather from the live width, zero-filling the last padded batch. -/
def gather (read : ℕ → M) : Bank g M := emit g fun k =>
  let x := decode g k
  fragmentGather (A := M) read 0 g.width g.labels (g.side * g.side) g.suffix
    x.pre x.batch x.label (x.i.val * g.side + x.j.val) x.tail

/-- Execute a tick on packed records; both routed reads use the unchanged
input bank. Padding participates in the tick like every other row. -/
def tick (q a c : R) (L V : ZMod g.side → Module.End R M) (input : Bank g M) : Bank g M :=
  emit g fun k =>
    let x := decode g k
    a • L (x.i - 1) (input.read g (leftSource g k)) +
      (c * q ^ x.i.val) • V (x.j - 1) (input.read g (rightSource g k))

def rows (input : Bank g M) (x : Coord g) : ClockRows g.side M :=
  fun i j => input.read g (({ x with i := i, j := j } : Coord g).addr g)

/-- Every destination record is the abstract producer's tick on the same
prefix, batch, label and suffix, without any input-row equality assumption. -/
theorem tick_read (q a c : R) (L V : ZMod g.side → Module.End R M)
    (input : Bank g M) (x : Coord g) :
    (tick g q a c L V input).read g (x.addr g) =
      signedClockTick q a c L V (rows g input x) x.i x.j := by
  rw [signedClockTick_apply]
  simp [tick, leftSource, rightSource, rows]

@[simp] theorem rows_gather (read : ℕ → M) (x : Coord g) :
    rows g (gather g read) x =
      fragmentClockRows read g.width g.labels g.suffix x.pre x.batch x.label x.tail := by
  funext i j
  simp [rows, gather, fragmentGather, fragmentClockRows]

/-- Iterating the actual flat-bank tick starts from the live source, not from
an oracle for intermediate query rows. -/
def produce (q a c : R) (L V : ZMod g.side → Module.End R M)
    (read : ℕ → M) : ℕ → Bank g M
  | 0 => gather g read
  | d + 1 => tick g q a c L V (produce q a c L V read d)

theorem produce_rows (q a c : R) (L V : ZMod g.side → Module.End R M)
    (read : ℕ → M) (d : ℕ) (x : Coord g) :
    rows g (produce g q a c L V read d) x =
      signedClockProduce q a c L V
        (fragmentClockRows read g.width g.labels g.suffix x.pre x.batch x.label x.tail) d := by
  induction d with
  | zero => exact rows_gather g read x
  | succ d ih =>
    funext i j
    rw [produce, signedClockProduce]
    change (tick g q a c L V (produce g q a c L V read d)).read g
      (({ x with i := i, j := j } : Coord g).addr g) = _
    rw [tick_read]
    exact congrFun (congrFun (congrArg (signedClockTick q a c L V) ih) i) j

/-- Exact readback at the full clock grade, for any real source fragment.
No intermediate clipping to the live width is allowed. -/
theorem produce_full_cycle_read {h p : ℕ} (e : ℕ) (q a c : R) (hp : 0 < h)
    (cycle : h * p ^ e = g.side)
    [ExpChar (Module.End R (ClockRows g.side M)) p]
    (root : q ^ h = 1) (primitive : ∀ i, 0 < i → i < h → IsUnit (1 - q ^ i))
    (L V : ZMod g.side → Module.End R M) (hcomm : ∀ i j, Commute (V j) (L i))
    (read : ℕ → M) (x : Coord g)
    (present : x.batch.val * (g.labels * (g.side * g.side)) +
      x.label.val * (g.side * g.side) + (x.i.val * g.side + x.j.val) < g.width) :
    let source := fragmentAddress g.width g.labels (g.side * g.side) g.suffix
      x.pre x.batch x.label (x.i.val * g.side + x.j.val) x.tail
    (produce g q a c L V read g.side).read g (x.addr g) =
      a ^ g.side • cyclicProduct L g.side x.i (read source) +
      c ^ g.side • cyclicProduct V g.side x.j (read source) := by
  have hz : NeZero (h * p ^ e) := ⟨cycle ▸ NeZero.ne g.side⟩
  have finish {b : ℕ} [NeZero b] [ExpChar (Module.End R (ClockRows b M)) p]
      (eq : h * p ^ e = b) (l v : ZMod b → Module.End R M)
      (comm : ∀ i j, Commute (v j) (l i)) (input : ClockRows b M) (i j : ZMod b) :
      signedClockProduce q a c l v input b i j =
        a ^ b • cyclicProduct l b i (input i j) +
        c ^ b • cyclicProduct v b j (input i j) := by
    subst b
    exact signedClockProduce_full_cycle e q a c hp root primitive l v comm input i j
  change rows g (produce g q a c L V read g.side) x x.i x.j = _
  rw [produce_rows, finish cycle L V hcomm]
  simp only [fragmentClockRows, ite_eq_left present]

end

#print axioms addr_decode
#print axioms leftRoute
#print axioms rightRoute
#print axioms tick_read
#print axioms produce_rows
#print axioms produce_full_cycle_read

end PackedSignedClock
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockCompactReadback

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

abbrev Flat := List Signed

def cutUniform {A : Type} (p : Tally × Tally × List A) : List (List A) :=
  (Piecework.segment (fill p.2.1 p.1) p.2.2).1

private theorem fillLive_poly {A : Type} [Codec A] [Inhabited A] : Poly (fun p : A × Tally => fill p.1 p.2) :=
  Poly.push default () Easy.fst.poly

theorem cutUniform_poly {A : Type} [Codec A] : Poly (cutUniform (A := A)) := by
  have prep : Easy (fun p : Tally × Tally × List A => (p.2.1, p.1)) := by fun_prop
  have data : Easy (fun p : Tally × Tally × List A => p.2.2) := by fun_prop
  exact ((prep.poly.compose fillLive_poly).pair data.poly).compose
    (Piecework.easy.compose Easy.fst).poly

theorem cutUniform_exact {A : Type} (xs : List (List A)) (n w : ℕ)
    (count : xs.length = n) (width : ∀ x ∈ xs, (x : List A).length = w) :
    cutUniform (tally n, tally w, xs.flatten) = xs := by
  have eq : xs.map (tally ∘ List.length) = List.replicate n (tally w) := by
    apply List.ext_getElem
    · simp [count]
    · intro i hi _
      simp [width _ (List.getElem_mem (by simpa using hi))]
  unfold cutUniform
  rw [fill_eq, tally_length, ← eq, Piecework.prescribed]

/-- The source contains no padding. Both live dimensions and the gap are unary;
    the zero record is generated on tape with the payload width. -/
abbrev FlatHeader := Tally × Tally × Tally × Tally × Tally × Tally × Tally
-- prefix count, unpadded strip width, zero count, payload width, side, suffix, slabs per prefix

def flatZero (w : Tally) : Signed := (false, fill false w)

def padStrip (p : Flat × Flat) : Flat := p.2 ++ p.1

def paddedStrips (p : FlatHeader × Flat) : List Flat :=
  polyPush padStrip (fill (flatZero p.1.2.2.2.1) p.1.2.2.1,
    cutUniform (p.1.1, p.1.2.1, p.2))

theorem paddedStrips_poly : Poly paddedStrips := by
  have zero : Easy (fun p : FlatHeader × Flat => flatZero p.1.2.2.2.1) := by
    unfold flatZero; fun_prop
  have gap : Easy (fun p : FlatHeader × Flat => p.1.2.2.1) := by fun_prop
  have strips : Easy (fun p : FlatHeader × Flat => (p.1.1, p.1.2.1, p.2)) := by fun_prop
  have pad : Easy padStrip := by unfold padStrip; fun_prop
  exact (((zero.pair gap).poly.compose fillLive_poly).pair
    (strips.poly.compose cutUniform_poly)).compose (Poly.push [] [] pad.poly)

/-- Cut suffix chunks, then rows, then slabs. All three cuts use the live
    tape, and the dimensions are shared across strips. -/
def cutSlabs (p : (Tally × Tally × Tally) × Flat) : Slabs Signed :=
  let (side, suffix, slabs) := p.1
  let rows := cutUniform ((fill slabs side).flatten, side,
    cutUniform ((fill (fill slabs side).flatten side).flatten, suffix, p.2))
  cutUniform (slabs, side, rows)

private theorem multTally_poly : Poly (fun p : Tally × Tally => (fill p.1 p.2).flatten) :=
  fillLive_poly.compose Easy.flatten.poly

theorem cutSlabs_poly : Poly cutSlabs := by
  let P := (Tally × Tally × Tally) × Flat
  let side (p : P) := p.1.1
  let suffix (p : P) := p.1.2.1
  let slabs (p : P) := p.1.2.2
  have hs : Easy side := by unfold side; fun_prop
  have hf : Easy suffix := by unfold suffix; fun_prop
  have hb : Easy slabs := by unfold slabs; fun_prop
  have rows := (hb.pair hs).poly.compose multTally_poly
  have chunks := ((rows.pair hs.poly).compose multTally_poly)
  have first := ((chunks.pair (hf.poly.pair Easy.snd.poly)).compose cutUniform_poly)
  have second := ((rows.pair (hs.poly.pair first)).compose cutUniform_poly)
  have third := ((hb.poly.pair (hs.poly.pair second)).compose cutUniform_poly)
  exact third

def flatEntry (p : FlatHeader × Flat) : Slabs Signed :=
  cutSlabs ((p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2), (paddedStrips p).flatten)

theorem flatEntry_poly : Poly flatEntry := by
  have dims : Easy (fun p : FlatHeader × Flat =>
      (p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2)) := by fun_prop
  exact (dims.poly.pair (paddedStrips_poly.compose Easy.flatten.poly)).compose cutSlabs_poly

private theorem multTally_exact (m n : ℕ) : (fill (tally m) (tally n)).flatten = tally (n * m) := by
  apply List.ext_getElem
  · simp [List.length_flatten, fill_eq]
  · intros; exact Subsingleton.elim _ _

open private N coord from AdaptiveSignedClockStreamRead

theorem cutSlabs_serialize (g : Geometry) [NeZero g.side] (f : Coord g → Signed) :
    cutSlabs ((tally g.side, tally g.suffix, tally (g.prefixes * g.batches * g.labels)),
      (serialize g f).flatten.flatten.flatten) = serialize g f := by
  have slab : ∀ xs ∈ serialize g f, (xs : List (List Flat)).length = g.side := by
    intro xs h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show xs ∈ serialize g f from h)
    simp
  have row : ∀ xs ∈ (serialize g f).flatten, (xs : List Flat).length = g.side := by
    intro xs h
    obtain ⟨ys, hy, hx⟩ := List.mem_flatten.mp h
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  have chunk : ∀ xs ∈ (serialize g f).flatten.flatten, (xs : Flat).length = g.suffix := by
    intro xs h
    obtain ⟨ys, hy, hx⟩ := List.mem_flatten.mp h
    obtain ⟨zs, hz, hy⟩ := List.mem_flatten.mp hy
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp
  have counts {A : Type} (xs : List (List A)) (w : ℕ) (h : ∀ x ∈ xs, (x : List A).length = w) :
      xs.flatten.length = xs.length * w := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]
  have n : (serialize g f).length = g.prefixes * g.batches * g.labels := by simp [serialize, N]
  have n₁ := (counts _ _ slab).trans (congrArg (· * g.side) n)
  have n₂ := (counts _ _ row).trans (congrArg (· * g.side) n₁)
  unfold cutSlabs
  dsimp only
  simp only [multTally_exact]
  rw [Nat.mul_comm g.side (g.prefixes * g.batches * g.labels),
    Nat.mul_comm g.side ((g.prefixes * g.batches * g.labels) * g.side)]
  rw [cutUniform_exact _ _ _ n₂ chunk, cutUniform_exact _ _ _ n₁ row,
    cutUniform_exact _ _ _ n slab]

def liveStripWidth (g : Geometry) := g.width * g.suffix

def paddedStripWidth (g : Geometry) := g.paddedWidth * g.suffix

def entryHeader (g : Geometry) (w : Tally) : FlatHeader :=
  (tally g.prefixes, tally (liveStripWidth g), tally (paddedStripWidth g - liveStripWidth g),
    w, tally g.side, tally g.suffix, tally (g.prefixes * g.batches * g.labels))

private theorem flatten_uniform {A : Type} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, (x : List A).length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]

structure FlatSource where
  g : Geometry
  positive : g.side ≠ 0
  width : Tally
  coeffWidth : Tally
  a : Signed
  c : Signed
  q : Signed
  L : ZMod g.side → Signed
  V : ZMod g.side → Signed
  strips : List Flat
  stripCount : strips.length = g.prefixes
  stripWidth : ∀ xs ∈ strips, (xs : Flat).length = liveStripWidth g
  volume : g.paddedWidth ≤ 2 * g.width

instance (p : FlatSource) : NeZero p.g.side := ⟨p.positive⟩

def sourcePad (p : FlatSource) : Flat :=
  fill (flatZero p.width) (tally (paddedStripWidth p.g - liveStripWidth p.g))

def sourcePadded (p : FlatSource) : List Flat := p.strips.map (· ++ sourcePad p)

theorem sourcePadded_width (p : FlatSource) (xs : Flat) (h : xs ∈ sourcePadded p) :
    xs.length = paddedStripWidth p.g := by
  obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h
  have cover : liveStripWidth p.g ≤ paddedStripWidth p.g := Nat.mul_le_mul_right p.g.suffix p.g.cover
  simp [sourcePad, fill_eq, p.stripWidth _ hy, Nat.add_sub_of_le cover]

theorem sourcePadded_volume (p : FlatSource) : (sourcePadded p).flatten.length ≤ 2 * p.strips.flatten.length := by
  rw [flatten_uniform _ _ (sourcePadded_width p), flatten_uniform _ _ p.stripWidth]
  simp only [sourcePadded, List.length_map, liveStripWidth, paddedStripWidth]
  calc
    _ ≤ p.strips.length * ((2 * p.g.width) * p.g.suffix) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.volume)
    _ = _ := by ring

def sourceBank (p : FlatSource) : Bank p.g Signed :=
  ⟨(sourcePadded p).flatten.toArray, by
    rw [List.size_toArray, flatten_uniform _ _ (sourcePadded_width p)]
    simp [sourcePadded, p.stripCount,
      paddedStripWidth, Geometry.cells, Nat.mul_assoc]⟩

def sourceCycle (p : FlatSource) : CompactCycleInput :=
  ⟨⟨p.g, p.positive⟩, p.width, p.coeffWidth, p.a, p.c, p.q, p.L, p.V, sourceBank p⟩

theorem sourceEntry_exact (p : FlatSource) :
    flatEntry (entryHeader p.g p.width, p.strips.flatten) = (compactCycleTape (sourceCycle p)).2.2 := by
  have pad : paddedStrips (entryHeader p.g p.width, p.strips.flatten) = sourcePadded p := by
    unfold paddedStrips entryHeader sourcePadded sourcePad
    dsimp only
    rw [cutUniform_exact _ _ _ p.stripCount p.stripWidth]
    rfl
  change flatEntry _ = serialize p.g (fun x => (sourceBank p).read p.g (x.addr p.g))
  rw [flatEntry, pad]
  have eq : (serialize p.g (fun x => (sourceBank p).read p.g (x.addr p.g))).flatten.flatten.flatten =
      (sourcePadded p).flatten := by
    rw [flat_serialize]
    simp only [addr_decode]
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact (sourceBank p).size_eq.symm.trans List.size_toArray
    · intro j hj hj'
      simp [Bank.read, sourceBank]
  change cutSlabs ((tally p.g.side, tally p.g.suffix, tally (p.g.prefixes * p.g.batches * p.g.labels)),
    (sourcePadded p).flatten) = _
  rw [← eq, cutSlabs_serialize]

def trimFlat (p : (Tally × Tally × Tally) × Flat) : Flat :=
  ((cutUniform (p.1.1, p.1.2.1, p.2)).map (fun xs => (cutLists (p.1.2.2, xs)).1)).flatten

theorem trimFlat_poly : Poly trimFlat := by
  have cuts : Easy (fun p : (Tally × Tally × Tally) × Flat => (p.1.1, p.1.2.1, p.2)) := by fun_prop
  have tag : Easy (fun p : (Tally × Tally × Tally) × Flat => p.1.2.2) := by fun_prop
  have take : Easy (fun p : Tally × Flat => (cutLists p).1) := (easy_cut Easy.identity).compose Easy.fst
  exact ((tag.poly.pair (cuts.poly.compose cutUniform_poly)).compose
    (Poly.push [] [] take.poly)).compose Easy.flatten.poly

def trimHeader (g : Geometry) : Tally × Tally × Tally :=
  (tally g.prefixes, tally (paddedStripWidth g), tally (liveStripWidth g))

def flatSourceTape (p : FlatSource) :=
  ((entryHeader p.g p.width, p.strips.flatten),
    (compactCycleControls (sourceCycle p), tally p.g.side, trimHeader p.g))

def flatSourceReadback (p : FlatSource) := trimFlat (trimHeader p.g, compactReadback (sourceCycle p))

/-- One command reads the unpadded stream, runs the existing signed cycle,
    and returns the unpadded stream in the original strip order. -/
theorem flatSource_bounded : ∃ time room : FlatSource → ℕ,
    BoundedTask time room (fun p => send (flatSourceTape p)) (fun p => send (flatSourceReadback p)) := by
  obtain ⟨_, _, enter⟩ := flatEntry_poly
  obtain ⟨_, _, trim⟩ := trimFlat_poly
  obtain ⟨_, _, run⟩ := compactCycle_readback_bounded
  let mid (p : FlatSource) := (flatEntry (flatSourceTape p).1, (flatSourceTape p).2)
  have first := ((BoundedTask.of_time enter).on (fun p => (flatSourceTape p).1)).left
    (fun p => send (flatSourceTape p).2)
  have arrange : Easy (fun x : Slabs Signed × (CompactControls × Tally × (Tally × Tally × Tally)) =>
      ((x.2.1, x.2.2.1, x.1), x.2.2.2)) := by fun_prop
  have second := ((BoundedTask.of_time arrange).on mid).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((compactCycleControls (sourceCycle p), tally p.g.side,
        flatEntry (entryHeader p.g p.width, p.strips.flatten)), trimHeader p.g) =
        send (compactCycleTape (sourceCycle p), trimHeader p.g)
      rw [sourceEntry_exact]; rfl)
  have third := (run.on sourceCycle).left (fun p => send (trimHeader p.g))
  have swap := (BoundedTask.of_time (Easy.exchange : Easy (Prod.swap : Flat × (Tally × Tally × Tally) → _))).on
    (fun p => (compactReadback (sourceCycle p), trimHeader p.g))
  have last := (BoundedTask.of_time trim).on (fun p => (trimHeader p.g, compactReadback (sourceCycle p)))
  exact ⟨_, _, (((first.compose second).compose third).compose swap).compose last⟩

theorem flatZero_exact (w : Tally) : (flatZero w).2.length = w.length ∧ value (flatZero w).2 = 0 := by
  constructor
  · simp [flatZero, fill]
  · induction w with
    | nil => rfl
    | cons u w ih => simp [flatZero, fill, value_cons] at ih ⊢

private theorem mulWeight_mag_le (p : MulInput) :
    value (mulWeight p).2 ≤ value p.2.1.2 * value p.2.2.2 :=
  (longShortWordMul_low (p.1, p.2.1.2, p.2.2.2)).2 ▸ Nat.mod_le _ _

private theorem power_headroom (ds : Tally) (s : PowerState) (B : ℕ)
    (base : value s.2.1.2 ≤ B) (pos : 1 ≤ B)
    (room : value s.2.2.2 * B ^ ds.length < 2 ^ s.1.length) :
    ValidStages (fun _ => PowFits) powerStep ds s := by
  induction ds generalizing s with
  | nil => trivial
  | cons d ds ih =>
    have h : value s.2.2.2 * B * B ^ ds.length < 2 ^ s.1.length := by
      simpa [pow_succ', Nat.mul_assoc] using room
    have cap := Nat.mul_le_mul_left (value s.2.2.2) base
    refine ⟨?_, ih _ base ?_⟩
    · exact cap.trans_lt ((Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans_lt h)
    · exact (Nat.mul_le_mul_right _ ((mulWeight_mag_le _).trans cap)).trans_lt h

/-- The generated coefficient ruler can be chosen from operand bounds before
    running the coefficient generator, including every repeated phase step. -/
theorem genFits_of_headroom (p : RawHeader) (B : ℕ) (pos : 1 ≤ B)
    (base : value p.2.2.2.2.2.2.2.2 ≤ B)
    (left : value (leftArgs p).2.1.2 * value (leftArgs p).2.2.2 < 2 ^ p.2.1.length)
    (right : value (rightArgs p).2.1.2 * value (rightArgs p).2.2.2 * B ^ p.2.2.1.length <
      2 ^ p.2.1.length) : GenFits p := by
  refine ⟨left, (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans_lt right, ?_⟩
  apply power_headroom _ _ B base pos
  exact (Nat.mul_le_mul_right _ (mulWeight_mag_le (rightArgs p))).trans_lt right

private theorem signed_abs (a : Signed) : (signedMagnitudeValue a).natAbs = value a.2 := by
  rcases a with ⟨b, w⟩
  cases b <;> simp [signedMagnitudeValue]

open private update_magnitude_value from AdaptiveSignedClockLiveTick

private theorem update_mag_le (p : SignedMagnitudeUpdateInput) (fit : MagnitudesFit p) :
    value (update p).2.2 ≤ value p.2.2.1.2 + value p.1 * value p.2.2.2.2 := by
  rw [← signed_abs (update p).2, update_magnitude_value p fit]
  refine (Int.natAbs_add_le ..).trans ?_
  rw [signed_abs]
  cases p.2.2.2.1 <;> simp [Int.natAbs_mul]

private theorem cell_headroom (p : Cell)
    (fit : value p.2.1.2 * value p.1.2.1.2 + value p.2.2.2 * value p.1.2.2.2 <
      2 ^ p.1.1.length) :
    MagnitudesFit (firstArgs p) ∧ MagnitudesFit (secondArgs p) ∧
    value (compute p).2 ≤ value p.2.1.2 * value p.1.2.1.2 + value p.2.2.2 * value p.1.2.2.2 := by
  have h₁ : MagnitudesFit (firstArgs p) := by
    simp only [MagnitudesFit, firstArgs, value_nil, Nat.zero_add]
    exact (Nat.le_add_right ..).trans_lt fit
  have b₁ := update_mag_le _ h₁
  simp only [firstArgs, value_nil, Nat.zero_add] at b₁
  have h₂ : MagnitudesFit (secondArgs p) :=
    (Nat.add_le_add_right b₁ _).trans_lt fit
  exact ⟨h₁, h₂, (update_mag_le _ h₂).trans (Nat.add_le_add_right b₁ _)⟩

private theorem liveBankTick_compute (g : Geometry) [NeZero g.side] (controls : Coord g → RawHeader)
    (input : Bank g Signed) (k : Fin g.cells) :
    (liveBankTick g controls input).read g k =
      compute (atCell g input (generate ∘ controls) (decode g k)) := by
  rw [liveBankTick, read_emit]
  simp only [liveTick, generated_rawClockWire, tick, List.getElem_map, cells_wire, List.getElem_ofFn]

/-- A trajectory-independent accumulator budget: if both generated weights
    have magnitude at most `B`, the absolute value grows by at most `2*B` per tick. -/
theorem stepFits_of_headroom (g : Geometry) [NeZero g.side] (controls : Coord g → RawHeader)
    (initial : Bank g Signed) (w : Tally) (M B d : ℕ)
    (width : ∀ x, (controls x).1 = w)
    (weights : ∀ x, value (generate (controls x)).2.1.2 ≤ B ∧ value (generate (controls x)).2.2.2 ≤ B)
    (src : ∀ k, value (initial.read g k).2 ≤ M)
    (pos : 1 ≤ B) (room : M * (2 * B) ^ d < 2 ^ w.length) :
    ∀ n < d, StepFits g controls (liveCycle g controls initial n) := by
  have localBound (input : Bank g Signed) (x : Coord g) (m : ℕ)
      (hm : ∀ k, value (input.read g k).2 ≤ m) :
      let p := atCell g input (generate ∘ controls) x
      value p.2.1.2 * value p.1.2.1.2 + value p.2.2.2 * value p.1.2.2.2 ≤ m * (2 * B) := by
    have h := Nat.add_le_add (Nat.mul_le_mul (hm ({x with i := x.i - 1}.addr g)) (weights x).1)
      (Nat.mul_le_mul (hm ({x with j := x.j - 1}.addr g)) (weights x).2)
    exact h.trans_eq (by ring)
  have cap (n : ℕ) (hn : n + 1 ≤ d) : M * (2 * B) ^ n * (2 * B) < 2 ^ w.length := by
    rw [Nat.mul_assoc, ← pow_succ]
    exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hn)).trans_lt room
  have fits (n : ℕ) (hn : n + 1 ≤ d)
      (ind : ∀ k, value ((liveCycle g controls initial n).read g k).2 ≤ M * (2 * B) ^ n)
      (x : Coord g) := by
    have le := localBound _ x _ ind
    have out := le.trans_lt (cap n hn)
    apply cell_headroom (atCell g (liveCycle g controls initial n) (generate ∘ controls) x)
    simpa only [atCell, Function.comp_apply, generate, width] using out
  have inv (n : ℕ) (hn : n ≤ d) : ∀ k,
      value ((liveCycle g controls initial n).read g k).2 ≤ M * (2 * B) ^ n := by
    induction n with
    | zero => simpa [liveCycle] using src
    | succ n ih =>
      intro k
      rw [liveCycle, liveBankTick_compute, pow_succ, ← Nat.mul_assoc]
      exact (fits n hn (ih (by omega)) (decode g k)).2.2.trans (localBound _ _ _ (ih (by omega)))
  intro n hn x
  exact ⟨(fits n hn (inv n hn.le) x).1, (fits n hn (inv n hn.le) x).2.1⟩

/-- Uniform envelopes on the five raw magnitudes suffice. This bound covers
    the exact integer trajectory, not just the residues at the end of the cycle. -/
theorem sourceFits_of_headroom (p : FlatSource) (M B : ℕ) (pos : 1 ≤ B)
    (bounds : value p.a.2 ≤ B ∧ value p.c.2 ≤ B ∧ value p.q.2 ≤ B ∧
      (∀ i, value (p.L i).2 ≤ B) ∧ (∀ j, value (p.V j).2 ≤ B))
    (src : ∀ x ∈ p.strips.flatten, value (x : Signed).2 ≤ M)
    (coeff : B ^ (p.g.side + 2) < 2 ^ p.coeffWidth.length)
    (payload : M * (2 * B ^ (p.g.side + 2)) ^ p.g.side < 2 ^ p.width.length) :
    let obj := compactCycleObject (sourceCycle p)
    (∀ x, GenFits (obj.controls x)) ∧
    (∀ n < p.g.side, StepFits p.g obj.controls (liveCycle p.g obj.controls obj.initial n)) := by
  let controls := control p.g p.width p.coeffWidth p.a p.c p.q p.L p.V
  change (∀ x, GenFits (controls x)) ∧
    ∀ n < p.g.side, StepFits p.g controls (liveCycle p.g controls (sourceBank p) n)
  have left (x : Coord p.g) : value p.a.2 * value (p.L (x.i - 1)).2 ≤ B ^ (p.g.side + 2) := by
    have h := Nat.mul_le_mul bounds.1 (bounds.2.2.2.1 (x.i - 1))
    exact h.trans ((by rw [pow_two] : B * B = B ^ 2).le.trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have right (x : Coord p.g) : value p.c.2 * value (p.V (x.j - 1)).2 * B ^ x.i.val ≤ B ^ (p.g.side + 2) := by
    have h := Nat.mul_le_mul bounds.2.1 (bounds.2.2.2.2 (x.j - 1))
    have exp : x.i.val ≤ p.g.side := (ZMod.val_lt x.i).le
    calc
      _ ≤ B ^ 2 * B ^ p.g.side := by rw [pow_two]; exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) exp)
      _ = _ := by rw [← pow_add, Nat.add_comm]
  have gen (x : Coord p.g) : GenFits (controls x) := by
    apply genFits_of_headroom (controls x) B pos bounds.2.2.1 ((left x).trans_lt coeff)
    simpa [controls, control, rightArgs] using (right x).trans_lt coeff
  have mag (k : Fin p.g.cells) : value ((sourceBank p).read p.g k).2 ≤ M := by
    have eq : (sourcePadded p).flatten.length = p.g.cells :=
      List.size_toArray.symm.trans (sourceBank p).size_eq
    have hk : k.val < (sourcePadded p).flatten.length := eq.symm ▸ k.isLt
    have mem : (sourcePadded p).flatten[k.val] ∈ (sourcePadded p).flatten := List.getElem_mem hk
    obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp mem
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    change value ((sourcePadded p).flatten[k.val]).2 ≤ M
    rcases List.mem_append.mp hm with h | h
    · exact src _ (List.mem_flatten.mpr ⟨ys, hy, h⟩)
    · simp only [sourcePad, fill_eq, List.mem_replicate] at h
      rw [h.2, (flatZero_exact p.width).2]
      omega
  refine ⟨gen, stepFits_of_headroom p.g controls (sourceBank p) p.width M _ p.g.side
    (fun _ => rfl) ?_ mag (by exact Nat.one_le_pow _ _ (by omega)) payload⟩
  intro x
  have hv := generate_value _ (gen x)
  constructor
  · rw [← signed_abs, hv.1, Int.natAbs_mul, signed_abs, signed_abs]
    exact left x
  · rw [← signed_abs, hv.2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
      signed_abs, signed_abs, signed_abs]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bounds.2.2.1 _)).trans (by
      simpa [controls, control, rightArgs] using right x)

private theorem size_word (xs : Word) : size xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb : size b = 1 := by cases b <;> rfl
    simp only [size_cons, List.length_cons, ih, hb]; omega

private theorem size_flat (xs : Flat) (w : ℕ) (h : ∀ x ∈ xs, (x : Signed).2.length = w) :
    size xs = (2 * w + 4) * xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hb : size x.1 = 1 := by cases x.1 <;> rfl
    simp only [size_cons, size_prod, size_word, hb, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Width-preserving zero padding at most doubles the encoded flat payload.
    This accounts for signed-record tags and list constructors, not just cells. -/
theorem sourcePadded_encoded_volume (p : FlatSource)
    (h : ∀ x ∈ p.strips.flatten, (x : Signed).2.length = p.width.length) :
    size (sourcePadded p).flatten ≤ 2 * size p.strips.flatten := by
  have padded : ∀ x ∈ (sourcePadded p).flatten, (x : Signed).2.length = p.width.length := by
    intro x hx
    obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hxs
    rcases List.mem_append.mp hx with live | zero
    · exact h _ (List.mem_flatten.mpr ⟨ys, hy, live⟩)
    · simp only [sourcePad, fill_eq, List.mem_replicate] at zero
      rw [zero.2, (flatZero_exact p.width).1]
  rw [size_flat _ _ padded, size_flat _ _ h]
  have bound := Nat.mul_le_mul_left (2 * p.width.length + 4) (sourcePadded_volume p)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at bound
  omega

#print axioms sourcePadded_encoded_volume
#print axioms sourceFits_of_headroom
#print axioms stepFits_of_headroom
#print axioms flatZero_exact
#print axioms genFits_of_headroom
#print axioms sourcePadded_volume
#print axioms sourceEntry_exact
#print axioms flatSource_bounded
#print axioms cutUniform_exact
#print axioms flatEntry_poly
#print axioms cutSlabs_serialize

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

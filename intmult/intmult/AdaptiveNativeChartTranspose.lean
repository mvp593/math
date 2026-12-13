/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartRegroup

/-! Prefix-local rectangular transposition and the spectator-major address law. -/
namespace AdaptiveTape.InterchangeNativeChartRegroup

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open FirstTranspose UniformBlock
open private rectangularFlatten_getElem?_bind from ChartBatch

variable {A : Type}

/-- The same rectangle transpose independently in each uniform prefix block. -/
def transposeAtPrefix (P w R : ℕ) (flat : List A) : List A :=
  ((blocks (2 ^ w * R) P flat).map (transposeFirst w R)).flatten

theorem transposeAtPrefix_length {P w R : ℕ} {flat : List A}
    (h : flat.length = P * (2 ^ w * R)) :
    (transposeAtPrefix P w R flat).length = P * (2 ^ w * R) := by
  have hw : ∀ row ∈ (blocks (2 ^ w * R) P flat).map (transposeFirst w R),
      row.length = 2 ^ w * R := by
    intro row hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact transposeFirst_length (blocks_rows h x hx)
  have aux (xs : List (List A)) (H : ∀ row ∈ xs, List.length row = 2 ^ w * R) :
      xs.flatten.length = xs.length * (2 ^ w * R) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatten_cons, List.length_append, H x (by simp),
        ih (fun row hm => H row (by simp [hm])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  simpa only [transposeAtPrefix, List.length_map, blocks_length] using aux _ hw

theorem transposeAtPrefix_get {P w R : ℕ} {flat : List A}
    (h : flat.length = P * (2 ^ w * R)) (p : Fin P) (r : Fin (2 ^ w)) (c : Fin R) :
    (transposeAtPrefix P w R flat)[p.val * (2 ^ w * R) + (2 ^ w * c.val + r.val)]? =
      flat[p.val * (2 ^ w * R) + (r.val * R + c.val)]? := by
  have hc : 2 ^ w * c.val + r.val < 2 ^ w * R := by
    have hh := Nat.mul_le_mul_left (2 ^ w) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.mul_succ] at hh
    omega
  have hr : r.val * R + c.val < 2 ^ w * R := by
    have hh := Nat.mul_le_mul_right R (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at hh
    omega
  let rs := blocks (2 ^ w * R) P flat
  have hs : ∀ row ∈ rs.map (transposeFirst w R), row.length = 2 ^ w * R := by
    intro row hx
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hx
    exact transposeFirst_length (blocks_rows h x hmem)
  change (rs.map (transposeFirst w R)).flatten[p.val * (2 ^ w * R) + (2 ^ w * c.val + r.val)]? = _
  rw [rectangularFlatten_getElem?_bind _ _ hs p.val ⟨_, hc⟩, List.getElem?_map]
  have hp := blocks_get (2 ^ w * R) P p.val flat p.isLt
  change rs[p.val]? = _ at hp
  rw [hp]
  dsimp only [Option.map, Option.bind]
  have len : ((flat.drop (p.val * (2 ^ w * R))).take (2 ^ w * R)).length = 2 ^ w * R := by
    have hx := Nat.mul_le_mul_right (2 ^ w * R) (Nat.succ_le_of_lt p.isLt)
    rw [Nat.succ_mul] at hx
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  exact (transposeFirst_get len r c).trans (by
    rw [List.getElem?_take_of_lt hr, List.getElem?_drop])

/-- Move both active wings inside the three spectator axes. The transpositions
are local to the `before` slabs and then to the `before × gap` slabs. -/
def transposeSpectator (B G S w : ℕ) (flat : List A) : List A :=
  transposeAtPrefix (B * G) w (S * 2 ^ w)
    (transposeAtPrefix B w (G * (2 ^ w * S)) flat)

theorem transposeSpectator_get {B G S w : ℕ} {flat : List A}
    (h : flat.length = B * (2 ^ w * (G * (2 ^ w * S))))
    (b : Fin B) (g : Fin G) (s : Fin S) (l r : Fin (2 ^ w)) :
    (transposeSpectator B G S w flat)[((b.val * G + g.val) * S + s.val) * (2 ^ w * 2 ^ w) +
      (l.val * 2 ^ w + r.val)]? =
      flat[b.val * (2 ^ w * (G * (2 ^ w * S))) +
        (l.val * (G * (2 ^ w * S)) + (g.val * (2 ^ w * S) + (r.val * S + s.val)))]? := by
  have pack {x y : ℕ} (a : Fin x) (c : Fin y) : a.val * y + c.val < x * y := by
    have hh := Nat.mul_le_mul_right y (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    omega
  let p : Fin (B * G) := ⟨b.val * G + g.val, pack b g⟩
  let c : Fin (S * 2 ^ w) := ⟨s.val * 2 ^ w + l.val, pack s l⟩
  let z : Fin (2 ^ w * S) := ⟨r.val * S + s.val, pack r s⟩
  let d : Fin (G * (2 ^ w * S)) := ⟨g.val * (2 ^ w * S) + z.val, pack g z⟩
  have hmid : (transposeAtPrefix B w (G * (2 ^ w * S)) flat).length =
      B * G * (2 ^ w * (S * 2 ^ w)) := (transposeAtPrefix_length h).trans (by ring)
  unfold transposeSpectator
  have out := transposeAtPrefix_get hmid p r c
  have inner := transposeAtPrefix_get h b l d
  dsimp only [p, c, d, z] at out inner
  rw [show ((b.val * G + g.val) * S + s.val) * (2 ^ w * 2 ^ w) +
      (l.val * 2 ^ w + r.val) = (b.val * G + g.val) * (2 ^ w * (S * 2 ^ w)) +
      (2 ^ w * (s.val * 2 ^ w + l.val) + r.val) by ring, out]
  rw [show (b.val * G + g.val) * (2 ^ w * (S * 2 ^ w)) +
      (r.val * (S * 2 ^ w) + (s.val * 2 ^ w + l.val)) =
      b.val * (2 ^ w * (G * (2 ^ w * S))) +
        (2 ^ w * (g.val * (2 ^ w * S) + (r.val * S + s.val)) + l.val) by ring, inner]

open OAI.Computability.IntegerMultiplication.Bits

/-- The runtime carries the wing tally, the unary row width and row count,
and a list of unary prefix-block widths. Segment the live stream twice;
neither delimited rows nor transpose tags are provided as data. -/
abbrev PrefixTransposeInput (A : Type) := (Tally × (Tally × Tally)) × (List Tally × List A)

def prepPrefixTranspose (p : PrefixTransposeInput A) : List (Tally × List (List A)) :=
  polyPush (fun q : (Tally × (Tally × Tally)) × List A =>
    (q.1.1, (Piecework.segment (fill q.1.2.1 q.1.2.2) q.2).1))
    (p.1, (Piecework.segment p.2.1 p.2.2).1)

theorem prepPrefixTranspose_poly [Codec A] : Poly (prepPrefixTranspose (A := A)) := by
  let I := PrefixTransposeInput A
  have split : Easy (fun p : I => (Piecework.segment p.2.1 p.2.2).1) :=
    (Piecework.easySegment (by fun_prop) (by fun_prop)).fstCompose
  have fills : Poly (fun q : (Tally × (Tally × Tally)) × List A => fill q.1.2.1 q.1.2.2) := by
    have E : Easy (fun q : (Tally × (Tally × Tally)) × List A => (q.1.2.1, q.1.2.2)) := by fun_prop
    exact E.poly.compose (Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly)
  have cut : Easy (fun q : List Tally × List A => (Piecework.segment q.1 q.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have wing : Easy (fun q : (Tally × (Tally × Tally)) × List A => q.1.1) := by fun_prop
  have out := wing.poly.pair ((fills.pair Easy.snd.poly).compose cut.poly)
  exact (Easy.fst.pair split).poly.compose (Poly.push ([], ([], [])) ([] : List A) out)

/-- Exact row segmentation for a rectangular prefix stream. -/
theorem prepPrefixTranspose_eq (P w R : ℕ) (flat : List A)
    (h : flat.length = P * (2 ^ w * R)) :
    prepPrefixTranspose ((tally w, (tally R, tally (2 ^ w))),
      (List.replicate P (tally (2 ^ w * R)), flat)) =
      (blocks (2 ^ w * R) P flat).map (fun row => (tally w, blocks R (2 ^ w) row)) := by
  unfold prepPrefixTranspose polyPush
  simp only [segment_blocks h]
  apply List.map_congr_left
  intro row hr
  rw [fill_eq, tally_length, segment_blocks (blocks_rows h row hr)]

abbrev PrefixRectIndex (A : Type) := {p : ℕ × ℕ × ℕ × List A //
    0 < p.2.2.1 ∧ p.2.2.2.length = p.1 * (2 ^ p.2.1 * p.2.2.1)}

abbrev PrefixRectBlock (A : Type) := {p : (Tally × List (List A)) × ℕ //
    p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2}

def prefixRectPack (p : PrefixRectIndex A) : List (PrefixRectBlock A) :=
  (blocks (2 ^ p.val.2.1 * p.val.2.2.1) p.val.1 p.val.2.2.2).attach.map fun x =>
    rectArg (tally p.val.2.1) p.val.2.2.1 x.val p.property.1
      (by rw [tally_length]; exact blocks_rows p.property.2 x.val x.property)

def prefixRectPrice [Codec A] (q : PrefixRectBlock A) : ℕ :=
  (2 * (2 * q.val.1.1.length + 8) + 1) * size q.val.1.2

def prefixRectOutput (q : PrefixRectBlock A) : List (List A) :=
  [columnOrder q.val.1.1.length (fun r => q.val.1.2[r.val]'(q.property.1.symm ▸ r.isLt))]

def prefixRectBudget [Codec A] (p : PrefixRectIndex A) : ℕ :=
  size ((prefixRectPack p).map (fun q => q.val.1)) +
  size ((prefixRectPack p).map prefixRectOutput) +
  ((prefixRectPack p).map (fun q => (q.val.1.1.length+1)*prefixRectPrice q)).sum

private theorem prefixSumCosts {X : Type} (f : X → ℕ) (l : List X) :
    (∑ j ∈ Finset.range l.length, ((l[j]?).map f).getD 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some]
    rw [ih]; omega

/-- The packed prefix scan executes the actual bounded chart transposer, with
no recursive child calls. The budget is the library's per-prefix sum and peak. -/
theorem transposeAtPrefix_bounded [Codec A] :
    BoundedTask (prefixRectBudget (A := A)) prefixRectBudget
        (fun p => send (prepPrefixTranspose ((tally p.val.2.1,
          (tally p.val.2.2.1, tally (2 ^ p.val.2.1))),
          (List.replicate p.val.1 (tally (2 ^ p.val.2.1 * p.val.2.2.1)), p.val.2.2.2))))
        (fun p => send (transposeAtPrefix p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2)) := by
  let I := {p : ℕ × ℕ × ℕ × List A // 0 < p.2.2.1 ∧
    p.2.2.2.length = p.1 * (2 ^ p.2.1 * p.2.2.1)}
  let Block := {p : (Tally × List (List A)) × ℕ //
    p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2}
  let f (p : I) := blocks (2 ^ p.val.2.1 * p.val.2.2.1) p.val.1 p.val.2.2.2
  let pack (p : I) : List Block := (f p).attach.map fun x =>
    rectArg (tally p.val.2.1) p.val.2.2.1 x.val p.property.1
      (by rw [tally_length]; exact blocks_rows p.property.2 x.val x.property)
  let price (q : Block) := (2 * (2 * q.val.1.1.length + 8) + 1) * size q.val.1.2
  let cap (p : I) := ((pack p).map price).sum
  have bounds (p : I) (q : Block) (hq : q ∈ pack p) : price q ≤ cap p :=
    List.single_le_sum (by intro a _; exact Nat.zero_le a) (price q) (List.mem_map_of_mem hq)
  have task := transposePrefixBlocks_bounded.on (fun p : I =>
    ⟨(pack p, cap p), bounds p⟩)
  refine (task.mono (time' := prefixRectBudget) (space' := prefixRectBudget) ?_ ?_).conform
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro p
    unfold prefixRectBudget
    rw [prefixSumCosts]
    rfl
  · intro p
    unfold prefixRectBudget
    change _ + _ + cap p ≤ _
    have h : cap p ≤ ((pack p).map (fun q => (q.val.1.1.length+1)*price q)).sum := by
      unfold cap
      apply List.sum_le_sum
      intro q hq
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change _ + _ + cap p ≤ _ + _ + ((pack p).map (fun q => (q.val.1.1.length+1)*price q)).sum
    exact Nat.add_le_add_left h _
  · intro p
    rw [prepPrefixTranspose_eq _ _ _ _ p.property.2]
    congr 1
    simp [pack, rectArg, List.map_map, Function.comp_def, f]
  · intro p
    unfold transposeAtPrefix
    congr 1
    simp only [pack, List.map_map, Function.comp_def]
    have he (x : {row // row ∈ f p}) :
        columnOrder (tally p.val.2.1).length
          (fun r : Fin (2 ^ (tally p.val.2.1).length) =>
            (blocks p.val.2.2.1 (2 ^ (tally p.val.2.1).length) x.val)[r.val]'
              (by rw [blocks_length]; exact r.isLt)) = transposeFirst p.val.2.1 p.val.2.2.1 x.val :=
      (transposeFirst_blocks x.val).symm.trans
        (congrArg (fun w => transposeFirst w p.val.2.2.1 x.val) (tally_length _))
    trans ((f p).attach.map (fun x => [transposeFirst p.val.2.1 p.val.2.2.1 x.val])).flatten.flatten
    · congr 2
      apply List.map_congr_left
      intro x _
      exact congrArg (fun row => [row]) (he x)
    let tr := transposeFirst (A := A) p.val.2.1 p.val.2.2.1
    have hs (xs : List (List A)) : (xs.map (fun x => [x])).flatten = xs := by
      rw [← List.flatMap_def, List.flatMap_singleton']
    have heq : (f p).attach.map (fun x => [tr x.val]) = ((f p).map tr).map (fun x => [x]) := by
      simp [List.map_map, Function.comp_def]
    change ((f p).attach.map (fun x => [tr x.val])).flatten.flatten = ((f p).map tr).flatten
    rw [heq, hs]

end AdaptiveTape.InterchangeNativeChartRegroup

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.transposeAtPrefix_bounded
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.prepPrefixTranspose_eq
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.prepPrefixTranspose_poly
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.transposeSpectator_get
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

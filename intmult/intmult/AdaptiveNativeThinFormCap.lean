/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinCap

/-! Exact shapes and tape-size estimates for the local solver inputs and outputs. -/
namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open private thin_eight_mul route_bound from AdaptiveNativeThinCap
noncomputable section
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- Exact thin count: `B.thin = rows B.m / B.m^3` (by definition of `thin`, `B.R = rows B.m`). -/
theorem thin_eq : B.thin = rows B.m / B.m ^ 3 := rfl

/-- `B.thin ≤ rows B.m` since it is a quotient. -/
theorem thin_le_rows : B.thin ≤ rows B.m := Nat.div_le_self _ _

include g hn hp in
/-- From a per-entry cap `cap g.P.d` on both banks of length `B.thin`,
the whole `Checks` value is in the `40 * (rows B.m + 1)^2` budget. -/
private theorem checks_size_le40_of_elem_cap {q : Checks}
    (h1 : q.1.length = B.thin) (h2 : q.2.length = B.thin)
    (he1 : ∀ e ∈ q.1, size e ≤ cap g.P.d)
    (he2 : ∀ e ∈ q.2, size e ≤ cap g.P.d) (hs : p ≤ B.m + 2) :
    size q ≤ 40 * (rows B.m + 1) ^ 2 := by
  have hcap := cap_head_le_rows B g hp hs
  have hsize1 : size q.1 ≤ B.thin * (cap g.P.d + 1) + 1 := by
    have h := size_list_le q.1 (cap g.P.d) (by
      intro i hi
      exact he1 q.1[i] (List.getElem_mem hi))
    rwa [h1] at h
  have hsize2 : size q.2 ≤ B.thin * (cap g.P.d + 1) + 1 := by
    have h := size_list_le q.2 (cap g.P.d) (by
      intro i hi
      exact he2 q.2[i] (List.getElem_mem hi))
    rwa [h2] at h
  have htot : size q ≤ 2 * (B.thin * (cap g.P.d + 1) + 1) + 1 := by
    simp only [size_prod]
    omega
  refine htot.trans ?_
  exact route_bound B.thin (cap g.P.d + 1) (rows B.m) (thin_eight_mul B) (by omega)

/-! ## The spatial pair `(residueBuffer (B.spatial hn x r d),
    residueBuffer (B.spatial hn y r d))` -/

/-- Exact length of each spatial bank: `B.R = rows B.m` records. -/
theorem spatial_pair_length (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    (residueBuffer (B.spatial hn x r d)).length = rows B.m ∧
    (residueBuffer (B.spatial hn y r d)).length = rows B.m :=
  ⟨residueBuffer_length _, residueBuffer_length _⟩

/-- Each spatial record is a singleton, and its unique word
`Carry.born _` has length `≤ Nat.clog 2 B.m + 3` under `p ≤ B.m + 2`
(`born_length_le_clog`, `ZMod.val_lt`). -/
theorem spatial_pair_entry_length_le (hs : p ≤ B.m + 2)
    (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    (∀ w ∈ residueBuffer (B.spatial hn x r d), w.length = 1 ∧
      ∀ v ∈ w, v.length ≤ Nat.clog 2 B.m + 3) ∧
    (∀ w ∈ residueBuffer (B.spatial hn y r d), w.length = 1 ∧
      ∀ v ∈ w, v.length ≤ Nat.clog 2 B.m + 3) := by
  have key : ∀ z : Fin B.R → ZMod p, ∀ w ∈ residueBuffer z,
      w.length = 1 ∧ ∀ v ∈ w, v.length ≤ Nat.clog 2 B.m + 3 := by
    intro z w hw
    have hlen : w.length = 1 := residueBuffer_record_length z hw
    refine ⟨hlen, ?_⟩
    intro v hv
    simp only [residueBuffer, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    simp only [List.mem_singleton] at hv
    rw [hv]
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    haveI : NeZero p := ⟨hp0.ne'⟩
    exact born_length_le_clog B.arity hs (ZMod.val_lt (z i)).le
  exact ⟨fun w hw => key _ w hw, fun w hw => key _ w hw⟩

/-- The spatial pair is within the `40 * (rows B.m + 1)^2` budget:
each bank has `rows B.m` singleton records whose words have length
`≤ Nat.clog 2 B.m + 3 ≤ rows B.m + 3`, hence each bank is at most
`rows B.m * (2 * (rows B.m + 3) + 2) + 1`, and the pair is bounded by
`40 * (rows B.m + 1)^2` (the same arithmetic as `payload_size`). -/
theorem spatial_pair_size_le40 (hs : p ≤ B.m + 2)
    (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    size (residueBuffer (B.spatial hn x r d),
      residueBuffer (B.spatial hn y r d)) ≤ 40 * (rows B.m + 1) ^ 2 := by
  have key : ∀ z : Fin B.R → ZMod p,
      size (residueBuffer z) ≤ rows B.m * (2 * (Nat.clog 2 B.m + 3) + 4) + 1 := by
    intro z
    have h := size_list_le (residueBuffer z) (2 * (Nat.clog 2 B.m + 3) + 3) (by
      intro i hi
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (show (residueBuffer z)[i] ∈
        List.ofFn (fun i => [Carry.born (z i).val]) from List.getElem_mem hi)
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      haveI : NeZero p := ⟨hp0.ne'⟩
      have hb : (Carry.born (z j).val).length ≤ Nat.clog 2 B.m + 3 :=
        born_length_le_clog B.arity hs (ZMod.val_lt (z j)).le
      have hget : (residueBuffer z)[i] = [Carry.born (z j).val] := hj.symm
      show size (residueBuffer z)[i] ≤ _
      rw [hget]
      have hsz : size [Carry.born (z j).val] = 2 * (Carry.born (z j).val).length + 3 := by
        simp [size_cons, size_nil, size_word]
      rw [hsz]
      omega)
    rwa [residueBuffer_length] at h
  have ht : Nat.clog 2 B.m ≤ rows B.m := by
    have h1 : Nat.clog 2 B.m ≤ B.m :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
    have h2 : B.m ≤ rows B.m := arity_rows B.arity
    omega
  have h1 := key (B.spatial hn x r d)
  have h2 := key (B.spatial hn y r d)
  simp only [size_prod]
  nlinarith [ht, Nat.zero_le (rows B.m)]

/-! ## Entry caps and lengths for `gridCell` / `applyGrid` (the `form` core) -/

/-- `plusE` is a `mac`, hence capped by `cap d`. -/
private theorem plusE_cap' (d : Header) (x y : E) :
    size (plusE (d, x, y)) ≤ cap d := mac_cap d [true] x y []

/-- `minusE` is a `mac`, hence capped by `cap d`. -/
private theorem minusE_cap' (d : Header) (x y : E) :
    size (minusE (d, x, y)) ≤ cap d := mac_cap d [] x [] y

/-- `sumE` is a `scan` of `plusE`, hence capped by `cap d`. -/
private theorem sumE_cap' (d : Header) (l : List E) :
    size (sumE (d, l)) ≤ cap d :=
  scan_bound (f := fun q : Header × E × E => plusE q) d _ l (cap d)
    (clean_cap d []) (fun a x => plusE_cap' d a x)

/-- `timesE` is a `scan` of `horner` (a `mac`) from `clean`, all length `width d`. -/
private theorem timesE_length' (d : Header) (x y : E) :
    (timesE (d, x, y)).length = width d := by
  have key : ∀ (l : List Word) (acc : E), acc.length = width d →
      (l.foldl (fun a w => horner ((d, x), a, w)) acc).length = width d := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons w l ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (by simp [horner, mac_length])
  unfold timesE scan
  exact key _ _ (clean_length d [])

/-- Entries of `scale` are `timesE` images, hence of length `width d`. -/
private theorem scale_entry_length (d : Header) (z : E) (a : AstraSolve.Row) {e : E}
    (he : e ∈ AstraSolve.scale ((d, z), a)) : e.length = width d := by
  unfold AstraSolve.scale polyPush at he
  simp only [List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  exact timesE_length' _ _ _

/-- `scale` preserves the length of the underlying row. -/
private theorem scale_length (d : Header) (z : E) (a : AstraSolve.Row) :
    (AstraSolve.scale ((d, z), a)).length = a.length := by
  simp [AstraSolve.scale, polyPush]

/-- `plusE`/`minusE` length is `width d` (they are `mac`s). -/
private theorem plusE_length' (d : Header) (x y : E) :
    (plusE (d, x, y)).length = width d := mac_length d [true] x y []

private theorem minusE_length' (d : Header) (x y : E) :
    (minusE (d, x, y)).length = width d := mac_length d [] x [] y

/-- `sumE` length is `width d`. -/
private theorem sumE_length' (d : Header) (l : List E) :
    (sumE (d, l)).length = width d := by
  have key : ∀ (l : List E) (acc : E), acc.length = width d →
      (l.foldl (fun a x => plusE (d, a, x)) acc).length = width d := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons x l ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (by rw [plusE_length'])
  unfold sumE scan
  exact key _ _ (clean_length d [])


/-- Every `gridCell` entry is capped by `cap d`, and has length `width d`:
it is a `sumE` of a `tab` of `timesE` terms. -/
private theorem gridCell_cap_length (p : ApplyArgs) :
    size (gridCell p) ≤ cap p.1.1 ∧ (gridCell p).length = width p.1.1 := by
  exact ⟨sumE_cap' _ _, sumE_length' _ _⟩


/-! ## `B.form hn x y r d` -/

include g hn hp in
theorem form_length (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    ((B.form hn x y) r d).1.length = B.thin ∧
    ((B.form hn x y) r d).2.length = B.thin := by
  have hshape := g.solver.shape_eq B.arity (g.setup hp).root
  unfold form AstraSolve.forward
  rw [hshape]
  simp only [checks, applyPair, applyGrid, tab_tally, List.length_ofFn, tally_length]
  constructor <;> trivial

include g hn hp in
theorem form_entry_length (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.form hn x y) r d).1, e.length = width g.P.d) ∧
    (∀ e ∈ ((B.form hn x y) r d).2, e.length = width g.P.d) := by
  have hshape := g.solver.shape_eq B.arity (g.setup hp).root
  unfold form AstraSolve.forward
  rw [hshape]
  simp only [checks, applyPair, applyGrid, tab_tally, List.mem_ofFn]
  constructor
  · intro e he
    obtain ⟨k, rfl⟩ := he
    exact (gridCell_cap_length _).2
  · intro e he
    obtain ⟨k, rfl⟩ := he
    exact (gridCell_cap_length _).2

include g hn hp in
theorem form_entry_size_le_cap (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.form hn x y) r d).1, size e ≤ cap g.P.d) ∧
    (∀ e ∈ ((B.form hn x y) r d).2, size e ≤ cap g.P.d) := by
  have hshape := g.solver.shape_eq B.arity (g.setup hp).root
  unfold form AstraSolve.forward
  rw [hshape]
  simp only [checks, applyPair, applyGrid, tab_tally, List.mem_ofFn]
  constructor
  · intro e he
    obtain ⟨k, rfl⟩ := he
    exact (gridCell_cap_length _).1
  · intro e he
    obtain ⟨k, rfl⟩ := he
    exact (gridCell_cap_length _).1

include g hn hp in
theorem form_size_le40 (hs : p ≤ B.m + 2) (x y : Fin n → ZMod p)
    (r : Fin B.span) (d : Fin B.S) :
    size ((B.form hn x y) r d) ≤ 40 * (rows B.m + 1) ^ 2 := by
  obtain ⟨hl1, hl2⟩ := form_length B hn g hp x y r d
  obtain ⟨he1, he2⟩ := form_entry_size_le_cap B hn g hp x y r d
  exact checks_size_le40_of_elem_cap B hn g hp hl1 hl2 he1 he2 hs

include g hn hp in
/-- Tight individual entry bound for `form`: polylogarithmic in `B.m`. -/
theorem form_entry_size_le_clog (hs : p ≤ B.m + 2) (x y : Fin n → ZMod p)
    (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.form hn x y) r d).1, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) ∧
    (∀ e ∈ ((B.form hn x y) r d).2, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) := by
  obtain ⟨h1, h2⟩ := form_entry_size_le_cap B hn g hp x y r d
  have hc := cap_head_le_clog B g hs
  exact ⟨fun e he => (h1 e he).trans hc, fun e he => (h2 e he).trans hc⟩

/-! ## Entry caps for `solve`/`core` (the `decode` core) -/

/-- Every `diagCell` entry is capped by `cap d`: it is built from
`timesE`, `minusE`, `plusE`, and `invE = powE`. -/
private theorem diagCell_cap (q : DiagArgs) :
    size (diagCell q) ≤ cap q.1.1 := by
  unfold diagCell
  exact timesE_cap _ _ _

/-- `scale` entries are `timesE` images, hence capped by `cap d`. -/
private theorem scale_entry_cap (d : Header) (z : E) (a : AstraSolve.Row) {e : E}
    (he : e ∈ AstraSolve.scale ((d, z), a)) : size e ≤ cap d := by
  unfold AstraSolve.scale polyPush at he
  simp only [List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  exact timesE_cap _ _ _

include g hn hp in
/-- After rewriting the context, the stamp count is `B.thin`.  This is
the single arithmetic input needed for both `decode` length theorems. -/
private theorem stamp_count_eq (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (stamp (((AstraSolve.Setup.context p B.m).1.1,
      List.ofFn g.solver.encodedNode), AstraSolve.signs (B.swaps.sign d),
      NativeGood.table B.m)).1.2.2 = tally B.thin := by
  have hζ : IsPrimitiveRoot (-1 : Extension p B.m) 2 := (g.setup hp).root
  have hctx := g.solver.context_eq B.arity hζ
  have htable : (NativeGood.table B.m).length = rows B.m :=
    (AstraSolve.packetRows B.arity hζ (B.swaps.sign d) (fun _ => 0)).length
  have hsigns : ruler (AstraSolve.signs (B.swaps.sign d)) = tally B.m :=
    ruler_ofFn _
  simp only [stamp]
  have hruler : ruler (NativeGood.table B.m) = tally (rows B.m) := by
    simp [ruler, tally, htable]
  rw [hsigns, hruler, checkCount_eq]

/-- Length of a `tab` over an arbitrary tally. -/
private theorem tab_length' {A B' : Type} (f : A × Tally → B') (a : A) (t : Tally) :
    (tab f (a, t)).length = t.length := by simp [tab, polyPush]

/-- `solve` output length: first bank is `applyGrid` over `tally s`,
second is `scale` of the first, where `s` is the stamp count. -/
private theorem solve_length (q : Input) :
    (solve q).1.length = q.1.1.2.2.length ∧
    (solve q).2.length = q.1.1.2.2.length := by
  unfold solve core applyGrid
  refine ⟨tab_length' _ _ _, ?_⟩
  rw [scale_length, tab_length']

include g hn hp in
theorem decode_length (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    ((B.decode p a) r d).1.length = B.thin ∧
    ((B.decode p a) r d).2.length = B.thin := by
  have hζ : IsPrimitiveRoot (-1 : Extension p B.m) 2 := (g.setup hp).root
  have hctx := g.solver.context_eq B.arity hζ
  have h := solve_length (stamp ((g.P.d, List.ofFn g.solver.encodedNode),
    AstraSolve.signs (B.swaps.sign d), NativeGood.table B.m), a r d)
  have hc := stamp_count_eq B hn g hp a r d
  have hc2 : (stamp ((g.P.d, List.ofFn g.solver.encodedNode),
      AstraSolve.signs (B.swaps.sign d), NativeGood.table B.m)).1.2.2 = tally B.thin := by
    rw [← context_head B g hp]
    exact hc
  rw [hc2] at h
  simp only [tally_length] at h
  unfold decode AstraSolve.recover
  rw [hctx]
  exact h

include g hn hp in
theorem decode_entry_length (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.decode p a) r d).1, e.length = width g.P.d) ∧
    (∀ e ∈ ((B.decode p a) r d).2, e.length = width g.P.d) := by
  have hζ : IsPrimitiveRoot (-1 : Extension p B.m) 2 := (g.setup hp).root
  have hctx := g.solver.context_eq B.arity hζ
  have hhead := context_head B g hp
  unfold decode AstraSolve.recover
  rw [hctx]
  simp only [solve, core]
  constructor
  · intro e he
    simp only [applyGrid, tab, polyPush, List.mem_map] at he
    obtain ⟨k, _, rfl⟩ := he
    exact (gridCell_cap_length _).2
  · intro e he
    exact scale_entry_length _ _ _ he

include g hn hp in
theorem decode_entry_size_le_cap (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.decode p a) r d).1, size e ≤ cap g.P.d) ∧
    (∀ e ∈ ((B.decode p a) r d).2, size e ≤ cap g.P.d) := by
  have hζ : IsPrimitiveRoot (-1 : Extension p B.m) 2 := (g.setup hp).root
  have hctx := g.solver.context_eq B.arity hζ
  have hhead := context_head B g hp
  unfold decode AstraSolve.recover
  rw [hctx]
  simp only [solve, core]
  constructor
  · intro e he
    simp only [applyGrid, tab, polyPush, List.mem_map] at he
    obtain ⟨k, _, rfl⟩ := he
    exact (gridCell_cap_length _).1
  · intro e he
    exact scale_entry_cap _ _ _ he

include g hn hp in
theorem decode_size_le40 (hs : p ≤ B.m + 2) (a : B.Sheet)
    (r : Fin B.span) (d : Fin B.S) :
    size ((B.decode p a) r d) ≤ 40 * (rows B.m + 1) ^ 2 := by
  obtain ⟨hl1, hl2⟩ := decode_length B hn g hp a r d
  obtain ⟨he1, he2⟩ := decode_entry_size_le_cap B hn g hp a r d
  exact checks_size_le40_of_elem_cap B hn g hp hl1 hl2 he1 he2 hs

include g hn hp in
theorem decode_entry_size_le_clog (hs : p ≤ B.m + 2) (a : B.Sheet)
    (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ ((B.decode p a) r d).1, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) ∧
    (∀ e ∈ ((B.decode p a) r d).2, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) := by
  obtain ⟨h1, h2⟩ := decode_entry_size_le_cap B hn g hp a r d
  have hc := cap_head_le_clog B g hs
  exact ⟨fun e he => (h1 e he).trans hc, fun e he => (h2 e he).trans hc⟩

#print axioms spatial_pair_size_le40
#print axioms spatial_pair_length
#print axioms form_size_le40
#print axioms form_length
#print axioms form_entry_size_le_clog
#print axioms decode_size_le40
#print axioms decode_length
#print axioms decode_entry_size_le_clog
#print axioms thin_eq
#print axioms thin_le_rows

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-! # Exact thin-fold trajectories for the inward and outward check scans

`inward` applies the routes in reverse list order (it recurses to the tail
first), while `outward` applies them in list order.  Both are therefore a
left fold of `AstraSolve.route` steps over a list of tagged directions
`(direction, Q)`: `false` for inward, `true` for outward.  The trajectory
below is that fold made explicit as a list of states of length
`ops.length + 1`, starting at the input state, whose successive entries are
related by `getElem` successor steps `route … Qᵢ prev`, ending at
`inward`/`outward`, with every non-start entry bounded by `route_cap`.
No downstream (Walsh-visit) import is used. -/

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

variable {S : ℕ} {d : Header} {s : ℕ}

/-- A tagged route direction: a Boolean direction (`false` = inward,
`true` = outward) together with the swap `Q`. -/
abbrev Tagged (S : ℕ) := Bool × (Fin S → Fin S)

/-- The explicit state trajectory of a tagged list of route steps:
start at `a`, then apply `route` for each tag in order. -/
def taggedTraj {S : ℕ} (d : Header) (s : ℕ) :
    List (Tagged S) → (Fin S → Checks) → List (Fin S → Checks)
  | [], a => [a]
  | t :: ts, a => a :: taggedTraj d s ts (route d s t.1 t.2 a)

/-- Inward tags: reverse order, direction `false`. -/
def inTags {S : ℕ} (qs : List (Fin S → Fin S)) : List (Tagged S) :=
  qs.reverse.map (fun Q => (false, Q))

/-- Outward tags: list order, direction `true`. -/
def outTags {S : ℕ} (qs : List (Fin S → Fin S)) : List (Tagged S) :=
  qs.map (fun Q => (true, Q))

/-- Exact inward trajectory. -/
def inTraj {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) : List (Fin S → Checks) :=
  taggedTraj d s (inTags qs) a

/-- Exact outward trajectory. -/
def outTraj {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) : List (Fin S → Checks) :=
  taggedTraj d s (outTags qs) a

theorem taggedTraj_length {S : ℕ} (d : Header) (s : ℕ)
    (tags : List (Tagged S)) (a : Fin S → Checks) :
    (taggedTraj d s tags a).length = tags.length + 1 := by
  induction tags generalizing a with
  | nil => rfl
  | cons t ts ih => simp only [taggedTraj, List.length_cons]; rw [ih]

theorem inTags_length {S : ℕ} (qs : List (Fin S → Fin S)) :
    (inTags qs).length = qs.length := by simp [inTags]

theorem outTags_length {S : ℕ} (qs : List (Fin S → Fin S)) :
    (outTags qs).length = qs.length := by simp [outTags]

theorem inTraj_length {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) :
    (inTraj d s qs a).length = qs.length + 1 := by
  simp only [inTraj, taggedTraj_length, inTags_length]

theorem outTraj_length {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) :
    (outTraj d s qs a).length = qs.length + 1 := by
  simp only [outTraj, taggedTraj_length, outTags_length]

theorem taggedTraj_start {S : ℕ} (d : Header) (s : ℕ)
    (tags : List (Tagged S)) (a : Fin S → Checks)
    (h : 0 < (taggedTraj d s tags a).length) :
    (taggedTraj d s tags a)[0]'h = a := by
  cases tags with
  | nil => rfl
  | cons t ts => simp [taggedTraj]

/-- Successor step: entry `i+1` is `route` applied, with the `i`-th tagged
pair `(direction, Q)`, to entry `i`. -/
theorem taggedTraj_step {S : ℕ} (d : Header) (s : ℕ)
    (tags : List (Tagged S)) (a : Fin S → Checks) (i : ℕ)
    (hi : i < tags.length)
    (h1 : i + 1 < (taggedTraj d s tags a).length)
    (h0 : i < (taggedTraj d s tags a).length) :
    (taggedTraj d s tags a)[i + 1]'h1 =
      route d s (tags[i]'hi).1 (tags[i]'hi).2 ((taggedTraj d s tags a)[i]'h0) := by
  induction tags generalizing a i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => exact taggedTraj_start d s ts (route d s t.1 t.2 a) (by simp [taggedTraj, taggedTraj_length])
    | succ k =>
      have hk : k < ts.length := by simpa using hi
      have h1' : k + 1 < (taggedTraj d s ts (route d s t.1 t.2 a)).length := by
        simpa [taggedTraj] using h1
      have h0' : k < (taggedTraj d s ts (route d s t.1 t.2 a)).length := by
        simpa [taggedTraj] using h0
      have := ih (a := route d s t.1 t.2 a) (i := k) hk h1' h0'
      simpa [taggedTraj] using this

/-- The last entry is the left fold of the tagged routes. -/
theorem taggedTraj_final {S : ℕ} (d : Header) (s : ℕ)
    (tags : List (Tagged S)) (a : Fin S → Checks)
    (h : tags.length < (taggedTraj d s tags a).length) :
    (taggedTraj d s tags a)[tags.length]'h =
      tags.foldl (fun acc t => route d s t.1 t.2 acc) a := by
  induction tags generalizing a with
  | nil => rfl
  | cons t ts ih =>
    have h' : ts.length <
        (taggedTraj d s ts (route d s t.1 t.2 a)).length := by
      simpa [taggedTraj] using h
    have := ih (a := route d s t.1 t.2 a) h'
    simpa [taggedTraj] using this

theorem foldl_route_false_reverse {S : ℕ} (d : Header) (s : ℕ)
    (qs : List (Fin S → Fin S)) (a : Fin S → Checks) :
    qs.reverse.foldl (fun acc Q => route d s false Q acc) a = inward d s qs a := by
  induction qs generalizing a with
  | nil => rfl
  | cons Q qs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

theorem foldl_route_true {S : ℕ} (d : Header) (s : ℕ)
    (qs : List (Fin S → Fin S)) (a : Fin S → Checks) :
    qs.foldl (fun acc Q => route d s true Q acc) a = outward d s qs a := by
  induction qs generalizing a with
  | nil => rfl
  | cons Q qs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rfl

theorem inTraj_final {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) (h : qs.length < (inTraj d s qs a).length) :
    (inTraj d s qs a)[qs.length]'h = inward d s qs a := by
  have hlen : (inTags qs).length = qs.length := inTags_length qs
  have hf := taggedTraj_final d s (inTags qs) a (h := by
    have := taggedTraj_length d s (inTags qs) a
    omega)
  simp only [hlen] at hf
  simpa only [inTraj, inTags, List.foldl_map, foldl_route_false_reverse] using hf

theorem outTraj_final {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) (h : qs.length < (outTraj d s qs a).length) :
    (outTraj d s qs a)[qs.length]'h = outward d s qs a := by
  have hlen : (outTags qs).length = qs.length := outTags_length qs
  have hf := taggedTraj_final d s (outTags qs) a (h := by
    have := taggedTraj_length d s (outTags qs) a
    omega)
  simp only [hlen] at hf
  simpa only [outTraj, outTags, List.foldl_map, foldl_route_true] using hf

/-- Every non-start entry of a tagged trajectory is a `route` output, hence
obeys the `route_cap` size bound at every sheet index. -/
theorem taggedTraj_size {S : ℕ} (d : Header) (s : ℕ)
    (tags : List (Tagged S)) (a : Fin S → Checks) (i : ℕ)
    (hi0 : 0 < i) (hi : i < (taggedTraj d s tags a).length) (j : Fin S) :
    size (((taggedTraj d s tags a)[i]'hi) j) ≤ 2 * (s * (cap d + 1) + 1) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi0)
  have hk : k < tags.length := by
    have hlen := taggedTraj_length d s tags a
    omega
  have h0 : k < (taggedTraj d s tags a).length := by
    have hlen := taggedTraj_length d s tags a
    omega
  rw [taggedTraj_step d s tags a k hk hi h0]
  exact route_cap d s (tags[k]'hk).1 (tags[k]'hk).2 _ j

theorem inTraj_size {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) (i : ℕ)
    (hi0 : 0 < i) (hi : i < (inTraj d s qs a).length) (j : Fin S) :
    size (((inTraj d s qs a)[i]'hi) j) ≤ 2 * (s * (cap d + 1) + 1) + 1 :=
  taggedTraj_size d s (inTags qs) a i hi0 hi j

theorem outTraj_size {S : ℕ} (d : Header) (s : ℕ) (qs : List (Fin S → Fin S))
    (a : Fin S → Checks) (i : ℕ)
    (hi0 : 0 < i) (hi : i < (outTraj d s qs a).length) (j : Fin S) :
    size (((outTraj d s qs a)[i]'hi) j) ≤ 2 * (s * (cap d + 1) + 1) + 1 :=
  taggedTraj_size d s (outTags qs) a i hi0 hi j

/-! ### Specialisation to the thin sheet checks -/

/-- The thin inward trajectory at sheet row `r`. -/
def thinInTraj (p : ℕ) (a : B.Sheet) (r : Fin B.span) : List (Fin B.S → Checks) :=
  inTraj (AstraSolve.Setup.context p B.m).1.1 B.thin B.swaps.ops (a r)

/-- The thin outward trajectory at sheet row `r`. -/
def thinOutTraj (p : ℕ) (a : B.Sheet) (r : Fin B.span) : List (Fin B.S → Checks) :=
  outTraj (AstraSolve.Setup.context p B.m).1.1 B.thin B.swaps.ops (a r)

theorem thinInTraj_length (a : B.Sheet) (r : Fin B.span) :
    (B.thinInTraj p a r).length = B.swaps.ops.length + 1 :=
  inTraj_length _ _ _ _

theorem thinOutTraj_length (a : B.Sheet) (r : Fin B.span) :
    (B.thinOutTraj p a r).length = B.swaps.ops.length + 1 :=
  outTraj_length _ _ _ _

theorem thinInTraj_start (a : B.Sheet) (r : Fin B.span)
    (h : 0 < (B.thinInTraj p a r).length) :
    (B.thinInTraj p a r)[0]'h = a r :=
  taggedTraj_start _ _ _ _ h

theorem thinOutTraj_start (a : B.Sheet) (r : Fin B.span)
    (h : 0 < (B.thinOutTraj p a r).length) :
    (B.thinOutTraj p a r)[0]'h = a r :=
  taggedTraj_start _ _ _ _ h

theorem thinInTraj_final (a : B.Sheet) (r : Fin B.span)
    (h : B.swaps.ops.length < (B.thinInTraj p a r).length) :
    (B.thinInTraj p a r)[B.swaps.ops.length]'h = B.inCheck p a r :=
  inTraj_final _ _ _ _ h

theorem thinOutTraj_final (a : B.Sheet) (r : Fin B.span)
    (h : B.swaps.ops.length < (B.thinOutTraj p a r).length) :
    (B.thinOutTraj p a r)[B.swaps.ops.length]'h = B.outCheck p a r :=
  outTraj_final _ _ _ _ h

/-- Ordered inward callbacks: successor entry `i+1` is the route for the
`i`-th reversed swap, applied to entry `i`, pointwise. -/
theorem thinInTraj_step (a : B.Sheet) (r : Fin B.span) (i : ℕ)
    (hi : i < B.swaps.ops.length)
    (h1 : i + 1 < (B.thinInTraj p a r).length)
    (h0 : i < (B.thinInTraj p a r).length) (j : Fin B.S) :
    ((B.thinInTraj p a r)[i + 1]'h1) j =
      route (AstraSolve.Setup.context p B.m).1.1 B.thin false
        (B.swaps.ops.reverse[i]'(by simpa using hi))
        ((B.thinInTraj p a r)[i]'h0) j := by
  have hstep := taggedTraj_step (AstraSolve.Setup.context p B.m).1.1 B.thin
    (inTags B.swaps.ops) (a r) i (by simpa [inTags_length] using hi) h1 h0
  have htag : (inTags B.swaps.ops)[i]'(by simpa [inTags_length] using hi) =
      (false, B.swaps.ops.reverse[i]'(by simpa using hi)) := by
    simp [inTags]
  rw [htag] at hstep
  exact congrFun hstep j

/-- Ordered outward callbacks: successor entry `i+1` is the route for the
`i`-th swap, applied to entry `i`, pointwise. -/
theorem thinOutTraj_step (a : B.Sheet) (r : Fin B.span) (i : ℕ)
    (hi : i < B.swaps.ops.length)
    (h1 : i + 1 < (B.thinOutTraj p a r).length)
    (h0 : i < (B.thinOutTraj p a r).length) (j : Fin B.S) :
    ((B.thinOutTraj p a r)[i + 1]'h1) j =
      route (AstraSolve.Setup.context p B.m).1.1 B.thin true
        (B.swaps.ops[i]'hi)
        ((B.thinOutTraj p a r)[i]'h0) j := by
  have hstep := taggedTraj_step (AstraSolve.Setup.context p B.m).1.1 B.thin
    (outTags B.swaps.ops) (a r) i (by simpa [outTags_length] using hi) h1 h0
  have htag : (outTags B.swaps.ops)[i]'(by simpa [outTags_length] using hi) =
      (true, B.swaps.ops[i]'hi) := by
    simp [outTags]
  rw [htag] at hstep
  exact congrFun hstep j

theorem thinInTraj_size (a : B.Sheet) (r : Fin B.span) (i : ℕ)
    (hi0 : 0 < i) (hi : i < (B.thinInTraj p a r).length) (j : Fin B.S) :
    size (((B.thinInTraj p a r)[i]'hi) j) ≤
      2 * (B.thin * (cap (AstraSolve.Setup.context p B.m).1.1 + 1) + 1) + 1 :=
  inTraj_size _ _ _ _ i hi0 hi j

theorem thinOutTraj_size (a : B.Sheet) (r : Fin B.span) (i : ℕ)
    (hi0 : 0 < i) (hi : i < (B.thinOutTraj p a r).length) (j : Fin B.S) :
    size (((B.thinOutTraj p a r)[i]'hi) j) ≤
      2 * (B.thin * (cap (AstraSolve.Setup.context p B.m).1.1 + 1) + 1) + 1 :=
  outTraj_size _ _ _ _ i hi0 hi j

#print axioms taggedTraj_step
#print axioms taggedTraj_final
#print axioms taggedTraj_size
#print axioms thinInTraj_final
#print axioms thinOutTraj_final
#print axioms thinInTraj_step
#print axioms thinOutTraj_step
#print axioms thinInTraj_size
#print axioms thinOutTraj_size
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

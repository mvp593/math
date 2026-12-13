/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathTick
import AdaptiveNativeTileLoop

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section

/-- Term state: the modulus word is carried along (so that `addStream`
can be fed `l.p`), together with the two full buffers `x` and `y`. -/
abbrev TermState := Word × Buffer × Buffer

/-- Good term states over limits `l`: the carried word is the modulus
`l.p`, both buffers are full, and `l.w ≥ 1`. -/
def TermGood (l : Limits) (s : TermState) : Prop :=
  s.1 = l.p ∧ Full l s.2.1 ∧ Full l s.2.2 ∧ 1 ≤ l.w

/-- Term inputs at horizon `u`: limits `l`, a list of control paths each
of length at most `u` with every control `Legal l`, and a good term
state. The modulus word `s.1` is part of the state. -/
abbrev TermIn (u : ℕ) := {p : Limits × List (List Control) × TermState //
  (∀ path ∈ p.2.1, path.length ≤ u ∧ ∀ c ∈ path, Legal p.1 c) ∧ TermGood p.1 p.2.2}

/-- All term inputs, with the tile-loop index `I = Limits × ℕ` carried
inside the subtype: `p.1 = (l, u)`, so `u` is not fixed outside the task
and one task works for all `u` simultaneously. -/
abbrev TermInAll := {p : (Limits × ℕ) × List (List Control) × TermState //
  (∀ path ∈ p.2.1, path.length ≤ p.1.2 ∧ ∀ c ∈ path, Legal p.1.1 c)
    ∧ TermGood p.1.1 p.2.2}

/-- The path price is positive, for every `d`. -/
theorem price_pos (d : ℕ) (l : Limits) : 0 < price d l := by
  unfold price; positivity

/-- `l.w ≤ price d l` for `d ≥ 2`: `w ≤ B ≤ B^d ≤ price d l`. -/
theorem w_le_price {d : ℕ} (hd : 2 ≤ d) (l : Limits) : l.w ≤ price d l := by
  have hB : l.w ≤ l.b + l.k + l.w + 2 := by omega
  have hpow : l.b + l.k + l.w + 2 ≤ (l.b + l.k + l.w + 2) ^ d :=
    Nat.le_self_pow (by omega) _
  refine hB.trans (hpow.trans ?_)
  show (l.b + l.k + l.w + 2) ^ d
    ≤ (l.steps + 1) ^ 2 * ((l.n + 1) * (l.b + l.k + l.w + 2) ^ d)
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

/-- A legal control costs at most `200 * price d l` (any `d ≥ 2`), by
`control_size_le` applied to the request with the fake full buffer. -/
theorem legal_control_size_le {d : ℕ} (hd : 2 ≤ d) (l : Limits) {c : Control}
    (hc : Legal l c) : size c ≤ 200 * price d l :=
  control_size_le hd ⟨(l, c, fakeBuffer l), hc, fakeBuffer_full l⟩

/-- **List size estimate.** A control path of length at most `u`, all of
whose controls are legal over `l`, costs at most
`1000 * (u + 1)^2 * price d l`, via `control_size_le` on each control. -/
theorem path_size_le {d : ℕ} (hd : 2 ≤ d) (l : Limits) (u : ℕ) {path : List Control}
    (hlen : path.length ≤ u) (hleg : ∀ c ∈ path, Legal l c) :
    size path ≤ 1000 * ((u + 1) ^ 2 * price d l) := by
  have hP : 1 ≤ price d l := price_pos d l
  have h1 := size_list_le_length_add path
    (fun c hc => legal_control_size_le hd l (hleg c hc))
  have hlen1 : path.length + 1 ≤ (u + 1) * price d l :=
    (by omega : path.length + 1 ≤ u + 1).trans (Nat.le_mul_of_pos_right _ hP)
  have hlen2 : path.length * (200 * price d l) ≤ (u + 1) * (200 * price d l) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsq : u + 1 ≤ (u + 1) ^ 2 :=
    Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) _
  calc size path ≤ path.length + 1 + path.length * (200 * price d l) := h1
    _ ≤ (u + 1) * price d l + (u + 1) * (200 * price d l) :=
        Nat.add_le_add hlen1 hlen2
    _ = (u + 1) * (201 * price d l) := by ring
    _ ≤ (u + 1) ^ 2 * (201 * price d l) := Nat.mul_le_mul_right _ hsq
    _ ≤ (u + 1) ^ 2 * (1000 * price d l) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
    _ = 1000 * ((u + 1) ^ 2 * price d l) := by ring

/-- The carried word costs at most `3 * price d l`: its length is at most
`l.w` (it equals `l.p`, and `l.hp`), via `size_word`. -/
theorem modulus_size_le {d : ℕ} (hd : 2 ≤ d) (l : Limits) {s : TermState}
    (hs : TermGood l s) : size s.1 ≤ 3 * price d l := by
  have hP : 1 ≤ price d l := price_pos d l
  have hw := w_le_price hd l
  rw [size_word, hs.1]
  have := l.hp
  omega

/-- **Term-state size estimate.** A good term state costs at most
`1000 * (u + 1)^2 * price d l` for every `u`: the modulus word costs at
most `3 * price` and each full buffer at most `200 * price`
(`buffer_size_le`). -/
theorem termState_size_le {d : ℕ} (hd : 2 ≤ d) (l : Limits) (u : ℕ) {s : TermState}
    (hs : TermGood l s) : size s ≤ 1000 * ((u + 1) ^ 2 * price d l) := by
  have hP : 1 ≤ price d l := price_pos d l
  have hmod := modulus_size_le hd l hs
  have hx := buffer_size_le hd l hs.2.1
  have hy := buffer_size_le hd l hs.2.2.1
  have hsq : 1 ≤ (u + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hsize : size s = size s.1 + (size s.2.1 + size s.2.2 + 1) + 1 := by
    rw [size_prod, size_prod]
  calc size s = size s.1 + (size s.2.1 + size s.2.2 + 1) + 1 := hsize
    _ ≤ 3 * price d l + (200 * price d l + 200 * price d l + 1) + 1 := by omega
    _ ≤ 1000 * ((u + 1) ^ 2 * price d l) := by
        have h1 : (u + 1) ^ 2 * price d l ≥ price d l := by
          calc price d l = 1 * price d l := (one_mul _).symm
            _ ≤ (u + 1) ^ 2 * price d l := Nat.mul_le_mul_right _ hsq
        have h2 : 1000 * ((u + 1) ^ 2 * price d l) ≥ 1000 * price d l :=
          Nat.mul_le_mul_left _ h1
        omega

/-- Preservation of `TermGood` along a whole legal path list. -/
theorem termGood_runStages {f : List Control → TermState → TermState}
    (hpres : ∀ (l : Limits) (path : List Control) (s : TermState),
      (∀ c ∈ path, Legal l c) → TermGood l s → TermGood l (f path s))
    (l : Limits) (paths : List (List Control)) (s : TermState)
    (hleg : ∀ path ∈ paths, ∀ c ∈ path, Legal l c) (hs : TermGood l s) :
    TermGood l (runStages f paths s) := by
  induction paths generalizing s with
  | nil => exact hs
  | cons path paths ih =>
    have htail : ∀ q ∈ paths, ∀ c ∈ q, Legal l c :=
      fun q hq => hleg q (List.mem_cons_of_mem path hq)
    exact ih _ htail (hpres l path s (hleg path (by simp)) hs)

/-- **Uniform term scope.** Let `f` send a control path and a term state
to a term state, preserving `TermGood` along legal paths, and assume one
step of `f` is a uniform `BoundedTask` priced by `(u + 1)^2 * price d l`
(for some fixed `d ≥ 2`), uniformly in `l` and `u`. Then there is a
single uniform constant `A` such that the one task over `TermInAll`
(the tile-loop index is the pair `(l, u)`, carried inside the subtype,
so `u` is *not* fixed outside the `BoundedTask` and the constant from
`tileLoop_bounded` is uniform in both `l` and `u`),
`send (paths, s) ↦ send (runStages f paths s)`, is a `BoundedTask`
priced by `A * (paths.length + 1)^2 * (u + 1)^2 * price d l` on both
clocks. -/
theorem termScope_bounded {d : ℕ} (hd : 2 ≤ d)
    (f : List Control → TermState → TermState)
    (hpres : ∀ (l : Limits) (path : List Control) (s : TermState),
      (∀ c ∈ path, Legal l c) → TermGood l s → TermGood l (f path s))
    (hstep : BoundedTask
      (fun p : {p : (Limits × ℕ) × List Control × TermState //
          (p.2.1.length ≤ p.1.2 ∧ ∀ c ∈ p.2.1, Legal p.1.1 c)
            ∧ TermGood p.1.1 p.2.2} =>
        (p.val.1.2 + 1) ^ 2 * price d p.val.1.1)
      (fun p : {p : (Limits × ℕ) × List Control × TermState //
          (p.2.1.length ≤ p.1.2 ∧ ∀ c ∈ p.2.1, Legal p.1.1 c)
            ∧ TermGood p.1.1 p.2.2} =>
        (p.val.1.2 + 1) ^ 2 * price d p.val.1.1)
      (fun p => send p.val.2)
      (fun p => send (f p.val.2.1 p.val.2.2))) :
    ∃ A : ℕ, BoundedTask
      (fun p : TermInAll =>
        A * (p.val.2.1.length + 1) ^ 2 * (p.val.1.2 + 1) ^ 2 * price d p.val.1.1)
      (fun p : TermInAll =>
        A * (p.val.2.1.length + 1) ^ 2 * (p.val.1.2 + 1) ^ 2 * price d p.val.1.1)
      (fun p => send p.val.2)
      (fun p => send (runStages f p.val.2.1 p.val.2.2)) := by
  -- One-step task repriced at `1000 * (u+1)^2 * price d l`, over the
  -- tile-loop index `I = Limits × ℕ` (so `A` below is uniform in `l, u`).
  have hone : BoundedTask
      (fun p : {p : (Limits × ℕ) × List Control × TermState //
          (p.2.1.length ≤ p.1.2 ∧ ∀ c ∈ p.2.1, Legal p.1.1 c)
            ∧ TermGood p.1.1 p.2.2} =>
        1000 * ((p.val.1.2 + 1) ^ 2 * price d p.val.1.1))
      (fun p : {p : (Limits × ℕ) × List Control × TermState //
          (p.2.1.length ≤ p.1.2 ∧ ∀ c ∈ p.2.1, Legal p.1.1 c)
            ∧ TermGood p.1.1 p.2.2} =>
        1000 * ((p.val.1.2 + 1) ^ 2 * price d p.val.1.1))
      (fun p => send p.val.2)
      (fun p => send (f p.val.2.1 p.val.2.2)) :=
    hstep.mono
      (fun p => Nat.le_mul_of_pos_left _ (by norm_num))
      (fun p => Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨K, hloop⟩ := AdaptiveTape.NativeTileLoop.tileLoop_bounded
    (fun lu : Limits × ℕ => 1000 * ((lu.2 + 1) ^ 2 * price d lu.1))
    (fun lu => TermGood lu.1)
    (fun lu path => path.length ≤ lu.2 ∧ ∀ c ∈ path, Legal lu.1 c)
    (fun p => f p.1 p.2)
    (fun lu path s hpath hs => hpres lu.1 path s hpath.2 hs)
    (fun lu s hs => termState_size_le hd lu.1 lu.2 hs)
    (fun lu path hpath => path_size_le hd lu.1 lu.2 hpath.1 hpath.2)
    hone
  -- `hloop` is already over `TermInAll` (the index `(l, u)` is inside);
  -- just reprice `1000 * X + 1 ≤ 1001 * X`.
  refine ⟨1001 * K, hloop.mono (fun p => ?_) (fun p => ?_)⟩ <;>
    · have hX : 1 ≤ (p.val.1.2 + 1) ^ 2 * price d p.val.1.1 :=
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity)
          (Nat.pos_iff_ne_zero.mp (price_pos d p.val.1.1)))
      calc K * (p.val.2.1.length + 1) ^ 2
            * (1000 * ((p.val.1.2 + 1) ^ 2 * price d p.val.1.1) + 1)
          ≤ K * (p.val.2.1.length + 1) ^ 2
            * (1001 * ((p.val.1.2 + 1) ^ 2 * price d p.val.1.1)) := by
            exact Nat.mul_le_mul_left _ (by omega)
        _ = (1001 * K) * (p.val.2.1.length + 1) ^ 2 * (p.val.1.2 + 1) ^ 2
            * price d p.val.1.1 := by ring

#print axioms termScope_bounded
#print axioms path_size_le
#print axioms termState_size_le
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

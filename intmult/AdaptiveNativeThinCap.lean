/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeSlimShape
import AdaptiveNativeSlimSizes

/-! # Explicit thin check caps (handoff chapters 03–04)

`AdaptiveNativeSlimShape` gives, for every sheet and spatial pair, the route
cap `size ≤ 2 * (thin * (cap ctx + 1) + 1) + 1` where
`ctx = (AstraSolve.Setup.context p B.m).1.1`.  Via `g.solver.context_eq`
(chapters 03–04: the context supplied once per arity is the generated solver
presentation) `ctx = g.P.d`, so the cap is `cap g.P.d`, and every individual
check element produced by a `gateCell` has `size ≤ cap g.P.d`.

The numerical bound `40 * (rows B.m + 1)^2` and the polylogarithmic element
bound are *conditional* on the small-prime hypothesis `hs : p ≤ B.m + 2`
(the hypothesis `Request.small` in `AdaptiveNativeSlimTask`'s setting):
without it `g.P.d.1 = Carry.born p` can have length arbitrarily large
compared with `clog m` (take `m = 2` and a prime `p` of huge bit length,
which forces width `1` but huge `cap`), so no bound in `rows B.m` alone can
hold.  Under `hs`, `AdaptiveNativeSlimSizes` bounds the prime word and the
width by polynomials in `Nat.clog 2 B.m`, and `(clog m + 2)^3 ≤ rows m`
makes `cap g.P.d ≤ 25 * rows B.m`, whence the `40 * (rows B.m + 1)^2` bound
using `8 * thin ≤ rows B.m`.
-/

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits

noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

private theorem swaps_ops_ne_nil : B.swaps.ops ≠ [] := by
  intro h
  have hl : B.swaps.ops.length = B.m := by simp [Swaps.ops]
  rw [h] at hl
  simp at hl
  have := B.arity
  omega

-- The header in the generated context is the generated presentation header. -/
include hp in
theorem context_head : (AstraSolve.Setup.context p B.m).1.1 = g.P.d := by
  have h := g.solver.context_eq B.arity (g.setup hp).root
  rw [h]
  rfl

-- Width and prime-word length of the generated header, under `p ≤ m + 2`. -/
theorem head_width_primeWord_le (hs : p ≤ B.m + 2) :
    width g.P.d ≤ 6 * (Nat.clog 2 B.m) ^ 2 ∧
    g.P.d.1.length ≤ Nat.clog 2 B.m + 3 := by
  have h1 : width g.solver.P.d ≤ 6 * (Nat.clog 2 B.m) ^ 2 :=
    setup_width_le B.arity g.solver
  have h2 : g.solver.P.d.1.length ≤ Nat.clog 2 B.m + 3 :=
    setup_primeWord_length_le B.arity hs g.solver
  exact ⟨h1, h2⟩

/-- Tight polylogarithmic cap of the generated header. -/
theorem cap_head_le_clog (hs : p ≤ B.m + 2) :
    cap g.P.d ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3 := by
  obtain ⟨hw, hl⟩ := head_width_primeWord_le B g hs
  set t := Nat.clog 2 B.m with ht
  have hle : width g.P.d * (2 * g.P.d.1.length + 2) ≤ 24 * (t + 2) ^ 3 := by
    calc width g.P.d * (2 * g.P.d.1.length + 2)
        ≤ (6 * t ^ 2) * (2 * (t + 3) + 2) :=
          Nat.mul_le_mul hw (by omega)
      _ ≤ (6 * (t + 2) ^ 2) * (4 * (t + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
            (by omega)
      _ = 24 * (t + 2) ^ 3 := by ring
  have h1 : (1 : ℕ) ≤ (t + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  unfold cap
  omega

/-- `(clog₂ m + 2)³ ≤ rows m`: exponential dominates the cube. -/
theorem clog_cube_le_rows : (Nat.clog 2 B.m + 2) ^ 3 ≤ rows B.m := by
  set t := Nat.clog 2 B.m with ht
  have htpos : 0 < t := Nat.clog_pos (by norm_num) B.arity
  by_cases ht1 : t = 1
  · show (t + 2) ^ 3 ≤ 2 ^ (t * (6 * t))
    rw [ht1]
    norm_num
  · have ht2 : 2 ≤ t := by omega
    have hsq : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht2
    have hexp : (t + 2) * 3 ≤ t * (6 * t) := by nlinarith [hsq]
    calc (t + 2) ^ 3 ≤ (2 ^ (t + 2)) ^ 3 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
      _ = 2 ^ ((t + 2) * 3) := by rw [← pow_mul]
      _ ≤ 2 ^ (t * (6 * t)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = rows B.m := rfl

include hp in
theorem cap_head_le_rows (hs : p ≤ B.m + 2) :
    cap g.P.d ≤ 25 * rows B.m :=
  (cap_head_le_clog B g hs).trans
    (Nat.mul_le_mul_left 25 (clog_cube_le_rows B))

private theorem thin_eight_mul : 8 * B.thin ≤ rows B.m := by
  have hm3 : 8 ≤ B.m ^ 3 := by
    have h := Nat.pow_le_pow_left B.arity 3
    norm_num at h ⊢
    exact h
  calc 8 * B.thin ≤ B.m ^ 3 * B.thin := Nat.mul_le_mul_right B.thin hm3
    _ = B.thin * B.m ^ 3 := by ring
    _ ≤ rows B.m := Nat.div_mul_le_self _ _

/-- Generic arithmetic step: the route cap with `cap ≤ 25 * rows` and
`8 * thin ≤ rows` is at most `40 * (rows + 1)^2`. -/
private theorem route_bound (T C R : ℕ) (hT : 8 * T ≤ R) (hC : C ≤ 25 * R + 1) :
    2 * (T * C + 1) + 1 ≤ 40 * (R + 1) ^ 2 := by
  have h8 : 8 * (T * C) ≤ R * (25 * R + 1) := by
    calc 8 * (T * C) = (8 * T) * C := by ring
      _ ≤ R * C := Nat.mul_le_mul_right C hT
      _ ≤ R * (25 * R + 1) := Nat.mul_le_mul_left R hC
  have hR2 : R * (25 * R + 1) ≤ 32 * (R + 1) ^ 2 := by
    rw [pow_two]
    nlinarith [Nat.zero_le (R * R), Nat.zero_le R]
  have hTC : T * C ≤ 4 * (R + 1) ^ 2 :=
    Nat.le_of_mul_le_mul_left (by omega : 8 * (T * C) ≤ 8 * (4 * (R + 1) ^ 2)) (by norm_num)
  have hZ : 1 ≤ (R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  omega

-- Explicit cap for `inCheck`, under the small-prime hypothesis. -/
include g hp in
theorem inCheck_size_le40 (hs : p ≤ B.m + 2) (a : B.Sheet) (r : Fin B.span)
    (d : Fin B.S) :
    size (B.inCheck p a r d) ≤ 40 * (rows B.m + 1) ^ 2 := by
  have h := B.inCheck_size_cap (p := p) a r d
  rw [context_head B g hp] at h
  refine h.trans ?_
  exact route_bound B.thin (cap g.P.d + 1) (rows B.m) (thin_eight_mul B)
    (by have := cap_head_le_rows B g hp hs; omega)

-- Explicit cap for `outCheck`, under the small-prime hypothesis. -/
include g hp in
theorem outCheck_size_le40 (hs : p ≤ B.m + 2) (a : B.Sheet) (r : Fin B.span)
    (d : Fin B.S) :
    size (B.outCheck p a r d) ≤ 40 * (rows B.m + 1) ^ 2 := by
  have h := B.outCheck_size_cap (p := p) a r d
  rw [context_head B g hp] at h
  refine h.trans ?_
  exact route_bound B.thin (cap g.P.d + 1) (rows B.m) (thin_eight_mul B)
    (by have := cap_head_le_rows B g hp hs; omega)

-- Unconditional route cap in terms of the generated header (no smallness). -/
include hp in
theorem inCheck_size_cap_generated (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    size (B.inCheck p a r d) ≤
      2 * (B.thin * (cap g.P.d + 1) + 1) + 1 := by
  have h := B.inCheck_size_cap (p := p) a r d
  rwa [context_head B g hp] at h

include hp in
theorem outCheck_size_cap_generated (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    size (B.outCheck p a r d) ≤
      2 * (B.thin * (cap g.P.d + 1) + 1) + 1 := by
  have h := B.outCheck_size_cap (p := p) a r d
  rwa [context_head B g hp] at h

-- Every single gate cell has size at most the header cap. -/
private theorem gateCell_size_le_cap (q : (Gate × AstraSolve.Row × AstraSolve.Row) × Tally) :
    size (gateCell q) ≤ cap q.1.1.1 := by
  obtain ⟨⟨⟨d, b1, b2, b3⟩, x, y⟩, k⟩ := q
  have hh (b : Bool) (z : E) (hz : size z ≤ cap d) :
      size (halve ((d, b), z)) ≤ cap d := by
    cases b
    · exact hz
    · exact timesE_cap _ _ _
  dsimp only [gateCell]
  cases b2
  · cases b3
    · exact clean_cap _ _
    · exact hh _ _ (mac_cap _ _ _ _ _)
  · exact hh _ _ (mac_cap _ _ _ _ _)

private theorem route_elem_size_le_cap {t : ℕ} (d : Header) (s : ℕ) (b : Bool)
    (Q : Fin t → Fin t) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (route d s b Q a i).1, size e ≤ cap d) ∧
    (∀ e ∈ (route d s b Q a i).2, size e ≤ cap d) := by
  constructor
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact gateCell_size_le_cap _
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact gateCell_size_le_cap _

private theorem inward_elem_size_le_cap {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (inward d s qs a i).1, size e ≤ cap d) ∧
    (∀ e ∈ (inward d s qs a i).2, size e ≤ cap d) := by
  obtain ⟨Q, qs, rfl⟩ := List.exists_cons_of_ne_nil hqs
  exact route_elem_size_le_cap d s false Q (inward d s qs a) i

private theorem outward_elem_size_le_cap {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (outward d s qs a i).1, size e ≤ cap d) ∧
    (∀ e ∈ (outward d s qs a i).2, size e ≤ cap d) := by
  induction qs generalizing a with
  | nil => simp at hqs
  | cons Q qs ih =>
    cases qs with
    | nil => simpa [outward] using route_elem_size_le_cap d s true Q a i
    | cons Q' qs' => exact ih (by simp) (route d s true Q a)

-- Unconditional per-element cap for `inCheck`: every entry of both rows is a
-- single gate cell, hence has size at most `cap g.P.d`.
include hp in
theorem inCheck_elem_size_le_cap (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.inCheck p a r d).1, size e ≤ cap g.P.d) ∧
    (∀ e ∈ (B.inCheck p a r d).2, size e ≤ cap g.P.d) := by
  have h := inward_elem_size_le_cap (d := (AstraSolve.Setup.context p B.m).1.1)
    (s := B.thin) B.swaps.ops (swaps_ops_ne_nil B) (a r) d
  rw [context_head B g hp] at h
  unfold inCheck
  rw [context_head B g hp]
  exact h

include hp in
theorem outCheck_elem_size_le_cap (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.outCheck p a r d).1, size e ≤ cap g.P.d) ∧
    (∀ e ∈ (B.outCheck p a r d).2, size e ≤ cap g.P.d) := by
  have h := outward_elem_size_le_cap (d := (AstraSolve.Setup.context p B.m).1.1)
    (s := B.thin) B.swaps.ops (swaps_ops_ne_nil B) (a r) d
  rw [context_head B g hp] at h
  unfold outCheck
  rw [context_head B g hp]
  exact h

-- Tight individual element bound: polylogarithmic in `B.m`.
include g hp in
theorem inCheck_elem_size_le_clog (hs : p ≤ B.m + 2) (a : B.Sheet)
    (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.inCheck p a r d).1, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) ∧
    (∀ e ∈ (B.inCheck p a r d).2, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) := by
  obtain ⟨h1, h2⟩ := inCheck_elem_size_le_cap B g hp a r d
  have hc := cap_head_le_clog B g hs
  exact ⟨fun e he => (h1 e he).trans hc, fun e he => (h2 e he).trans hc⟩

include g hp in
theorem outCheck_elem_size_le_clog (hs : p ≤ B.m + 2) (a : B.Sheet)
    (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.outCheck p a r d).1, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) ∧
    (∀ e ∈ (B.outCheck p a r d).2, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) := by
  obtain ⟨h1, h2⟩ := outCheck_elem_size_le_cap B g hp a r d
  have hc := cap_head_le_clog B g hs
  exact ⟨fun e he => (h1 e he).trans hc, fun e he => (h2 e he).trans hc⟩

#print axioms context_head
#print axioms inCheck_size_le40
#print axioms outCheck_size_le40
#print axioms inCheck_elem_size_le_clog
#print axioms outCheck_elem_size_le_clog

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

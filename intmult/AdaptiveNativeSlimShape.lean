/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-! # Exact shape of the slim check conversions

`B.inCheck p a r d` and `B.outCheck p a r d` are obtained by iterating the
spectral `route` gate over `B.swaps.ops`. That list is nonempty (its length
is `B.m ≥ 2`), so for `inCheck` the outermost operation is a `route`, and
for `outward` the last operation is a `route`. Hence `AstraSolve.route_cap`
applies regardless of the input checks, and every output row is a `tab`
over `tally B.thin`, i.e. has exact length `B.thin`, with every entry of
length `width` of the field header. -/

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- The swap list has length `B.m`, and `B.arity : 2 ≤ B.m`. -/
private theorem swaps_ops_ne_nil : B.swaps.ops ≠ [] := by
  intro h
  have hl : B.swaps.ops.length = B.m := by simp [Swaps.ops]
  rw [h] at hl
  simp at hl
  have := B.arity
  omega

private theorem timesE_length (d : Header) (x y : E) :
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

private theorem gateCell_length (q : (Gate × AstraSolve.Row × AstraSolve.Row) × Tally) :
    (gateCell q).length = width q.1.1.1 := by
  obtain ⟨⟨⟨d, b1, b2, b3⟩, x, y⟩, k⟩ := q
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp [gateCell, halve, plusE, minusE, mac_length, clean_length, timesE_length]

private theorem route_length {t : ℕ} (d : Header) (s : ℕ) (b : Bool)
    (Q : Fin t → Fin t) (a : Fin t → Checks) (i : Fin t) :
    (route d s b Q a i).1.length = s ∧ (route d s b Q a i).2.length = s := by
  constructor <;> simp [route, gate, gateRow]

private theorem route_width {t : ℕ} (d : Header) (s : ℕ) (b : Bool)
    (Q : Fin t → Fin t) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (route d s b Q a i).1, e.length = width d) ∧
    (∀ e ∈ (route d s b Q a i).2, e.length = width d) := by
  constructor
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he; exact gateCell_length _
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he; exact gateCell_length _

private theorem inward_length {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (inward d s qs a i).1.length = s ∧ (inward d s qs a i).2.length = s := by
  obtain ⟨Q, qs, rfl⟩ := List.exists_cons_of_ne_nil hqs
  exact route_length d s false Q (inward d s qs a) i

private theorem inward_width {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (inward d s qs a i).1, e.length = width d) ∧
    (∀ e ∈ (inward d s qs a i).2, e.length = width d) := by
  obtain ⟨Q, qs, rfl⟩ := List.exists_cons_of_ne_nil hqs
  exact route_width d s false Q (inward d s qs a) i

private theorem inward_size_cap {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    size (inward d s qs a i) ≤ 2 * (s * (cap d + 1) + 1) + 1 := by
  obtain ⟨Q, qs, rfl⟩ := List.exists_cons_of_ne_nil hqs
  exact route_cap d s false Q (inward d s qs a) i

private theorem outward_length {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (outward d s qs a i).1.length = s ∧ (outward d s qs a i).2.length = s := by
  induction qs generalizing a with
  | nil => simp at hqs
  | cons Q qs ih =>
    cases qs with
    | nil => simpa [outward] using route_length d s true Q a i
    | cons Q' qs' => exact ih (by simp) (route d s true Q a)

private theorem outward_width {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (outward d s qs a i).1, e.length = width d) ∧
    (∀ e ∈ (outward d s qs a i).2, e.length = width d) := by
  induction qs generalizing a with
  | nil => simp at hqs
  | cons Q qs ih =>
    cases qs with
    | nil => simpa [outward] using route_width d s true Q a i
    | cons Q' qs' => exact ih (by simp) (route d s true Q a)

private theorem outward_size_cap {t : ℕ} {d : Header} {s : ℕ}
    (qs : List (Fin t → Fin t)) (hqs : qs ≠ []) (a : Fin t → Checks) (i : Fin t) :
    size (outward d s qs a i) ≤ 2 * (s * (cap d + 1) + 1) + 1 := by
  induction qs generalizing a with
  | nil => simp at hqs
  | cons Q qs ih =>
    cases qs with
    | nil => simpa [outward] using route_cap d s true Q a i
    | cons Q' qs' => exact ih (by simp) (route d s true Q a)

theorem inCheck_length (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (B.inCheck p a r d).1.length = B.thin ∧
    (B.inCheck p a r d).2.length = B.thin :=
  inward_length B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

theorem inCheck_size_cap (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    size (B.inCheck p a r d) ≤
      2 * (B.thin * (cap (AstraSolve.Setup.context p B.m).1.1 + 1) + 1) + 1 :=
  inward_size_cap B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

theorem inCheck_width (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.inCheck p a r d).1,
      e.length = width (AstraSolve.Setup.context p B.m).1.1) ∧
    (∀ e ∈ (B.inCheck p a r d).2,
      e.length = width (AstraSolve.Setup.context p B.m).1.1) :=
  inward_width B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

theorem outCheck_length (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (B.outCheck p a r d).1.length = B.thin ∧
    (B.outCheck p a r d).2.length = B.thin :=
  outward_length B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

theorem outCheck_size_cap (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    size (B.outCheck p a r d) ≤
      2 * (B.thin * (cap (AstraSolve.Setup.context p B.m).1.1 + 1) + 1) + 1 :=
  outward_size_cap B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

theorem outCheck_width (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    (∀ e ∈ (B.outCheck p a r d).1,
      e.length = width (AstraSolve.Setup.context p B.m).1.1) ∧
    (∀ e ∈ (B.outCheck p a r d).2,
      e.length = width (AstraSolve.Setup.context p B.m).1.1) :=
  outward_width B.swaps.ops (B.swaps_ops_ne_nil) (a r) d

#print axioms inCheck_length
#print axioms inCheck_size_cap
#print axioms inCheck_width
#print axioms outCheck_length
#print axioms outCheck_size_cap
#print axioms outCheck_width

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

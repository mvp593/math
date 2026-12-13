/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBatch

/-!
# Slim total child-volume arithmetic for the native predictor repair

From completion-proof chapters 03 §4 and 04 §2: one check stream has
volume `V_label / R`; exactly `4*m*s` conversion callbacks per label
give `≤ 4 * V_label / m²` (resp. `4*m*s*N*v0/R` across batches with
`s/R ≤ m⁻³`).  Instantiated here on the actual `Batch` geometry of
`AdaptiveNativeAstraFourierBatch`:

* `B.N = B.P * B.R * B.C * B.S = B.span * B.R * B.S` with
  `span = B.P * B.C`, `R = rows B.m`;
* at most `4 * B.m * s` actual calls (a `List α` with arbitrary
  weight `α → ℕ`, no averaging shortcut), where
  `s = B.R / B.m ^ 3`;
* every actual call has weight `≤ D * B.span * B.S`;
* then the total weight times `B.m ^ 2` is `≤ 4 * D * n` given
  `hn : B.N = n`, and each individual call is `≤ D * n` (since
  `s ≤ R` implies the per-call bound `D * B.span * B.S ≤ D * n`
  because `R ≥ 1`).

No downstream or `WalshVisit` imports.
-/
namespace AdaptiveTape.NativeFourier.Batch

variable (B : Batch)

/-- The per-label check count `s = R / m³` (floor division, as in
chapter 03 §4: the bad set has size `≤ s`). -/
abbrev checkCount : ℕ := B.R / B.m ^ 3

/-- `B.N` refactored as `span * R * S`. -/
theorem n_eq : B.N = B.span * B.R * B.S := by
  simp only [N, span]
  ring

/-- `B.m ^ 3 * s ≤ B.R`, by `Nat.div_mul_le_self` (`(R / m³) * m³ ≤ R`). -/
theorem checkCount_mul_le : B.m ^ 3 * B.checkCount ≤ B.R := by
  rw [mul_comm]
  exact Nat.div_mul_le_self B.R (B.m ^ 3)

/-- `s ≤ R` (so a single call bound `D * span * S` is at most `D * n`,
since `R ≥ 1` makes `span * S ≤ span * R * S`). -/
theorem checkCount_le : B.checkCount ≤ B.R := by
  unfold checkCount
  rcases eq_zero_or_pos (B.m ^ 3) with h | h
  · simp [h]
  · calc B.R / B.m ^ 3 ≤ B.R := Nat.div_le_self _ _
      _ = B.R := rfl

/-- `R ≥ 1`: `R = rows m = 2 ^ (clog 2 m * (6 * clog 2 m))`. -/
theorem r_pos : 0 < B.R := pow_pos (by norm_num) _

/-- Per-call bound: for any `D`, `D * span * S ≤ D * n` given `B.N = n`,
because `R ≥ 1` and `n = span * R * S`. -/
theorem call_le (hn : B.N = n) {D : ℕ} : D * B.span * B.S ≤ D * n := by
  rw [← hn, B.n_eq]
  have hR : 1 ≤ B.R := B.r_pos
  have h : B.span * B.S ≤ B.span * B.R * B.S := by
    calc B.span * B.S = B.span * 1 * B.S := by ring
      _ ≤ B.span * B.R * B.S := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          exact hR
  rw [mul_assoc]
  exact Nat.mul_le_mul_left D h

/-- **Total child-volume arithmetic (actual list form).**

Let `calls : List α` with arbitrary weight `w : α → ℕ`.  Suppose
`calls.length ≤ 4 * B.m * s` where `s = B.R / B.m ^ 3`, and every
actual call `a ∈ calls` has `w a ≤ D * B.span * B.S`.  Then

`(calls.map w).sum * B.m ^ 2 ≤ 4 * D * n`

given `hn : B.N = n`, and every actual call has `w a ≤ D * n`.

This is chapter 03 §4 (`4*m*s` callbacks of payload `V_label/R` give
`≤ 4*V_label/m²`) combined with chapter 04 §2 (`s/R ≤ m⁻³` across
batches `B*N*v0 ≤ 2*V_K`), proved directly on the actual list:
the sum is bounded by `length • (D*span*S)`, no averaging is used. -/
theorem total_le {α : Type} {n D : ℕ} (hn : B.N = n)
    (calls : List α) (w : α → ℕ) {s : ℕ}
    (hcount : calls.length ≤ 4 * B.m * s)
    (hs : s ≤ B.R / B.m ^ 3)
    (hcall : ∀ a ∈ calls, w a ≤ D * B.span * B.S) :
    (calls.map w).sum * B.m ^ 2 ≤ 4 * D * n
      ∧ ∀ a ∈ calls, w a ≤ D * n := by
  obtain ⟨h_total, h_each⟩ : (calls.map w).sum * B.m ^ 2 ≤ 4 * D * n
      ∧ ∀ a ∈ calls, w a ≤ D * n := by
    constructor
    · -- Sum bound: each of ≤ 4*m*s terms is ≤ D*span*S.
      have hsum : (calls.map w).sum ≤ calls.length • (D * B.span * B.S) := by
        have hmem : ∀ x ∈ calls.map w, x ≤ D * B.span * B.S := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact hcall a ha
        simpa [List.length_map] using List.sum_le_length_nsmul (calls.map w) (D * B.span * B.S) hmem
      have hlen : calls.length ≤ 4 * B.m * (B.R / B.m ^ 3) :=
        hcount.trans (Nat.mul_le_mul_left _ hs)
      have hper : (calls.map w).sum ≤ 4 * B.m * (B.R / B.m ^ 3) * (D * B.span * B.S) := by
        calc (calls.map w).sum ≤ calls.length * (D * B.span * B.S) := by
              rwa [smul_eq_mul] at hsum
          _ ≤ 4 * B.m * (B.R / B.m ^ 3) * (D * B.span * B.S) :=
              Nat.mul_le_mul_right _ hlen
      -- Multiply by m² and use m³ * s ≤ R, n = span * R * S.
      have hm3 : B.m ^ 3 * (B.R / B.m ^ 3) ≤ B.R := B.checkCount_mul_le
      have hR := B.r_pos
      have : (calls.map w).sum * B.m ^ 2
          ≤ (4 * B.m * (B.R / B.m ^ 3) * (D * B.span * B.S)) * B.m ^ 2 :=
        Nat.mul_le_mul_right _ hper
      refine this.trans ?_
      rw [← hn, B.n_eq]
      -- (4 * m * s * (D*span*S)) * m² = 4*D*span*S * (m³*s) ≤ 4*D*span*S*R
      have key : 4 * B.m * (B.R / B.m ^ 3) * (D * B.span * B.S) * B.m ^ 2
          = (4 * D * (B.span * B.S)) * (B.m ^ 3 * (B.R / B.m ^ 3)) := by ring
      rw [key]
      calc (4 * D * (B.span * B.S)) * (B.m ^ 3 * (B.R / B.m ^ 3))
          ≤ (4 * D * (B.span * B.S)) * B.R := Nat.mul_le_mul_left _ hm3
        _ = 4 * D * (B.span * B.R * B.S) := by ring
    · intro a ha
      exact (hcall a ha).trans (B.call_le hn)
  exact ⟨h_total, h_each⟩

/-- Specialisation with exactly `s = B.R / B.m ^ 3` (the canonical
check count), as it arises in chapter 03 §4. -/
theorem total_le_checkCount {α : Type} {n D : ℕ} (hn : B.N = n)
    (calls : List α) (w : α → ℕ)
    (hcount : calls.length ≤ 4 * B.m * B.checkCount)
    (hcall : ∀ a ∈ calls, w a ≤ D * B.span * B.S) :
    (calls.map w).sum * B.m ^ 2 ≤ 4 * D * n
      ∧ ∀ a ∈ calls, w a ≤ D * n :=
  B.total_le hn calls w hcount (le_refl _) hcall

#print axioms total_le
#print axioms total_le_checkCount
#print axioms call_le
#print axioms checkCount_mul_le

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

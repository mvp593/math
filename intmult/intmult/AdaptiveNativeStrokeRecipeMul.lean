/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment
namespace AdaptiveTape.StrokeMinor.RecipeMul

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeSite.AstraMint

/-! ## The tiling scan: replicate then flatten -/

/-- Two tallies of equal length are equal (all entries are `()`). -/
theorem tally_eq_of_length' {l₁ l₂ : Tally} (h : l₁.length = l₂.length) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [ih h]

/-- Flattening `x` copies of the tally `tally y` is `tally (x * y)`. -/
theorem replicate_flatten_tally (x y : ℕ) :
    (List.replicate x (tally y)).flatten = tally (x * y) := by
  apply tally_eq_of_length' (l₁ := (List.replicate x (tally y)).flatten)
  rw [List.length_flatten]
  simp [tally_length, List.sum_replicate, Nat.mul_comm]

/-- The stroke multiplication of two tallies: tile the second block
once per element of the first, then flatten (the `Fast.replicate` +
`Easy.flatten` scan, cf. `AdaptiveTape.NativePrice.mulTally`). -/
def mulStroke (q : Tally × Tally) : Tally :=
  (List.replicate q.1.length q.2).flatten

theorem mulStroke_tally (x y : ℕ) :
    mulStroke (tally x, tally y) = tally (x * y) := by
  unfold mulStroke
  rw [tally_length]
  exact replicate_flatten_tally x y

theorem mulStroke_length (q : Tally × Tally) :
    (mulStroke q).length = q.1.length * q.2.length := by
  unfold mulStroke
  rw [List.length_flatten]
  simp [List.sum_replicate]

/-! ## `Fast` tally multiplication under `a * b ≤ N`

`Fast R N x y` (from `AdaptiveNativeAstraMintSpeed`) asserts a bounded
task from `send (x i)` to `send (y i)` at a bill `(N i + 1) * (R i + 1)^e`.
Since `a, b ≤ a * b ≤ N`, both input tallies already fit the bill at
exponent `0`; the tiling charge `(a + 1) * size (tally b)` is
`2 * (a * b) + a + 2 * b + 1 ≤ 5 * (N + 1)`, so the whole construction
lands at exponent `0` with constant `5`.  Positivity is only used for
`a ≤ a * b` and `b ≤ a * b`. -/

variable {I : Type} {R N a b : I → ℕ}

/-- **Tally multiplication at the `Fast` rate**: for positive `a, b`
with `a * b ≤ N` pointwise, `(tally a, tally b) ↦ tally (a * b)` is
`AstraMint.Fast R N`, realised by the linear tiling scan
(`Fast.replicate` of the second tally `a` times, then `Easy.flatten`)
with no `Poly` charge on the large inputs. -/
theorem mul_fast
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hle : ∀ i, a i * b i ≤ N i) :
    AdaptiveTape.NativeSite.AstraMint.Fast R N
      (fun i => ((tally (a i), tally (b i)) : Tally × Tally))
      (fun i => tally (a i * b i)) := by
  have hle_a : ∀ i, a i ≤ a i * b i := fun i =>
    Nat.le_mul_of_pos_right (a i) (hb i)
  have hle_b : ∀ i, b i ≤ a i * b i := fun i => by
    calc b i = 1 * b i := (one_mul _).symm
      _ ≤ a i * b i := Nat.mul_le_mul_right (b i) (ha i)
  -- Both input tallies fit the bill at exponent 0.
  have haCost : AdaptiveTape.NativeSite.AstraMint.Cost R N a :=
    ⟨1, 0, fun i => by
      unfold AdaptiveTape.NativeSite.AstraMint.bill
      simp only [pow_zero, mul_one, one_mul]
      exact (hle_a i).trans ((hle i).trans (Nat.le_succ _))⟩
  have hbCost : AdaptiveTape.NativeSite.AstraMint.Cost R N b :=
    ⟨1, 0, fun i => by
      unfold AdaptiveTape.NativeSite.AstraMint.bill
      simp only [pow_zero, mul_one, one_mul]
      exact (hle_b i).trans ((hle i).trans (Nat.le_succ _))⟩
  have hx : AdaptiveTape.NativeSite.AstraMint.Fits R N
      (fun i => ((tally (a i), tally (b i)) : Tally × Tally)) :=
    (haCost.unary).pair (hbCost.unary)
  have hn : AdaptiveTape.NativeSite.AstraMint.Fast R N
      (fun i => ((tally (a i), tally (b i)) : Tally × Tally))
      (fun i => tally (a i)) :=
    AdaptiveTape.NativeSite.AstraMint.Fast.easy hx Easy.fst
  have hy : AdaptiveTape.NativeSite.AstraMint.Fast R N
      (fun i => ((tally (a i), tally (b i)) : Tally × Tally))
      (fun i => tally (b i)) :=
    AdaptiveTape.NativeSite.AstraMint.Fast.easy hx Easy.snd
  -- Tiling charge `(a + 1) * size (tally b) = 2*(a*b) + a + 2*b + 1 ≤ 5*(N+1)`.
  have hc : AdaptiveTape.NativeSite.AstraMint.Cost R N
      (fun i => (a i + 1) * size (tally (b i))) :=
    ⟨5, 0, fun i => by
      unfold AdaptiveTape.NativeSite.AstraMint.bill
      simp only [pow_zero, mul_one]
      have hsize : size (tally (b i)) = 2 * b i + 1 := by
        simp [size_tally]
      rw [hsize]
      have hexp : (a i + 1) * (2 * b i + 1) =
          2 * (a i * b i) + a i + 2 * b i + 1 := by ring
      rw [hexp]
      have h1 := hle_a i
      have h2 := hle_b i
      have h3 := hle i
      omega⟩
  have hrepl := AdaptiveTape.NativeSite.AstraMint.Fast.replicate hn hy hc
  have hflat := hrepl.thenDo
    (AdaptiveTape.NativeSite.AstraMint.Fast.easy hrepl.finish Easy.flatten)
  refine hflat.eq (fun i => ?_)
  exact replicate_flatten_tally (a i) (b i)

/-- Length form of `mul_fast`: the output tally produced at the `Fast`
rate has length exactly `a * b`. -/
theorem mul_fast_length
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hle : ∀ i, a i * b i ≤ N i) (i : I) :
    (mulStroke (tally (a i), tally (b i))).length = a i * b i := by
  rw [mulStroke_tally, tally_length]

#print axioms mulStroke_tally
#print axioms mul_fast
#print axioms mul_fast_length

end AdaptiveTape.StrokeMinor.RecipeMul
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

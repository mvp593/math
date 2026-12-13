/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor
import OAI.Computability.IntegerMultiplication.Code.Slice

/-!
# Uniform polynomial size bound for the stroke-minor iteration

For `A : Matrix (Fin N) (Fin N) (ZMod p)` with `p` prime, a code
`c : MinorROM.Code (Fin N) (ZMod p) n` is encoded by the tally lists
`(rows, cols, middle)`:
`List.ofFn (fun i => tally (c.row i).val)`,
`List.ofFn (fun i => tally (c.col i).val)`, and the nested
`List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val))`.

If `n ≤ N` then the `Code.size` of this encoding is at most
`50 * (N + p + 1)^3`.  The `loop` of `AdaptiveNativeStrokeMinor`
starts from the empty code and each `step` raises the height
`Σ`-component by at most one, so `(loop A order t).1 ≤ t`; hence for
`t ≤ N` the encoding of every iterate produced by the actual
`grow`-based loop obeys the same bound.  All of `N`, `p`, `n`, `t`
are universally quantified; nothing is specialised.

No downstream or WalshVisit imports.
-/

namespace AdaptiveTape.StrokeMinor
namespace SizeMass

open Matrix OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.IntegerMultiplication.Code

/-- The tally encoding of a minor code: row indices, column indices,
and the nested middle matrix, each entry as a unary tally of its
least residue. -/
def encode {N p n : ℕ} (c : MinorROM.Code (Fin N) (ZMod p) n) :
    List Tally × List Tally × List (List Tally) :=
  (List.ofFn (fun i => tally (c.row i).val),
    List.ofFn (fun i => tally (c.col i).val),
    List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val)))

/-- Size of a list of coded items each of size at most `B`. -/
theorem size_list_le {X : Type*} [Codec X] (l : List X) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x s ih =>
    have hx : size x ≤ B := h x (by simp)
    have hs : size s ≤ s.length * (B + 1) + 1 :=
      ih (fun y hy => h y (by simp [hy]))
    simp only [size_cons, List.length_cons]
    have hexp : (s.length + 1) * (B + 1) = s.length * (B + 1) + (B + 1) := by ring
    omega

/-- A tally entry `tally v` with `v ≤ B` has size at most `2 * B + 1`. -/
theorem size_tally_le {v B : ℕ} (hv : v ≤ B) : size (tally v) ≤ 2 * B + 1 := by
  rw [size_tally, tally_length]
  omega

/-- The uniform cubic bound for the tally encoding of any minor code
of height `n ≤ N` over `ZMod p`, `p` prime. -/
theorem encode_size_le {N p n : ℕ} [Fact p.Prime]
    (c : MinorROM.Code (Fin N) (ZMod p) n) (hn : n ≤ N) :
    size (encode c) ≤ 50 * (N + p + 1) ^ 3 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  -- Abbreviate `S = N + p + 1 ≥ 1`.
  set S := N + p + 1 with hSdef
  have hS1 : 1 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hpS : p ≤ S := by omega
  have hS2pos : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS1
  have hS3pos : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ hS1
  have hSle2 : S ≤ S ^ 2 := by
    calc S = S ^ 1 := (pow_one S).symm
    _ ≤ S ^ 2 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hSle3 : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (pow_one S).symm
    _ ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by norm_num)
  have h23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by norm_num)
  -- Entry bounds: row/col indices `< N`, middle residues `< p`.
  have hrow : ∀ x ∈ List.ofFn (fun i => tally (c.row i).val),
      size x ≤ 2 * N + 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact size_tally_le (by have := (c.row i).isLt; omega)
  have hcol : ∀ x ∈ List.ofFn (fun i => tally (c.col i).val),
      size x ≤ 2 * N + 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact size_tally_le (by have := (c.col i).isLt; omega)
  have hinner : ∀ i : Fin n,
      size (List.ofFn (fun j => tally (c.middle i j).val)) ≤ 5 * S ^ 2 := by
    intro i
    have hentry : ∀ x ∈ List.ofFn (fun j => tally (c.middle i j).val),
        size x ≤ 2 * p + 1 := by
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx
      rw [← hj]
      exact size_tally_le (by have := ZMod.val_lt (c.middle i j); omega)
    calc size (List.ofFn (fun j => tally (c.middle i j).val))
        ≤ n * (2 * p + 2) + 1 := by
          simpa [List.length_ofFn] using
            size_list_le _ (2 * p + 1) hentry
      _ ≤ S * (2 * S + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hnS (by omega)) 1
      _ = 2 * S ^ 2 + 2 * S + 1 := by ring
      _ ≤ 5 * S ^ 2 := by omega
  have hrows : size (List.ofFn (fun i => tally (c.row i).val)) ≤ 5 * S ^ 3 := by
    calc size (List.ofFn (fun i => tally (c.row i).val))
        ≤ n * (2 * N + 2) + 1 := by
          simpa [List.length_ofFn] using size_list_le _ (2 * N + 1) hrow
      _ ≤ S * (2 * S + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hnS (by omega)) 1
      _ = 2 * S ^ 2 + 2 * S + 1 := by ring
      _ ≤ 5 * S ^ 2 := by omega
      _ ≤ 5 * S ^ 3 := by omega
  have hcols : size (List.ofFn (fun i => tally (c.col i).val)) ≤ 5 * S ^ 3 := by
    calc size (List.ofFn (fun i => tally (c.col i).val))
        ≤ n * (2 * N + 2) + 1 := by
          simpa [List.length_ofFn] using size_list_le _ (2 * N + 1) hcol
      _ ≤ S * (2 * S + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hnS (by omega)) 1
      _ = 2 * S ^ 2 + 2 * S + 1 := by ring
      _ ≤ 5 * S ^ 2 := by omega
      _ ≤ 5 * S ^ 3 := by omega
  have hmid : size (List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val)))
      ≤ 7 * S ^ 3 := by
    have hentry : ∀ x ∈ List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val)),
        size x ≤ 5 * S ^ 2 := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
      rw [← hi]
      exact hinner i
    calc size (List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val)))
        ≤ n * (5 * S ^ 2 + 1) + 1 := by
          simpa [List.length_ofFn] using size_list_le _ (5 * S ^ 2) hentry
      _ ≤ S * (5 * S ^ 2 + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hnS le_rfl) 1
      _ = 5 * S ^ 3 + S + 1 := by ring
      _ ≤ 7 * S ^ 3 := by omega
  -- Assemble the pair size.
  have hsize : size (encode c) =
      size (List.ofFn (fun i => tally (c.row i).val)) +
        (size (List.ofFn (fun i => tally (c.col i).val)) +
        size (List.ofFn (fun i => List.ofFn (fun j => tally (c.middle i j).val))) + 1) + 1 := by
    simp [encode, size_prod]
  rw [hsize]
  omega

/-- One `grow`-based step raises the height component by at most one. -/
theorem step_fst_le {N p : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))
    (order : List (Fin N)) (s : Σ h, MinorROM.Code (Fin N) (ZMod p) h) :
    (step A order s).1 ≤ s.1 + 1 := by
  cases h : locate A s.2 order with
  | none => simp [step, h]
  | some xy => simp [step, h]

/-- Iterating `step` raises the height by at most the iteration count. -/
theorem iterate_step_fst_le {N p : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))
    (order : List (Fin N)) :
    ∀ (t : ℕ) (s : Σ h, MinorROM.Code (Fin N) (ZMod p) h),
      ((step A order)^[t] s).1 ≤ s.1 + t := by
  intro t
  induction t with
  | zero => intro s; simp
  | succ t ih =>
    intro s
    rw [Function.iterate_succ_apply']
    have h1 := step_fst_le A order ((step A order)^[t] s)
    have h2 := ih s
    omega

/-- The actual loop from the empty code has height at most `t`. -/
theorem loop_fst_le {N p : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))
    (order : List (Fin N)) (t : ℕ) :
    (loop A order t).1 ≤ t := by
  have h := iterate_step_fst_le A order t ⟨0, empty (Fin N) (ZMod p)⟩
  simpa [loop] using h

/-- Direct `grow` control: growing a code of height `n < N` keeps the
tally encoding within the cubic bound. -/
theorem grow_encode_size_le {N p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (c : MinorROM.Code (Fin N) (ZMod p) n)
    (hn : n < N) (x y : Fin N) :
    size (encode (grow A c x y)) ≤ 50 * (N + p + 1) ^ 3 := by
  apply encode_size_le
  omega

/-- The main bound for the actual iteration: for every `t ≤ N`, the
tally encoding of the code produced by `loop A order t` (built by
repeated `grow` steps) has size at most `50 * (N + p + 1)^3`. -/
theorem loop_encode_size_le {N p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (order : List (Fin N))
    {t : ℕ} (ht : t ≤ N) :
    size (encode (loop A order t).2) ≤ 50 * (N + p + 1) ^ 3 := by
  apply encode_size_le
  have h := loop_fst_le A order t
  omega

#print axioms encode_size_le
#print axioms loop_fst_le
#print axioms grow_encode_size_le
#print axioms loop_encode_size_le

end SizeMass
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

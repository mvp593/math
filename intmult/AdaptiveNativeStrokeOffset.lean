/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRouteOrder
import OAI.Computability.IntegerMultiplication.Code.Slice

/-! Generic offset/tally list identity (chapters 03--04: a tally depending only
on the middle big-endian digit `(u / B) % n`, repeated over the prefix `A` and
the suffix `B`, is the flattening of `A` copies of the `n`-digit block).

No parameters are fixed: `A`, `n`, `B`, `c` and `L` are all arbitrary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeOffset
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code

/-- Big-endian ordinal on a product of `Fin` ranges: the first component is
the high digit, the second the low digit, i.e. `val = i * B + j`. -/
theorem ordinal_val {n B : ℕ} (i : Fin n) (j : Fin B) :
    (finProdFinEquiv (i, j)).val = i.val * B + j.val := by
  simp [finProdFinEquiv]; ring

/-- Middle-digit extraction along a big-endian product ordinal:
dividing the flat index by the suffix width `B` and reducing modulo `n`
recovers the high component modulo `n`. This is
`Nat.mod_mul_right_div_self` read through `finProdFinEquiv.symm`. -/
theorem middle_digit {n B : ℕ} (m : ℕ) :
    (m % (n * B)) / B = (m / B) % n := by
  rw [Nat.mul_comm n B]
  exact Nat.mod_mul_right_div_self m B n

/-- The generic list identity. For `0 < n` and `A * n * B = L`, the list over
`u : Fin L` of `tally ((c * ((u.val / B) % n)) % n)` equals the flattening of
`A` replicates of the block obtained by flattening, over `j : Fin n`, `B`
replicates of `tally ((c * j.val) % n)`. -/
theorem offset_list {A n B c L : ℕ} (hn : 0 < n) (hL : A * n * B = L) :
    List.ofFn (fun u : Fin L => tally ((c * ((u.val / B) % n)) % n)) =
      ((List.replicate A
        ((List.ofFn fun j : Fin n => List.replicate B (tally ((c * j.val) % n))).flatten)).flatten) := by
  -- Eliminate `L` in favour of `A * (n * B)`.
  have e1 : A * (n * B) = L := by rw [← hL]; ring
  subst e1
  -- The inner block: flattening `n` rows of `B` constant tallies is the
  -- `ofFn` over `Fin (n * B)` of the tally of the high digit `t.val / B`,
  -- by `flatten_ofFn_pair` for `finProdFinEquiv` (big-endian ordinal).
  have inner :
      (List.ofFn fun j : Fin n => List.replicate B (tally ((c * j.val) % n))).flatten =
        List.ofFn fun t : Fin (n * B) => tally ((c * (t.val / B)) % n) := by
    have hrep : (fun j : Fin n => List.replicate B (tally ((c * j.val) % n))) =
        fun j : Fin n => List.ofFn fun _ : Fin B => tally ((c * j.val) % n) := by
      funext j
      exact (List.ofFn_const B _).symm
    rw [hrep, AdaptiveTape.NativeFourier.Route.flatten_ofFn_pair]
    apply List.ofFn_inj.mpr
    funext t
    have h1 : (finProdFinEquiv.symm t).1.val = t.val / B := rfl
    rw [h1]
  -- The outer flattening: `A` replicates of that block, flattened, is the
  -- `ofFn` over `Fin (A * (n * B))` via the product ordinal again.
  have hrepA : (List.replicate A
        ((List.ofFn fun j : Fin n => List.replicate B (tally ((c * j.val) % n))).flatten)).flatten =
      (List.ofFn fun _ : Fin A =>
        List.ofFn fun t : Fin (n * B) => tally ((c * (t.val / B)) % n)).flatten := by
    rw [inner]
    exact congrArg List.flatten (List.ofFn_const A _).symm
  rw [hrepA, AdaptiveTape.NativeFourier.Route.flatten_ofFn_pair]
  apply List.ofFn_inj.mpr
  funext t
  -- `(finProdFinEquiv.symm t).2.val = t.val % (n * B)` definitionally, and
  -- `(t.val % (n * B)) / B = (t.val / B) % n` by `Nat.mod_mul_right_div_self`.
  have h2 : (finProdFinEquiv.symm t).2.val = t.val % (n * B) := rfl
  have hmod : (t.val % (n * B)) / B = (t.val / B) % n :=
    (congrArg (fun x => t.val % x / B) (Nat.mul_comm n B)).trans
      (Nat.mod_mul_right_div_self t.val B n)
  rw [h2, hmod]

#print axioms offset_list
#print axioms ordinal_val
#print axioms middle_digit

end AdaptiveTape.NativeSite.AstraMint.StrokeOffset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

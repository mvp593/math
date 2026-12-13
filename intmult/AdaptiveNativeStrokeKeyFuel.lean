/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveMint
import AdaptiveNativeStrokeCappedPower
import AdaptiveNativeStrokeGeometry

/-!
# Stroke key fuel: `Poly` unary `N ↦ N^8` and the nested rectangle-key conversion

Per chapters 03–04 of `intmult-handoff/completion-proof` (stage routes pay
polynomial effective order in nested rectangle keys, uniform in all
parameters — nothing is fixed: `p`, `k`, `N`, bases, exponents and caps all
vary), this file builds, in namespace `AdaptiveTape.StrokeMinor.KeyFuel35`:

* `pow8`: the unary primitive `(tally N) ↦ tally (N^8)`, defined by fixed
  multiplication through the checked `AdaptiveTape.AstraSolveMint.product`
  (`product_poly`, `product_eq`): `pow8_poly : Poly pow8` and
  `pow8_tally : pow8 (tally N) = tally (N^8)` for all `N`.

* `keyFuel`: the conversion on tally triples
  `(tally p, tally k, tally N) ↦
   (tally (2^(2*p-1)), tally (2^k), tally ((2^k)^(2*p-1)), tally (N^8))`,
  assembled only from `Poly` leaves: the height `2*p-1` of
  `AdaptiveNativeStrokeGeometry` (`Control.height`, `height_eq`,
  `height_poly`), eightfold `product` for `N^8`, and
  `StrokeCappedPower.cappedPow` (`cappedPow_poly`, `cappedPow_tally`)
  capped at the fuel `N^8`:
  - left: `2^(2*p-1)` as `cappedPow (tally 2, height (tally p), tally (N^8))`;
  - radix: `2^k` as `cappedPow (tally 2, tally k, tally (N^8))`;
  - key: `(2^k)^(2*p-1)` as `cappedPow (tally (2^k), height (tally p),
    tally (N^8))`, with the radix tally computed by the previous component;
  - fuel: `N^8` itself.

  `keyFuel_poly : Poly keyFuel` holds for all inputs (no hypotheses).

* Exactness at the stage-route regime: if `N = ((2^k)^(2*p-1))^(2*p-1)`
  with `0 < p` and `1 ≤ k`, then the fuel cap `N^8` dominates every
  uncapped power above, so
  `keyFuel (tally p, tally k, tally N) =
   (tally (2^(2*p-1)), tally (2^k), tally ((2^k)^(2*p-1)), tally (N^8))`
  (`keyFuel_tally_exact`), with componentwise length readbacks
  (`keyFuel_lengths`).

No downstream or WalshVisit imports, no new dependencies on other workers'
files beyond the three named upstream modules. No `sorry`/`admit`/extra
axioms.
-/

namespace AdaptiveTape.StrokeMinor.KeyFuel35

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraSolve
open AdaptiveTape.StrokeMinor.CappedPower34
open AdaptiveTape.StrokeMinor.Control

/-! ## The unary primitive `N ↦ N^8` by fixed multiplication -/

/-- One squaring of a tally by the fixed multiplication
`AdaptiveTape.AstraSolveMint.product`. -/
def sqr (x : Tally) : Tally := product (x, x)

theorem sqr_poly : Poly sqr :=
  (Poly.identity.pair Poly.identity).compose product_poly

theorem sqr_tally (n : ℕ) : sqr (tally n) = tally (n * n) := product_eq n n

/-- The unary primitive `N ↦ N^8`: square three times,
`N ↦ N^2 ↦ N^4 ↦ N^8`, each squaring a fixed `product` — eight
multiplications of the input tally, uniformly in `N`. -/
def pow8 (x : Tally) : Tally := sqr (sqr (sqr x))

theorem pow8_poly : Poly pow8 :=
  sqr_poly.compose (sqr_poly.compose sqr_poly)

theorem pow8_tally (n : ℕ) : pow8 (tally n) = tally (n ^ 8) := by
  simp only [pow8, sqr_tally]
  congr 1
  ring

/-! ## The nested rectangle-key conversion -/

/-- The radix tally `2^k`, computed by `cappedPow` with cap the fuel
`N^8` (here `q = (tally p, tally k, tally N)`). -/
def radix (q : Tally × Tally × Tally) : Tally :=
  cappedPow (tally 2, q.2.1, pow8 q.2.2)

/-- The nested key tally `(2^k)^(2*p-1)`, computed by `cappedPow` with
base the radix tally just computed and cap the fuel `N^8`. -/
def keyTop (q : Tally × Tally × Tally) : Tally :=
  cappedPow (radix q, height q.1, pow8 q.2.2)

/-- The conversion `(tally p, tally k, tally N) ↦
`(tally (2^(2*p-1)), tally (2^k), tally ((2^k)^(2*p-1)), tally (N^8))`. -/
def keyFuel (q : Tally × Tally × Tally) : Tally × Tally × Tally × Tally :=
  (cappedPow (tally 2, height q.1, pow8 q.2.2), radix q, keyTop q, pow8 q.2.2)

theorem radix_poly : Poly radix := by
  have h2 : Poly (fun _ : Tally × Tally × Tally => (tally 2 : Tally)) :=
    (Easy.const (tally 2)).poly
  have hk : Poly (fun q : Tally × Tally × Tally => q.2.1) := by fun_prop
  have hf : Poly (fun q : Tally × Tally × Tally => pow8 q.2.2) :=
    (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.2.2)).compose pow8_poly
  exact (h2.pair (hk.pair hf)).compose cappedPow_poly

theorem keyTop_poly : Poly keyTop := by
  have hh : Poly (fun q : Tally × Tally × Tally => height q.1) :=
    (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.1)).compose height_poly
  have hf : Poly (fun q : Tally × Tally × Tally => pow8 q.2.2) :=
    (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.2.2)).compose pow8_poly
  exact (radix_poly.pair (hh.pair hf)).compose cappedPow_poly

theorem keyFuel_poly : Poly keyFuel := by
  have h2 : Poly (fun _ : Tally × Tally × Tally => (tally 2 : Tally)) :=
    (Easy.const (tally 2)).poly
  have hh : Poly (fun q : Tally × Tally × Tally => height q.1) :=
    (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.1)).compose height_poly
  have hf : Poly (fun q : Tally × Tally × Tally => pow8 q.2.2) :=
    (by fun_prop : Poly (fun q : Tally × Tally × Tally => q.2.2)).compose pow8_poly
  have hleft : Poly (fun q : Tally × Tally × Tally =>
      cappedPow (tally 2, height q.1, pow8 q.2.2)) :=
    (h2.pair (hh.pair hf)).compose cappedPow_poly
  exact hleft.pair (radix_poly.pair (keyTop_poly.pair hf))

/-! ## Exactness in the nested stage-route regime -/

/-- **Exact conversion** when `N = ((2^k)^(2*p-1))^(2*p-1)`, `0 < p`,
`1 ≤ k`: the fuel cap `N^8` dominates `2^(2*p-1)`, `2^k` and
`(2^k)^(2*p-1)`, so every capped power is exact. -/
theorem keyFuel_tally_exact {p k N : ℕ} (hp : 0 < p) (hk : 1 ≤ k)
    (hN : N = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1)) :
    keyFuel (tally p, tally k, tally N) =
      (tally (2 ^ (2 * p - 1)), tally (2 ^ k), tally ((2 ^ k) ^ (2 * p - 1)),
        tally (N ^ 8)) := by
  have he : 0 < 2 * p - 1 := by omega
  have hN1 : 0 < N := by
    rw [hN]
    positivity
  have hleN8 : ∀ a : ℕ, a ≤ N → a ≤ N ^ 8 := fun a ha =>
    le_trans ha (le_self_pow₀ hN1 (by norm_num : (8 : ℕ) ≠ 0))
  have hleft_le : 2 ^ (2 * p - 1) ≤ N ^ 8 := by
    apply hleN8
    rw [hN]
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by rw [pow_one]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) hk
    exact le_trans (Nat.pow_le_pow_left h2k (2 * p - 1))
      (le_self_pow₀ (Nat.one_le_pow _ _ (pow_pos (by norm_num) _)) (by omega))
  have hrad_le : 2 ^ k ≤ N ^ 8 := by
    apply hleN8
    rw [hN]
    exact le_trans (le_self_pow₀ (Nat.one_le_two_pow) (by omega : 2 * p - 1 ≠ 0))
      (le_self_pow₀ (Nat.one_le_pow _ _ (pow_pos (by norm_num) _)) (by omega))
  have htop_le : (2 ^ k) ^ (2 * p - 1) ≤ N ^ 8 := by
    apply hleN8
    rw [hN]
    exact le_self_pow₀ (Nat.one_le_pow _ _ (pow_pos (by norm_num) _)) (by omega)
  have hrad : radix (tally p, tally k, tally N) = tally (2 ^ k) := by
    unfold radix
    rw [pow8_tally, cappedPow_tally, Nat.min_eq_left hrad_le]
  unfold keyFuel keyTop
  rw [hrad, height_eq, pow8_tally]
  rw [cappedPow_tally, Nat.min_eq_left hleft_le,
    cappedPow_tally, Nat.min_eq_left htop_le]

/-- Componentwise length readback of the exact conversion. -/
theorem keyFuel_lengths {p k N : ℕ} (hp : 0 < p) (hk : 1 ≤ k)
    (hN : N = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1)) :
    (keyFuel (tally p, tally k, tally N)).1.length = 2 ^ (2 * p - 1) ∧
    (keyFuel (tally p, tally k, tally N)).2.1.length = 2 ^ k ∧
    (keyFuel (tally p, tally k, tally N)).2.2.1.length = (2 ^ k) ^ (2 * p - 1) ∧
    (keyFuel (tally p, tally k, tally N)).2.2.2.length = N ^ 8 := by
  rw [keyFuel_tally_exact hp hk hN]
  simp [tally_length]

#print axioms sqr_poly
#print axioms sqr_tally
#print axioms pow8_poly
#print axioms pow8_tally
#print axioms radix_poly
#print axioms keyTop_poly
#print axioms keyFuel_poly
#print axioms keyFuel_tally_exact
#print axioms keyFuel_lengths

end AdaptiveTape.StrokeMinor.KeyFuel35
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowPow
import AdaptiveNativeMatrixCyclo

/-!
# Initial rows for the cyclotomic table (`Φ₀ = 1`, `Φ₁ = X - 1`)

Per chapters 03 (§§2–3: the affine-pencil factors `1 - q^i`/`X^h - 1` are
realised by explicit coefficient subtraction mod `p`, and the initial
table entries) and 04 (§1: trace by construction, a fixed composition of
`Poly` leaves) of `intmult-handoff/completion-proof`, this file builds,
from `(tally n, tally p)`:

* `initT q = [oneT q, powSubT (q.1, q.2, tally 1)]`, the length-`n` rows
  encoding `1` and `X^1 - 1 = X - 1` over `ZMod p`, i.e. exactly
  `(cycloTable (p := p) 1).map (enc n) = [enc n Φ₀, enc n Φ₁]` where
  `cycloTable` is `AdaptiveTape.NativeMatrix.cycloTable`
  (`AdaptiveNativeMatrixCyclo`), `Φ₀ = 1` and `Φ₁ = X - 1`
  (`cyclotomic_one`);
* `zeroT`, the all-zero row of length `n` from `tally n` alone (no `p`
  input needed), i.e. `enc n 0` for every `p`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-! ## The initial two rows -/

/-- The initial rows `[1, X - 1]` of length `n`, from `(tally n, tally p)`:
the constant-`1` row `oneT` and the `X^h - 1` row at `h = 1`
(`powSubT`). -/
def initT (q : Tally × Tally) : List Row :=
  [oneT q, powSubT (q.1, q.2, tally 1)]

/-- **`initT` is `Poly`**: a fixed cons of the `Poly` leaves `oneT` and
`powSubT` (after an `Easy` preparation `(n, p) ↦ (n, p, tally 1)`). -/
theorem initT_poly : Poly initT := by
  have hpow : Poly (fun q : Tally × Tally => powSubT (q.1, q.2, tally 1)) := by
    have he : Easy (fun q : Tally × Tally =>
        ((q.1, q.2, tally 1) : Tally × Tally × Tally)) := by fun_prop
    exact he.poly.compose powSubT_poly
  have hnil : Poly (fun _ : Tally × Tally => ([] : List Row)) :=
    (Easy.const ([] : List Row)).poly
  have hrest : Poly (fun q : Tally × Tally => [powSubT (q.1, q.2, tally 1)]) :=
    (hpow.pair hnil).compose Poly.cons
  have hpair : Poly (fun q : Tally × Tally =>
      (oneT q, [powSubT (q.1, q.2, tally 1)])) :=
    oneT_poly.pair hrest
  exact hpair.compose Poly.cons

/-- The constructed table at stage `1` is `[Φ₀, Φ₁] = [1, X - 1]`:
`cycloTable 1 = [1] ++ [cycloStep [1] 1]`, the proper-divisor product at
`h = 1` is the empty product `1`, and `(X^1 - 1) /ₘ 1 = X - 1`
(= `cyclotomic 1 (ZMod p)` by `cyclotomic_one`). -/
theorem cycloTable_one_eq :
    AdaptiveTape.NativeMatrix.cycloTable (p := p) 1 =
      [(1 : (ZMod p)[X]), X - 1] := by
  simp [AdaptiveTape.NativeMatrix.cycloTable,
    AdaptiveTape.NativeMatrix.cycloTableNext,
    AdaptiveTape.NativeMatrix.cycloStep,
    AdaptiveTape.NativeMatrix.properDivisorProduct]

/-- **Exact encoding**: on tally inputs, `initT` is the encoding of the
stage-`1` cyclotomic table, `(cycloTable (p := p) 1).map (enc n)`. -/
theorem initT_tally_eq (n : ℕ) :
    initT (tally n, tally p) =
      (AdaptiveTape.NativeMatrix.cycloTable (p := p) 1).map (enc n) := by
  rw [cycloTable_one_eq]
  unfold initT
  rw [oneT_enc (p := p) n p, powSubT_enc (p := p) n 1 (by norm_num)]
  simp

/-- Each initial row has length `n` on tally inputs. -/
theorem initT_tally_map_length (n : ℕ) :
    (initT (tally n, tally p)).map List.length = [n, n] := by
  rw [initT_tally_eq]
  simp [cycloTable_one_eq, enc]

/-! ## The zero row -/

/-- The all-zero row of length `n`, from `tally n` alone: `n` empty
tallies (`fill`). No prime input is needed. -/
def zeroT (t : Tally) : Row :=
  fill ([] : Tally) t

/-- **`zeroT` is `Poly`**: it is `fill` of the constant empty tally,
which is `Easy`. -/
theorem zeroT_poly : Poly zeroT :=
  (easy_fill ([] : Tally) Easy.identity).poly

/-- **Exact encoding**: on tally inputs, `zeroT` is the length-`n`
encoding of the zero polynomial, for the ambient (prime) `p`; in fact
the proof uses no primality and no `p` input. -/
theorem zeroT_tally_enc (n : ℕ) :
    zeroT (tally n) = enc n (0 : (ZMod p)[X]) := by
  apply List.ext_getElem
  · simp [zeroT, enc, fill_eq]
  · intro i hi1 hi2
    have hin : i < n := by
      have hlen : (zeroT (tally n)).length = n := by
        simp [zeroT, fill_eq]
      rwa [hlen] at hi1
    have h1 : (zeroT (tally n))[i]'hi1 = ([] : Tally) := by
      simp [zeroT, fill_eq, hin]
    have h2 : (enc n (0 : (ZMod p)[X]))[i]'hi2 = ([] : Tally) := by
      simp [enc, tally]
    rw [h1, h2]

/-- The zero row has length `n` on tally inputs. -/
theorem zeroT_tally_length (n : ℕ) :
    (zeroT (tally n)).length = n := by
  simp [zeroT, fill_eq]

#print axioms initT_poly
#print axioms cycloTable_one_eq
#print axioms initT_tally_eq
#print axioms zeroT_poly
#print axioms zeroT_tally_enc

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDyadicGeometry

/-!
# Wide guard: the slot denominator fits inside the width, eventually

For every fixed parameter `parameter ≥ 40000`, eventually in the width `w`,

  `stageReserve parameter w + interchangeArity parameter w
     + stageReserve parameter w + (2 + interchangeArity parameter w) ^ 100000 ≤ w`.

This is the quantitative fit needed downstream for `slotFits`
(`reserve + interchangeArity parameter n + reserve ≤ n - fragment`,
`RectStageInput.slotFits` in `AdaptiveNativeRectClock`, consumed e.g. in
`AdaptiveNativeEndpointHypsDischarge`) and the accompanying fragment fit:
the reserve/arity denominator is dwarfed by the width once `w` is large,
with an enormous amount of room to spare (the `(2 + m)^100000` term).

## Proof idea (exact definitions)

Write `m = interchangeArity parameter w = 1 + 2^e` with
`e = interchangeExponent parameter w = (Nat.log 2 (2 + w)).sqrt / 2^parameter`
(`AdaptiveArityCore`), and `D = 2^parameter`, `L = Nat.log 2 (2 + w)`.

* `2 + m ≤ 2^(e+2)`, so `(2 + m)^100000 ≤ 2^(100000 * (e+2))`.
* `stageReserve parameter w ≤ 8 * (2 + m)^2301`
  (`OAI...AdaptiveTape.stageReserve_poly_arity`, with
  `stageArity parameter w = m` definitionally)
  `≤ 2^(2301 * (e+2) + 3) ≤ 2^(100000 * (e+2))`.
* `m ≤ 2^(100000 * (e+2))` likewise.

So the whole left side is `≤ 3 * 2^(100000 * (e+2)) ≤ 2^(100000 * (e+2) + 2)`.
It remains to show `100000 * (e+2) + 3 ≤ L`, for then
`2^(100000 * (e+2) + 2) ≤ 2^(L-1)` and `2^L = 2 * 2^(L-1) ≤ 2 + w` gives
`2^(L-1) ≤ w` (for `w ≥ 2`).

For the key inequality split on `e`:

* If `e = 0`, it reads `200003 ≤ L`, supplied by the threshold
  `2^200010 ≤ w` via `Nat.le_log_of_pow_le`.
* If `e ≥ 1`, the squared arity-scale bound
  `(2^parameter * e)^2 ≤ L` (`interchangeExponent_squared_bounds`,
  `AdaptiveWidth`) absorbs it: since `parameter ≥ 40000 ≥ 17`,
  `D = 2^parameter ≥ 2^17 = 131072`, hence `D^2 ≥ 300003`, and
  `100000 * (e+2) + 3 ≤ 300003 * e ≤ D^2 * e ≤ D^2 * e^2 = (D * e)^2 ≤ L`.

No `sorry`/`admit`/extra axioms/`native_decide`.
-/

namespace AdaptiveTape.NativeWideGuard

open Filter
open OAI.Computability.NearSquareRoot.AdaptiveTape

/-- **Pointwise wide guard above an explicit threshold.** For
`parameter ≥ 40000` and `w ≥ 2^200010`, the reserve/arity denominator —
indeed with the huge additional term `(2 + interchangeArity parameter w)^100000`
— fits inside the width `w`. -/
theorem wideGuard_of_large {parameter w : ℕ} (hpar : 40000 ≤ parameter)
    (hw : 2 ^ 200010 ≤ w) :
    stageReserve parameter w + interchangeArity parameter w
      + stageReserve parameter w + (2 + interchangeArity parameter w) ^ 100000 ≤ w := by
  set m := interchangeArity parameter w with hmdef
  set e := interchangeExponent parameter w with hedef
  set L := Nat.log 2 (2 + w) with hLdef
  set D := 2 ^ parameter with hDdef
  have hmeq : m = 1 + 2 ^ e := rfl
  -- The reserve bound, with `stageArity` identified with `m` (definitionally equal).
  have hres0 := stageReserve_poly_arity parameter w
  have hstage : stageArity parameter w = m := rfl
  rw [hstage] at hres0
  -- `2 + m ≤ 2^(e+2)`.
  have h2m : 2 + m ≤ 2 ^ (e + 2) := by
    have h1 : (2 : ℕ) ^ (e + 1) = 2 ^ e * 2 := pow_succ 2 e
    have h2 : (2 : ℕ) ^ (e + 2) = 2 ^ (e + 1) * 2 := pow_succ 2 (e + 1)
    have hpos : (1 : ℕ) ≤ 2 ^ e := Nat.one_le_two_pow
    omega
  -- Each of the three summands is `≤ 2^(100000 * (e+2))`.
  have hpow100k : (2 + m) ^ 100000 ≤ 2 ^ (100000 * (e + 2)) := by
    calc (2 + m) ^ 100000 ≤ (2 ^ (e + 2)) ^ 100000 :=
          Nat.pow_le_pow_left h2m 100000
      _ = 2 ^ (100000 * (e + 2)) := by
          rw [← pow_mul, Nat.mul_comm (e + 2) 100000]
  have hmle : m ≤ 2 ^ (100000 * (e + 2)) := by
    have h1 : m ≤ 2 ^ (e + 1) := by
      rw [hmeq, pow_succ]
      have hpos : (1 : ℕ) ≤ 2 ^ e := Nat.one_le_two_pow
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hresle : stageReserve parameter w ≤ 2 ^ (100000 * (e + 2)) := by
    calc stageReserve parameter w ≤ 8 * (2 + m) ^ 2301 := hres0
      _ ≤ 8 * (2 ^ (e + 2)) ^ 2301 :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h2m 2301)
      _ = 2 ^ (2301 * (e + 2) + 3) := by
          rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 from by norm_num, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (100000 * (e + 2)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  -- The key logarithmic gap: `100000 * (e+2) + 3 ≤ L`.
  have hD : 131072 ≤ D := by
    have h : (2 : ℕ) ^ 17 ≤ 2 ^ parameter :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hlog : 200010 ≤ L :=
    Nat.le_log_of_pow_le (by norm_num) (hw.trans (Nat.le_add_left w 2))
  have hgap : 100000 * (e + 2) + 3 ≤ L := by
    by_cases he : e = 0
    · omega
    · have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
      have hsq : (2 ^ parameter * e) ^ 2 ≤ L :=
        (interchangeExponent_squared_bounds parameter w).1
      have hD2 : 300003 ≤ D * D := by
        have h := Nat.mul_le_mul hD hD
        norm_num at h ⊢
        omega
      calc 100000 * (e + 2) + 3 ≤ 300003 * e := by omega
        _ ≤ (D * e) ^ 2 := by
            have h1 : 300003 * e ≤ (D * D) * e := Nat.mul_le_mul_right e hD2
            have h2 : e ≤ e * e := by
              calc e = e * 1 := (Nat.mul_one e).symm
                _ ≤ e * e := Nat.mul_le_mul_left e he1
            have h3 : (D * D) * e ≤ (D * D) * (e * e) :=
              Nat.mul_le_mul_left _ h2
            refine (h1.trans h3).trans_eq ?_
            ring
        _ ≤ L := hsq
  -- Sum bound: `≤ 3 * 2^S ≤ 2^(S+2)` where `S = 100000 * (e+2)`.
  have hsum : stageReserve parameter w + m + stageReserve parameter w
        + (2 + m) ^ 100000 ≤ 2 ^ (100000 * (e + 2) + 2) := by
    have h3 : (4 : ℕ) * 2 ^ (100000 * (e + 2)) ≤ 2 ^ (100000 * (e + 2) + 2) := by
      rw [pow_add]
      have hpos : 0 < 2 ^ (100000 * (e + 2)) := Nat.two_pow_pos _
      omega
    omega
  -- Descend from `2^L ≤ 2 + w` to `2^(L-1) ≤ w`.
  have hL1 : 1 ≤ L := by omega
  have hpowle : 2 ^ (100000 * (e + 2) + 2) ≤ 2 ^ (L - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlogpow : 2 ^ L ≤ 2 + w := Nat.pow_log_le_self 2 (by omega)
  have hdecomp : 2 ^ L = 2 ^ (L - 1) * 2 := by
    conv_lhs => rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel hL1).symm]
    rw [pow_succ]
  have hw2 : 2 ≤ w := by
    have h : (2 : ℕ) ≤ 2 ^ 200010 := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 200010 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  omega

/-- **Eventual wide guard.** For every fixed `parameter ≥ 40000`, eventually
in the width `w` the stage reserve, the interchange arity, the stage reserve
again, and the huge term `(2 + interchangeArity parameter w)^100000` all fit
inside `w`. In particular the reserve/arity denominator on its own is
 eventually `≤ w`, the quantitative content behind `slotFits`. -/
theorem wideGuard_eventually {parameter : ℕ} (hpar : 40000 ≤ parameter) :
    ∀ᶠ w in atTop,
      stageReserve parameter w + interchangeArity parameter w
        + stageReserve parameter w + (2 + interchangeArity parameter w) ^ 100000 ≤ w :=
  (eventually_ge_atTop (2 ^ 200010)).mono fun w hw => wideGuard_of_large hpar hw

end AdaptiveTape.NativeWideGuard

#print axioms AdaptiveTape.NativeWideGuard.wideGuard_of_large
#print axioms AdaptiveTape.NativeWideGuard.wideGuard_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

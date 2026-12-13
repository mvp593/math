/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFeed

/-! Right (`z.2`) analogue of slim13 `StrokePost.postPieces`, and of the
`Dose` feed in Tri: a `Gate.post j` changing only axis `a` of the right
reserve, by `c * (pair j).2` (the SECOND main coordinate only).

Stride first: in the prefix `pre true a f m G = radix * middle * front`
the second-coordinate bank `r = pack (seconds)` is the least significant
middle block, followed only by the `front a f` suffix of the right bank.
Hence the digit at `j` in `r` has stride `(2^f)^(m-1-j.val) * front a f`
in a prefix ordinal, and
`headRight * 2^f * strideRight = pre true a f m G` with
`headRight = radix * (2^f)^m * G * (2^f)^j.val` (for `0 < G`).

The Dose-like offset is exactly that modular digit tap:
`amountRight u = c * ((u.val / strideRight) % 2^f : ZMod (2^f))`.
`amountRight_eq` reads it back on `cat (pins gi x) u`, and
`postRightPieces` is the full ordinal equality at `AstraPivot.loc`.
No `Fast` claim is made.  All `p k f m G S N`, axes, `j`, `a`, `c` vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePostRight
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

/-- Stride `L` of the second coordinate at `j` inside a prefix ordinal.
Derived before use: `(2^f)^(m-1-j.val)` inside the seconds pack, times
the trailing `front a f` block (nothing else follows `r` in `pins`). -/
def strideRight (j : Fin m) (a : AstraPivot.Axis p k) : ℕ :=
  (2 ^ f) ^ (m - 1 - j.val) * front a f

/-- Explicit head quotient: `headRight * 2^f * strideRight = pre`. -/
def headRight (j : Fin m) : ℕ :=
  radix p k f * ((2 ^ f) ^ m * G * (2 ^ f) ^ j.val)

theorem strideRight_head (hG : 0 < G) (j : Fin m) (a : AstraPivot.Axis p k) :
    0 < strideRight (f := f) j a ∧ 0 < headRight (p := p) (k := k) (f := f) (m := m) (G := G) j ∧
      headRight (p := p) (k := k) (f := f) (m := m) (G := G) j * 2 ^ f *
        strideRight (f := f) j a = pre true a f m G := by
  have h2 : 0 < 2 ^ f := pow_pos (by norm_num) f
  have hj : j.val < m := j.isLt
  have hpow : (2 ^ f) ^ m = (2 ^ f) ^ (m - 1 - j.val) * 2 ^ f * (2 ^ f) ^ j.val := by
    have e := pow_add (2 ^ f) (m - 1 - j.val) (j.val + 1)
    have hm_eq : m - 1 - j.val + (j.val + 1) = m := by omega
    rw [hm_eq] at e
    have e2 : (2 ^ f) ^ (j.val + 1) = 2 ^ f * (2 ^ f) ^ j.val := pow_succ' _ _
    rw [e, e2]; ring
  refine ⟨Nat.mul_pos (pow_pos h2 _) (pow_pos h2 _), ?_, ?_⟩
  · show 0 < radix p k f * ((2 ^ f) ^ m * G * (2 ^ f) ^ j.val)
    exact Nat.mul_pos (pow_pos h2 _) (Nat.mul_pos (Nat.mul_pos (pow_pos h2 m) hG) (pow_pos h2 _))
  · show headRight (p := p) (k := k) (f := f) (m := m) (G := G) j * 2 ^ f *
        strideRight (f := f) j a = radix p k f * middle f m G * front a f
    show (radix p k f * ((2 ^ f) ^ m * G * (2 ^ f) ^ j.val)) * 2 ^ f *
        ((2 ^ f) ^ (m - 1 - j.val) * front a f)
      = radix p k f * ((2 ^ f) ^ m * G * (2 ^ f) ^ m) * front a f
    rw [hpow]; ring

/-- Single-target post hom using only the SECOND main coordinate. -/
def homRight (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Pair (2 ^ f) →+ Reserve p k (2 ^ f) where
  toFun z := (c * z.2) • spike a
  map_zero' := by simp
  map_add' := by
    intro x y
    show (c * (x + y).2) • spike a = (c * x.2) • spike a + (c * y.2) • spike a
    simp [mul_add, add_smul]

theorem homRight_apply (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) (z : Pair (2 ^ f)) :
    homRight a c z = (c * z.2) • spike a := rfl

/-- The Dose-like right post gate: `Gate.post j (homRight a c)`. -/
def gateRight (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Gate p k (2 ^ f) m :=
  .post j (homRight a c)

theorem gateRight_free (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    (gateRight j a c).calls = [] := rfl

theorem gateRight_step (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (x : Addr p k (2 ^ f) m) :
    (gateRight j a c).step x =
      (x.1, x.2.1, Function.update x.2.2 a (x.2.2 a + c * (x.2.1 j).2)) := by
  simp only [gateRight, Gate.step, homRight_apply, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [spike, e]

/-- Dose-like offset: `c` times the modular digit tap at `strideRight`. -/
def amountRight (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (pre true a f m G)) : ZMod (2 ^ f) :=
  c * (((u.val / strideRight (f := f) j a) % 2 ^ f : ℕ) : ZMod (2 ^ f))

theorem amountRight_modTap (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (pre true a f m G)) :
    amountRight j a c u
      = c * (((u.val / ((2 ^ f) ^ (m - 1 - j.val) * front a f)) % 2 ^ f : ℕ)
          : ZMod (2 ^ f)) := rfl

private theorem div_block_right {A C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / C = A := by
  have e : A * C + r = r + C * A := by ring
  rw [e, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, zero_add]

private theorem div_block_mul {A B C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / (B * C) = A / B := by
  have e : B * C = C * B := by ring
  rw [e, ← Nat.div_div_eq_div_mul, div_block_right hC hr]

private theorem pack_digitR (j : Fin m) (y : Fin m → Fin (2 ^ f)) :
    ((pack (2 ^ f) m y).val / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f = (y j).val := by
  obtain ⟨u, v, h⟩ := split j y
  have hself : Function.update y j (y j) = y := by
    funext c
    by_cases e : c = j
    · subst e; simp
    · simp [Function.update_of_ne e]
  have hx := h (y j)
  rw [hself] at hx
  have hN : 0 < 2 ^ f := pow_pos (by norm_num) f
  have hzlt : (y j).val < 2 ^ f := (y j).isLt
  have hv : v.val < (2 ^ f) ^ (m - 1 - j.val) := v.isLt
  have hR : 0 < (2 ^ f) ^ (m - 1 - j.val) := pow_pos hN _
  rw [hx]
  have hdiv : ((u.val * 2 ^ f + (y j).val) * (2 ^ f) ^ (m - 1 - j.val) + v.val)
        / (2 ^ f) ^ (m - 1 - j.val)
      = u.val * 2 ^ f + (y j).val := by
    have e : ((u.val * 2 ^ f + (y j).val) * (2 ^ f) ^ (m - 1 - j.val) + v.val)
        = v.val + (2 ^ f) ^ (m - 1 - j.val) * (u.val * 2 ^ f + (y j).val) := by ring
    rw [e, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hv, zero_add]
  rw [hdiv]
  have e2 : (u.val * 2 ^ f + (y j).val) = (y j).val + 2 ^ f * u.val := by ring
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]

private theorem finEquiv_symm_val {n : ℕ} [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem amountRight_eq (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (gi : Fin G) (x : Addr p k (2 ^ f) m) (u : Fin (front a f)) :
    amountRight j a c (cat (pins gi x) u) = c * (x.2.1 j).2 := by
  have hN : (0:ℕ) < 2 ^ f := pow_pos (by norm_num) f
  have hT : 0 < (2 ^ f) ^ (m - 1 - j.val) := pow_pos hN _
  have hF : 0 < front a f := pow_pos hN _
  set B : ℕ := (2 ^ f) ^ m with hBdef
  set T : ℕ := (2 ^ f) ^ (m - 1 - j.val) with hTdef
  set l := pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm (x.2.1 t).1) with hldef
  set r := pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm (x.2.1 t).2) with hrdef
  have hBpow : B = T * (2 ^ f) ^ (j.val + 1) := by
    rw [hBdef, hTdef, ← pow_add]
    congr 1
    have hj := j.isLt; omega
  have hval : (cat (pins gi x) u).val
      = (((bankIndex p k f x.1).val * middle f m G
          + ((l.val * G + gi.val) * B + r.val)) * front a f + u.val) := by
    simp only [pins, hldef, hrdef, hBdef, cat_val, middle]
  have hQeq : (bankIndex p k f x.1).val * middle f m G
        + ((l.val * G + gi.val) * B + r.val)
      = r.val + T * (((bankIndex p k f x.1).val * (G * B) + (l.val * G + gi.val))
          * (2 ^ f) ^ (j.val + 1)) := by
    show (bankIndex p k f x.1).val * (B * G * B) + ((l.val * G + gi.val) * B + r.val) = _
    rw [hBpow]; ring
  have step1 : (cat (pins gi x) u).val / (T * front a f)
      = ((bankIndex p k f x.1).val * middle f m G
          + ((l.val * G + gi.val) * B + r.val)) / T := by
    rw [hval, hTdef]
    exact div_block_mul hF u.isLt
  have step2 : ((bankIndex p k f x.1).val * middle f m G
          + ((l.val * G + gi.val) * B + r.val)) / T
      = r.val / T + (((bankIndex p k f x.1).val * (G * B) + (l.val * G + gi.val))
          * (2 ^ f) ^ (j.val + 1)) := by
    rw [hQeq]
    exact Nat.add_mul_div_left _ _ hT
  have hmod : ((cat (pins gi x) u).val / strideRight (f := f) j a) % 2 ^ f
      = (r.val / T) % 2 ^ f := by
    have eK : (((bankIndex p k f x.1).val * (G * B) + (l.val * G + gi.val))
          * (2 ^ f) ^ (j.val + 1))
        = 2 ^ f * (((bankIndex p k f x.1).val * (G * B) + (l.val * G + gi.val))
          * (2 ^ f) ^ j.val) := by
      rw [pow_succ]; ring
    show ((cat (pins gi x) u).val / (T * front a f)) % 2 ^ f = _
    rw [step1, step2, eK, Nat.add_mul_mod_self_left]
  have hdig : (r.val / T) % 2 ^ f = (x.2.1 j).2.val := by
    have h := pack_digitR (f := f) (m := m) j
      (fun t => (ZMod.finEquiv _).symm (x.2.1 t).2)
    have hne : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
    rw [hTdef, hrdef]
    rw [h, finEquiv_symm_val]
  show c * ((((cat (pins gi x) u).val / strideRight (f := f) j a) % 2 ^ f : ℕ)
      : ZMod (2 ^ f)) = _
  rw [hmod, hdig, ZMod.natCast_zmod_val]

/-- Full ordinal equality for the single-target right post gate, the
exact analogue of `feedPieces` / slim13 `postPieces`: prefix `u` is the
physical `cat (pins gi x) frontPart`, the changed digit is axis `a` of
the right reserve, and the offset is `amountRight` (the modular tap). -/
theorem postRightPieces (h : Capacity p k f m G S = N) (j : Fin m)
    (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (gi : Fin G) (s : Fin S) (x : Addr p k (2 ^ f) m) :
    ∃ u : Fin (pre true a f m G), ∃ z : ZMod (2 ^ f), ∃ v : Fin (post true a f m G S),
      (loc h gi s x).val = (u.val*2^f+z.val)*post true a f m G S+v.val ∧
      (loc h gi s ((gateRight j a c).step x)).val =
        (u.val*2^f+(z+amountRight j a c u).val)*post true a f m G S+v.val := by
  obtain ⟨u, v, H⟩ := splitBank a x.2.2
  have e := H (x.2.2 a); rw [Function.update_eq_self] at e
  refine ⟨cat (pins gi x) u, x.2.2 a, cat v s, ?_⟩
  rw [amountRight_eq, gateRight_step]
  simp only [loc, pos, val, pins, cat_val, e, H, post, ite_true, middle, radix, ← width a f]
  constructor <;> ring

#print axioms strideRight_head
#print axioms gateRight_step
#print axioms amountRight_eq
#print axioms postRightPieces
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostRight
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

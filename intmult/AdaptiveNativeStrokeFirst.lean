/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFeed
import AdaptiveNativeAstraPivotGate

/-! Single scalar gather pull: first-coordinate analogue of
`StrokePostRight.postRightPieces`.

The hom `homPull a c : Reserve p k (2^f) ->+ Pair (2^f)` sends a
reserve `y` to `(c * y a, 0)`: it gathers ONE reserve coordinate
`y a` (from the early/left reserve at a pull) with coefficient `c`.
`Gate.pull j (homPull a c)` therefore changes only the FIRST main
digit at `j`, by `c * x.1 a`, and leaves the second main digit, both
reserves, every other main pair and every spectator unchanged.

Prefix first: in the pull decomposition (slim13 `StrokePull`) the
prefix before that digit is `prePull = radix * (2^f)^j.val`, namely
`cat (bankIndex x.1) u0` where `u0` is the head of the firsts pack
before `j`.  Inside `bankIndex x.1` the digit at axis `a` has stride
`rest a f`, and the whole bank is followed in the prefix only by
`u0`, so the source digit has stride
`stridePull j a = rest a f * (2^f)^j.val` in a prefix ordinal, and
`headPull a * 2^f * stridePull j a = prePull` with
`headPull a = front a f` (by `width`).
The offset is exactly that modular tap:
`amountPull u = c * ((u.val / stridePull j a) % 2^f : ZMod (2^f))`,
and `pullScalarPieces` is the full `AstraPivot.loc` equality with
the same prefix, digit and suffix on both sides.
No `Fast` claim is made.  All `p k f m G S N`, axes `j a`, `c` vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeFirst
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

/-- Prefix count before the first main digit at `j` (slim13 pull). -/
abbrev prePull (p k f : ℕ) (j : Fin m) : ℕ :=
  radix p k f * (2 ^ f) ^ j.val

/-- Suffix count after the first main digit at `j` (slim13 pull). -/
abbrev postPull (p k f m G S : ℕ) (j : Fin m) : ℕ :=
  (2 ^ f) ^ (m - 1 - j.val) * G * ((2 ^ f) ^ m * (radix p k f * S))

/-- Stride of the gathered reserve digit `a` inside a prefix ordinal:
`rest a f` inside the left bank, times the trailing head block
`(2^f)^j.val` of the firsts pack. -/
def stridePull (j : Fin m) (a : AstraPivot.Axis p k) : ℕ :=
  rest a f * (2 ^ f) ^ j.val

/-- Explicit head quotient: `headPull * 2^f * stridePull = prePull`. -/
def headPull (a : AstraPivot.Axis p k) : ℕ :=
  front a f

theorem stridePull_head (j : Fin m) (a : AstraPivot.Axis p k) :
    0 < stridePull (f := f) j a ∧ 0 < headPull (f := f) a ∧
      headPull (f := f) a * 2 ^ f * stridePull (f := f) j a
        = prePull p k f j := by
  have h2 : 0 < 2 ^ f := pow_pos (by norm_num) f
  refine ⟨Nat.mul_pos (pow_pos h2 _) (pow_pos h2 _), pow_pos h2 _, ?_⟩
  show front a f * 2 ^ f * (rest a f * (2 ^ f) ^ j.val)
      = radix p k f * (2 ^ f) ^ j.val
  have hw := width a f
  rw [show radix p k f = (2 ^ f) ^ OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k from rfl]
  calc front a f * 2 ^ f * (rest a f * (2 ^ f) ^ j.val)
      = (front a f * 2 ^ f * rest a f) * (2 ^ f) ^ j.val := by ring
    _ = (2 ^ f) ^ OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k * (2 ^ f) ^ j.val := by rw [hw]

/-- Single-coordinate gather hom: only the first pair component,
only axis `a` of the (left) reserve, scaled by `c`. -/
def homPull (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Reserve p k (2 ^ f) →+ Pair (2 ^ f) where
  toFun y := (c * y a, 0)
  map_zero' := by simp
  map_add' := by
    intro x y
    show (c * (x + y) a, (0 : ZMod (2 ^ f)))
      = (c * x a, 0) + (c * y a, 0)
    simp [mul_add]

theorem homPull_apply (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (y : Reserve p k (2 ^ f)) : homPull a c y = (c * y a, 0) := rfl

theorem homPull_fst (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (y : Reserve p k (2 ^ f)) : (homPull a c y).1 = c * y a := rfl

theorem homPull_snd (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (y : Reserve p k (2 ^ f)) : (homPull a c y).2 = 0 := rfl

/-- The single scalar gather pull gate: `Gate.pull j (homPull a c)`. -/
def gatePull (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Gate p k (2 ^ f) m :=
  .pull j (homPull a c)

theorem gatePull_free (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    (gatePull j a c).calls = [] := rfl

theorem gatePull_step (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (x : Addr p k (2 ^ f) m) :
    (gatePull j a c).step x =
      (x.1, Function.update x.2.1 j ((x.2.1 j).1 + c * x.1 a, (x.2.1 j).2), x.2.2) := by
  simp only [gatePull, Gate.step, homPull_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext t
  by_cases e : t = j
  · subst e
    simp [Prod.ext_iff]
  · simp [Function.update_of_ne e]

/-- The first digit after the gather pull equals the old first
digit plus the tapped amount (same amount as in `Gate.pull`). -/
theorem gatePull_digit (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (x : Addr p k (2 ^ f) m) :
    (((gatePull j a c).step x).2.1 j).1
      = (((Gate.pull j (homPull a c)).step x).2.1 j).1 := rfl

/-- Prefix modular tap: `c` times the gathered digit read at
`stridePull` from a prefix ordinal. -/
def amountPull (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (prePull p k f j)) : ZMod (2 ^ f) :=
  c * (((u.val / stridePull (f := f) j a) % 2 ^ f : ℕ) : ZMod (2 ^ f))

theorem amountPull_modTap (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (prePull p k f j)) :
    amountPull j a c u
      = c * (((u.val / (rest a f * (2 ^ f) ^ j.val)) % 2 ^ f : ℕ)
          : ZMod (2 ^ f)) := rfl

private theorem div_block_right {A C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / C = A := by
  have e : A * C + r = r + C * A := by ring
  rw [e, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, zero_add]

private theorem div_block_mul {A B C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / (B * C) = A / B := by
  have e : B * C = C * B := by ring
  rw [e, ← Nat.div_div_eq_div_mul, div_block_right hC hr]

private theorem pack_digitF (j : Fin m) (y : Fin m → Fin (2 ^ f)) :
    ((pack (2 ^ f) m y).val / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f = (y j).val := by
  obtain ⟨u, v, h⟩ := split j y
  have hself : Function.update y j (y j) = y := by
    funext cc
    by_cases e : cc = j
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

/-- The modular tap reads back the gathered reserve coordinate on
the actual prefix `cat (bankIndex x.1) u0`, for every head `u0`. -/
theorem amountPull_eq (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (x : Addr p k (2 ^ f) m) (u0 : Fin ((2 ^ f) ^ j.val)) :
    amountPull j a c (cat (bankIndex p k f x.1) u0) = c * x.1 a := by
  have hN : (0 : ℕ) < 2 ^ f := pow_pos (by norm_num) f
  have hT : 0 < (2 ^ f) ^ j.val := pow_pos hN _
  have hR : 0 < rest a f := pow_pos hN _
  obtain ⟨uB, vB, H⟩ := splitBank a x.1
  have e := H (x.1 a)
  rw [Function.update_eq_self] at e
  have hval : (cat (bankIndex p k f x.1) u0).val
      = (bankIndex p k f x.1).val * (2 ^ f) ^ j.val + u0.val := by
    simp only [cat_val]
  have step1 : (cat (bankIndex p k f x.1) u0).val / (rest a f * (2 ^ f) ^ j.val)
      = (bankIndex p k f x.1).val / rest a f := by
    rw [hval, show rest a f * (2 ^ f) ^ j.val = rest a f * (2 ^ f) ^ j.val from rfl]
    exact div_block_mul hT u0.isLt
  have step2 : (bankIndex p k f x.1).val / rest a f
      = uB.val * 2 ^ f + (x.1 a).val := by
    rw [e]
    have e2 : (uB.val * 2 ^ f + (x.1 a).val) * rest a f + vB.val
        = vB.val + rest a f * (uB.val * 2 ^ f + (x.1 a).val) := by ring
    rw [e2, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt vB.isLt, zero_add]
  have hmod : ((cat (bankIndex p k f x.1) u0).val / stridePull (f := f) j a) % 2 ^ f
      = (x.1 a).val := by
    show ((cat (bankIndex p k f x.1) u0).val / (rest a f * (2 ^ f) ^ j.val)) % 2 ^ f = _
    rw [step1, step2]
    have e3 : uB.val * 2 ^ f + (x.1 a).val = (x.1 a).val + 2 ^ f * uB.val := by ring
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.1 a).val_lt]
  show c * ((((cat (bankIndex p k f x.1) u0).val / stridePull (f := f) j a) % 2 ^ f : ℕ)
      : ZMod (2 ^ f)) = _
  rw [hmod, ZMod.natCast_zmod_val]

/-- Full ordinal equality for the single scalar gather pull, the
first-digit analogue of `postRightPieces`: prefix `u` is the
physical `cat (bankIndex x.1) head`, the changed digit is the first
main digit at `j`, the offset is `amountPull` (the prefix modular
tap at `stridePull`), and the suffix `v` is literally the same. -/
theorem pullScalarPieces (h : Capacity p k f m G S = N) (j : Fin m)
    (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (gi : Fin G) (s : Fin S) (x : Addr p k (2 ^ f) m) :
    ∃ u : Fin (prePull p k f j), ∃ z : ZMod (2 ^ f),
      ∃ v : Fin (postPull p k f m G S j),
      (loc h gi s x).val = (u.val * 2 ^ f + z.val) * postPull p k f m G S j + v.val ∧
      (loc h gi s ((gatePull j a c).step x)).val =
        (u.val * 2 ^ f + (z + amountPull j a c u).val) * postPull p k f m G S j + v.val := by
  obtain ⟨u0, v0, H⟩ := split j (fun t => (ZMod.finEquiv (2 ^ f)).symm (x.2.1 t).1)
  have e := H ((ZMod.finEquiv (2 ^ f)).symm (x.2.1 j).1)
  rw [Function.update_eq_self] at e
  have e2 := H ((ZMod.finEquiv (2 ^ f)).symm ((x.2.1 j).1 + c * x.1 a))
  have hp2 : (2 ^ f : ℕ) ^ m = (2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val) := by
    rw [← pow_succ, ← pow_add]
    congr 1; have := j.isLt; omega
  have epackL : pack (2 ^ f) m (fun t => (ZMod.finEquiv (2 ^ f)).symm ((Function.update x.2.1 j ((x.2.1 j).1 + c * x.1 a, (x.2.1 j).2) t).1))
      = pack (2 ^ f) m (fun t => (ZMod.finEquiv (2 ^ f)).symm (Function.update (fun t => (x.2.1 t).1) j ((x.2.1 j).1 + c * x.1 a) t)) := by
    congr 1; funext t
    by_cases ht : t = j <;> simp [ht]
  have epackR : pack (2 ^ f) m (fun t => (ZMod.finEquiv (2 ^ f)).symm ((Function.update x.2.1 j ((x.2.1 j).1 + c * x.1 a, (x.2.1 j).2) t).2))
      = pack (2 ^ f) m (fun t => (ZMod.finEquiv (2 ^ f)).symm (x.2.1 t).2) := by
    congr 1; funext t
    by_cases ht : t = j <;> simp [ht]
  refine ⟨cat (bankIndex p k f x.1) u0, (x.2.1 j).1,
    cat (cat v0 gi) (cat (pack (2 ^ f) m fun t => (ZMod.finEquiv _).symm (x.2.1 t).2)
      (cat (bankIndex p k f x.2.2) s)), ?_⟩
  rw [amountPull_eq, gatePull_step]
  constructor
  · simp only [loc, pos, val, cat_val, e, prePull, postPull]
    rw [finEquiv_symm_val]
    set r := (pack (2 ^ f) m fun t => (ZMod.finEquiv (2 ^ f)).symm (x.2.1 t).2).val
    rw [hp2]; ring
  · simp only [loc, pos, val, cat_val, prePull, postPull]
    rw [epackL, epackR]
    have hdig : ((ZMod.finEquiv (2 ^ f)).symm ((x.2.1 j).1 + c * x.1 a)).val
        = ((x.2.1 j).1 + c * x.1 a).val := finEquiv_symm_val _
    have hupd : (fun t => (ZMod.finEquiv (2 ^ f)).symm
          (Function.update (fun t => (x.2.1 t).1) j ((x.2.1 j).1 + c * x.1 a) t))
        = Function.update (fun t => (ZMod.finEquiv (2 ^ f)).symm (x.2.1 t).1) j
            ((ZMod.finEquiv (2 ^ f)).symm ((x.2.1 j).1 + c * x.1 a)) := by
      funext t; by_cases ht : t = j <;> simp [ht]
    rw [hupd, e2, hdig]
    set r := (pack (2 ^ f) m fun t => (ZMod.finEquiv (2 ^ f)).symm (x.2.1 t).2).val
    rw [hp2]; ring

#print axioms stridePull_head
#print axioms gatePull_step
#print axioms amountPull_eq
#print axioms pullScalarPieces
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFirst
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

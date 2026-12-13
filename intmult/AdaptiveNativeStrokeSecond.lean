/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFeed

/-! Single scalar gather pull on the SECOND main digit, the
`postRightPieces` analogue of slim15 `StrokePostRight` combined with
slim14 `StrokePullSecond.pull_second_pieces`.

The gate is `Gate.pull j (gatherHomSecond a₀ c)`, where the gather
homomorphism reads ONE left-reserve coordinate `a₀` and adds
`c * x.1 a₀` to the second component of main pair `j` only (first
component, all other pairs, and both reserves unchanged).

Layout (`AstraPivot.loc`, slim14 split): prefix
`preCountSecond = radix * (2^f)^m * G * (2^f)^j.val` is
`cat (cat (cat (bankIndex x.1) (firsts pack)) g) (seconds-before-j)`,
the changed digit `z = (x.2.1 j).2`, and suffix
`postCountSecond = (2^f)^(m-1-j.val) * (radix * S)`.

Stride first: inside the prefix, the source digit `x.1 a₀` sits in
the most-significant `bankIndex` block, at stride
`strideSecond = (G * ((2^f)^m * rest a₀ f)) * (2^f)^j.val`
(the trailing seconds-before-`j` block, then the `rest a₀ f` block
after `a₀` inside the bank pack).  With `headSecond = front a₀ f`,
`headSecond * 2^f * strideSecond = preCountSecond` (for `0 < G`
both are positive), by `width`.

The gather offset is the Dose-like modular tap on the prefix:
`amountSecond u = c * ((u.val / strideSecond) % 2^f)`.
`amountSecond_eq` reads it back on the physical prefix of `x`, and
`pullSecondGatherPieces` is the full ordinal equality at
`AstraPivot.loc`.  No `Fast` claim is made.  All `p k f m G S N`,
axis `a₀`, index `j`, and coefficient `c` vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSecond
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.NearSquareRoot.Interchange
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

/-- Slim14 prefix count for the second-digit split at `j`. -/
abbrev preCountSecond (p k f m G : ℕ) (j : Fin m) :=
  (2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val

/-- Slim14 suffix count for the second-digit split at `j`. -/
abbrev postCountSecond (p k f m S : ℕ) (j : Fin m) :=
  (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ hammingReserve p k * S)

/-- Stride `L` of the source reserve coordinate `a₀` inside a prefix
ordinal: trailing `(2^f)^j.val` seconds block, the `(2^f)^m` firsts
pack and `G` block, and inside `bankIndex` the `rest a₀ f` block
following `a₀`. -/
def strideSecond (j : Fin m) (a : AstraPivot.Axis p k) : ℕ :=
  G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val

/-- Explicit head quotient: `headSecond * 2^f * strideSecond = pre`. -/
def headSecond (a : AstraPivot.Axis p k) : ℕ :=
  front a f

theorem strideSecond_head (hG : 0 < G) (j : Fin m) (a : AstraPivot.Axis p k) :
    0 < strideSecond (f := f) (G := G) j a ∧ 0 < headSecond (f := f) a ∧
      headSecond (f := f) a * 2 ^ f * strideSecond (f := f) (G := G) j a
        = preCountSecond p k f m G j := by
  have h2 : 0 < 2 ^ f := pow_pos (by norm_num) f
  refine ⟨?_, pow_pos h2 _, ?_⟩
  · show 0 < G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val
    exact Nat.mul_pos (Nat.mul_pos hG (Nat.mul_pos (pow_pos h2 m) (pow_pos h2 _)))
      (pow_pos h2 _)
  · show front a f * 2 ^ f * (G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val)
      = (2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val
    have hw := width a f
    calc front a f * 2 ^ f * (G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val)
        = (front a f * 2 ^ f * rest a f) * ((2 ^ f) ^ m * G * (2 ^ f) ^ j.val) := by ring
      _ = (2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val := by
          rw [hw]; ring

/-- Single-coordinate gather hom: `(0, c * y a₀)`, second component only. -/
def gatherHomSecond (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Reserve p k (2 ^ f) →+ Pair (2 ^ f) where
  toFun y := (0, c * y a)
  map_zero' := by simp
  map_add' := by
    intro x y
    show (0, c * (x + y) a) = (0, c * x a) + (0, c * y a)
    simp [mul_add, Pi.add_apply]

theorem gatherHomSecond_apply (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (y : Reserve p k (2 ^ f)) :
    gatherHomSecond a c y = (0, c * y a) := rfl

/-- The scalar gather pull gate on the second main digit at `j`. -/
def gateGatherSecond (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    Gate p k (2 ^ f) m :=
  .pull j (gatherHomSecond a c)

theorem gateGatherSecond_free (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) : (gateGatherSecond j a c).calls = [] := rfl

theorem gateGatherSecond_step (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) (x : Addr p k (2 ^ f) m) :
    (gateGatherSecond j a c).step x =
      (x.1, Function.update x.2.1 j ((x.2.1 j).1, (x.2.1 j).2 + c * x.1 a), x.2.2) := by
  simp only [gateGatherSecond, Gate.step, gatherHomSecond_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext t
  by_cases ht : t = j
  · subst ht; simp [Prod.ext_iff]
  · simp [Function.update_of_ne ht]

/-- Dose-like gather offset: `c` times the modular digit tap at
`strideSecond` on the prefix. -/
def amountSecond (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (preCountSecond p k f m G j)) : ZMod (2 ^ f) :=
  c * (((u.val / strideSecond (f := f) (G := G) j a) % 2 ^ f : ℕ) : ZMod (2 ^ f))

theorem amountSecond_modTap (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) (u : Fin (preCountSecond p k f m G j)) :
    amountSecond j a c u
      = c * (((u.val / (G * ((2 ^ f) ^ m * rest a f) * (2 ^ f) ^ j.val)) % 2 ^ f : ℕ)
          : ZMod (2 ^ f)) := rfl

private theorem div_block_right {A C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / C = A := by
  have e : A * C + r = r + C * A := by ring
  rw [e, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, zero_add]

private theorem div_block_mul {A B C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / (B * C) = A / B := by
  have e : B * C = C * B := by ring
  rw [e, ← Nat.div_div_eq_div_mul, div_block_right hC hr]

private theorem digitVal {n : ℕ} [NeZero n] (w : ZMod n) :
    ((ZMod.finEquiv n).symm w).val = w.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem amountSecond_eq (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (gi : Fin G) (x : Addr p k (2 ^ f) m) (u0 : Fin ((2 ^ f) ^ j.val)) :
    amountSecond j a c
        (cat (cat (cat (bankIndex p k f x.1)
          (pack (2 ^ f) m fun t => (ZMod.finEquiv _).symm (x.2.1 t).1)) gi) u0)
      = c * x.1 a := by
  have hN : (0 : ℕ) < 2 ^ f := pow_pos (by norm_num) f
  have hT : 0 < (2 ^ f) ^ j.val := pow_pos hN _
  have hB : 0 < (2 ^ f) ^ m := pow_pos hN _
  have hR : 0 < rest a f := pow_pos hN _
  have hG : 0 < G := by have := gi.isLt; omega
  set bank := (bankIndex p k f x.1).val with hbankdef
  set l := pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm (x.2.1 t).1) with hldef
  have hval : (cat (cat (cat (bankIndex p k f x.1) l) gi) u0).val
      = (((bank * (2 ^ f) ^ m + l.val) * G + gi.val) * (2 ^ f) ^ j.val + u0.val) := by
    simp only [cat_val, hbankdef, hldef]
  have step1 : (cat (cat (cat (bankIndex p k f x.1) l) gi) u0).val
        / strideSecond (f := f) (G := G) j a
      = ((bank * (2 ^ f) ^ m + l.val) * G + gi.val) / (G * ((2 ^ f) ^ m * rest a f)) := by
    rw [hval]
    exact div_block_mul hT u0.isLt
  have step2 : ((bank * (2 ^ f) ^ m + l.val) * G + gi.val)
        / (G * ((2 ^ f) ^ m * rest a f))
      = (bank * (2 ^ f) ^ m + l.val) / ((2 ^ f) ^ m * rest a f) := by
    rw [show G * ((2 ^ f) ^ m * rest a f) = ((2 ^ f) ^ m * rest a f) * G from by ring]
    exact div_block_mul hG gi.isLt
  have step3 : (bank * (2 ^ f) ^ m + l.val) / ((2 ^ f) ^ m * rest a f)
      = bank / rest a f := by
    rw [show (2 ^ f) ^ m * rest a f = rest a f * (2 ^ f) ^ m from by ring]
    exact div_block_mul hB l.isLt
  have hmod : ((cat (cat (cat (bankIndex p k f x.1) l) gi) u0).val
        / strideSecond (f := f) (G := G) j a) % 2 ^ f
      = (bank / rest a f) % 2 ^ f := by rw [step1, step2, step3]
  have hdig : (bank / rest a f) % 2 ^ f = (x.1 a).val := by
    obtain ⟨ub, vb, Hb⟩ := splitBank a x.1
    have e := Hb (x.1 a)
    rw [Function.update_eq_self] at e
    rw [hbankdef, e]
    have hdiv : ((ub.val * 2 ^ f + (x.1 a).val) * rest a f + vb.val) / rest a f
        = ub.val * 2 ^ f + (x.1 a).val := div_block_right hR vb.isLt
    rw [hdiv]
    haveI : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
    have hlt : (x.1 a).val < 2 ^ f := ZMod.val_lt _
    have e2 : ub.val * 2 ^ f + (x.1 a).val = (x.1 a).val + 2 ^ f * ub.val := by ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  show c * ((((cat (cat (cat (bankIndex p k f x.1) l) gi) u0).val
        / strideSecond (f := f) (G := G) j a) % 2 ^ f : ℕ) : ZMod (2 ^ f)) = _
  rw [hmod, hdig, ZMod.natCast_zmod_val]

/-- Arbitrary replacement of one second main digit: same prefix/suffix
inside the seconds pack (slim14 `split_second`). -/
theorem split_second (j : Fin m) (y : Fin m → ZMod (2 ^ f)) :
    ∃ u : Fin ((2 ^ f) ^ j.val), ∃ v : Fin ((2 ^ f) ^ (m - 1 - j.val)), ∀ w : ZMod (2 ^ f),
    (pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm (Function.update y j w t))).val
      = (u.val * 2 ^ f + w.val) * (2 ^ f) ^ (m - 1 - j.val) + v.val := by
  obtain ⟨u, v, h⟩ := AstraTri.split j
    (fun t => (ZMod.finEquiv (2 ^ f)).symm (y t))
  refine ⟨u, v, fun w => ?_⟩
  have e : (fun t => (ZMod.finEquiv (2 ^ f)).symm (Function.update y j w t))
      = Function.update (fun t => (ZMod.finEquiv (2 ^ f)).symm (y t)) j
          ((ZMod.finEquiv (2 ^ f)).symm w) := by
    funext t; by_cases ht : t = j <;> simp [ht]
  rw [e, h, digitVal]

private theorem hp2 (j : Fin m) :
    (2 ^ f : ℕ) ^ m = (2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val) := by
  rw [← pow_succ, ← pow_add]
  congr 1; have := j.isLt; omega

/-- Full ordinal equality for the single scalar gather pull on the
SECOND main digit: same prefix `u` (the physical slim14 prefix of
`x`), changed digit `z + amountSecond u`, same suffix `v`.  This is
the `postRightPieces` analogue with the modular prefix tap. -/
theorem pullSecondGatherPieces (h : Capacity p k f m G S = N)
    (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (gi : Fin G) (s : Fin S) (x : Addr p k (2 ^ f) m) :
    ∃ u : Fin (preCountSecond p k f m G j), ∃ z : ZMod (2 ^ f),
      ∃ v : Fin (postCountSecond p k f m S j),
      (loc h gi s x).val = (u.val * 2 ^ f + z.val) * postCountSecond p k f m S j + v.val ∧
      (loc h gi s ((gateGatherSecond j a c).step x)).val =
        (u.val * 2 ^ f + (z + amountSecond j a c u).val)
          * postCountSecond p k f m S j + v.val := by
  obtain ⟨u0, v0, H⟩ := split_second j (fun t => (x.2.1 t).2)
  have e := H ((x.2.1 j).2); rw [Function.update_eq_self] at e
  have e2 := H ((x.2.1 j).2 + c * x.1 a)
  have epackL : pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm
        ((Function.update x.2.1 j ((x.2.1 j).1, (x.2.1 j).2 + c * x.1 a)) t).1)
      = pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm (x.2.1 t).1) := by
    congr 1; funext t
    by_cases ht : t = j <;> simp [ht]
  have epackR : pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm
        ((Function.update x.2.1 j ((x.2.1 j).1, (x.2.1 j).2 + c * x.1 a)) t).2)
      = pack (2 ^ f) m (fun t => (ZMod.finEquiv _).symm
        (Function.update (fun t => (x.2.1 t).2) j ((x.2.1 j).2 + c * x.1 a) t)) := by
    congr 1; funext t
    by_cases ht : t = j <;> simp [ht]
  refine ⟨cat (cat (cat (bankIndex p k f x.1)
      (pack (2 ^ f) m fun t => (ZMod.finEquiv _).symm (x.2.1 t).1)) gi) u0,
    (x.2.1 j).2,
    cat v0 (cat (bankIndex p k f x.2.2) s), ?_, ?_⟩
  · simp only [loc, pos, val, cat_val, e, preCountSecond, postCountSecond]
    set r := (pack (2 ^ f) m fun t => (ZMod.finEquiv _).symm (x.2.1 t).1).val
    rw [hp2 j]; ring
  · rw [amountSecond_eq j a c gi x u0, gateGatherSecond_step]
    simp only [loc, pos, val, cat_val, preCountSecond, postCountSecond]
    rw [epackL, epackR, e2]
    set r := (pack (2 ^ f) m fun t => (ZMod.finEquiv _).symm (x.2.1 t).1).val
    rw [hp2 j]; ring

#print axioms strideSecond_head
#print axioms gateGatherSecond_step
#print axioms amountSecond_eq
#print axioms pullSecondGatherPieces
end
end AdaptiveTape.NativeSite.AstraMint.StrokeSecond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

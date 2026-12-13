/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFieldInv
import AdaptiveNativePolyMul

/-!
# Stroke pull (`align`) coefficients as `Poly` tally arithmetic, all `n`

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and
04 (§1: trace by construction) of `intmult-handoff/completion-proof`, and
the exact closed form of `StrokeAlignCode.pullL`/`pullR`
(`AdaptiveNativeStrokeAlignCode`, read but not imported), this file builds,
uniformly for **every** modulus `n` (composite included; no primality, no
hardcoded `m`/`p`), the compact `Poly` control

`pullPair (tally n, tally c.val, side, weight, refWeight) =
  (tally (tsgn side * d).val, tally (-(tsgn side * d)).val)`,
`d = c * (ind refWeight - ind weight)`,

where `ind b = if b then 1 else 0`, `tsgn side = if side then 1 else -1`
in `ZMod n`, `c` is the (already inverted, cf.
`StrokeMinor.FieldInv28.invTally_zmod` for prime moduli) coefficient at
the selected physical point, `weight`/`refWeight` are the point/reference
weights.  Morphology: `Poly` leaves `mulTally`/`modTally`/`addTally`/
`subTally` of `AdaptiveNativePrice` (`AdaptiveNativePolyMul` import),
`Poly.choose` (`bif`) for indicator/sign, reductions mod `n` after every
scalar operation (chapter 03 §3).  No downstream/WalshVisit imports, no
`StrokeAlignCode` import.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.PullArith38

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.FieldInv28

/-- Physical input: `(modulus, c, side, weight, refWeight)`. -/
abbrev PullIn := Tally × Tally × Bool × Bool × Bool

/-- Indicator tally: `tally 1` if `b`, else `[]`. -/
def indT (b : Bool) : Tally := bif b then tally 1 else []

/-- Subtraction modulo `n` on tallies: `(a + n - (b % n)) % n`. -/
def subModT (q : Tally × Tally × Tally) : Tally :=
  modTally (subTally (addTally (q.2.1, q.1), modTally (q.2.2, q.1)), q.1)

/-- Negation modulo `n` on tallies: `(n - (a % n)) % n`. -/
def negT (q : Tally × Tally) : Tally :=
  modTally (subTally (q.1, modTally (q.2, q.1)), q.1)

/-- Multiplication modulo `n` on tallies: `(a * b) % n`. -/
def mulModT (q : Tally × Tally × Tally) : Tally :=
  modTally (mulTally (q.2.1, q.2.2), q.1)

/-- Turn-sign tally at the input side: `1` if `side`, else `-1 mod n`. -/
def sgnT (q : PullIn) : Tally :=
  bif q.2.2.1 then tally 1 else negT (q.1, tally 1)

/-- Weight difference `refWeight - weight` modulo `n`. -/
def diffT (q : PullIn) : Tally :=
  subModT (q.1, indT q.2.2.2.2, indT q.2.2.2.1)

/-- `d = c * (refWeight - weight)` modulo `n`. -/
def dTally (q : PullIn) : Tally :=
  mulModT (q.1, q.2.1, diffT q)

/-- Left pull coefficient `tsgn side * d` modulo `n`. -/
def leftTally (q : PullIn) : Tally :=
  mulModT (q.1, sgnT q, dTally q)

/-- **The pair of pull tallies** `(tsgn side * d, -(tsgn side * d))`. -/
def pullPair (q : PullIn) : Tally × Tally :=
  (leftTally q, negT (q.1, leftTally q))

@[fun_prop]
theorem indT_poly : Poly indT := by
  unfold indT
  fun_prop

@[fun_prop]
theorem subModT_poly : Poly subModT := by
  unfold subModT
  fun_prop

@[fun_prop]
theorem negT_poly : Poly negT := by
  unfold negT
  fun_prop

@[fun_prop]
theorem mulModT_poly : Poly mulModT := by
  unfold mulModT
  fun_prop

@[fun_prop]
theorem sgnT_poly : Poly sgnT := by
  unfold sgnT
  fun_prop

@[fun_prop]
theorem diffT_poly : Poly diffT := by
  unfold diffT
  fun_prop

@[fun_prop]
theorem dTally_poly : Poly dTally := by
  unfold dTally
  fun_prop

@[fun_prop]
theorem leftTally_poly : Poly leftTally := by
  unfold leftTally
  fun_prop

/-- **`pullPair` is `Poly`** on `(n, c, side, weight, refWeight)`. -/
@[fun_prop]
theorem pullPair_poly : Poly pullPair := by
  unfold pullPair
  fun_prop

/-! ## Exact `ZMod n` semantics: one cast lemma per scalar tally op -/

/-- If `v < n` and `(v : ZMod n) = x` then `v = x.val`. -/
theorem val_eq_of_cast {n v : ℕ} (hn : 0 < n) (hv : v < n)
    {x : ZMod n} (h : (v : ZMod n) = x) : v = x.val := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [← h]
  exact (ZMod.val_cast_of_lt hv).symm

/-- `(a + n - (b % n)) % n` cast to `ZMod n` is `a - b`, for `0 < n`. -/
theorem cast_subModNat {n a b : ℕ} (hn : 0 < n) :
    (((a + n - b % n) % n : ℕ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  have hle : b % n ≤ a + n := by have h := Nat.mod_lt b hn; omega
  have hcast : ((a + n - b % n : ℕ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
    rw [Nat.cast_sub hle]
    push_cast
    simp [ZMod.natCast_self]
  rw [ZMod.natCast_mod]
  exact hcast

/-- Exact subtraction-mod-`n` on arbitrary tallies at a positive modulus. -/
theorem subModT_tally {n : ℕ} (hn : 0 < n) (aT bT : Tally) :
    subModT (tally n, aT, bT) =
      tally (((aT.length : ZMod n) - (bT.length : ZMod n)).val) := by
  have hlen : (subModT (tally n, aT, bT)).length =
      (aT.length + n - bT.length % n) % n := by
    conv_lhs => rw [tally_eq_len aT, tally_eq_len bT]
    simp [subModT, mulTally_tally, modTally_tally, subTally_tally,
      addTally_tally, tally_length]
  apply tally_eq_of_length
  rw [hlen, tally_length]
  exact val_eq_of_cast hn (Nat.mod_lt _ hn) (cast_subModNat hn)

/-- Exact negation-mod-`n` on an arbitrary tally at a positive modulus. -/
theorem negT_tally {n : ℕ} (hn : 0 < n) (aT : Tally) :
    negT (tally n, aT) = tally (-(aT.length : ZMod n)).val := by
  have hlen : (negT (tally n, aT)).length =
      (n - aT.length % n) % n := by
    conv_lhs => rw [tally_eq_len aT]
    simp [negT, modTally_tally, subTally_tally, tally_length]
  apply tally_eq_of_length
  rw [hlen, tally_length]
  apply val_eq_of_cast hn (Nat.mod_lt _ hn)
  have h := cast_subModNat (n := n) (a := 0) (b := aT.length) hn
  simpa using h

/-- Exact multiplication-mod-`n` on arbitrary tallies at a positive modulus. -/
theorem mulModT_tally {n : ℕ} (hn : 0 < n) (aT bT : Tally) :
    mulModT (tally n, aT, bT) =
      tally (((aT.length : ZMod n) * (bT.length : ZMod n)).val) := by
  have hlen : (mulModT (tally n, aT, bT)).length =
      (aT.length * bT.length) % n := by
    conv_lhs => rw [tally_eq_len aT, tally_eq_len bT]
    simp [mulModT, mulTally_tally, modTally_tally, tally_length]
  apply tally_eq_of_length
  rw [hlen, tally_length]
  apply val_eq_of_cast hn (Nat.mod_lt _ hn)
  rw [ZMod.natCast_mod]
  push_cast
  rfl

/-- Indicator tally length, cast: `(indT b).length = indZ b` in `ZMod n`. -/
theorem indT_length_cast (n : ℕ) (b : Bool) :
    ((indT b).length : ZMod n) = if b then 1 else 0 := by
  cases b <;> simp [indT, tally_length]

/-- Sign tally length, cast: `(sgnT q).length = tsgn q.side` in `ZMod n`. -/
theorem sgnT_length_cast {n : ℕ} (hn : 0 < n) (side : Bool) (cT : Tally)
    (w r : Bool) :
    ((sgnT (tally n, cT, side, w, r)).length : ZMod n) =
      if side then 1 else -1 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  cases side with
  | false =>
    simp only [sgnT, Bool.false_eq_true, Bool.cond_false, Prod.fst, Prod.snd]
    rw [negT_tally hn (tally 1), tally_length]
    simp
  | true =>
    simp [sgnT, tally_length]

/-! ## The target coefficients in `ZMod n` -/

/-- Indicator in `ZMod n`. -/
def indZ {n : ℕ} (b : Bool) : ZMod n := if b then 1 else 0

/-- Turn sign in `ZMod n`. -/
def tsgnZ {n : ℕ} (side : Bool) : ZMod n := if side then 1 else -1

/-- The pull difference `d = c * (refWeight - weight)` in `ZMod n`. -/
def dZ {n : ℕ} (c : ZMod n) (w r : Bool) : ZMod n :=
  c * (indZ r - indZ w)

/-- Exact `d`: `dTally` on tally inputs is the tally of `(dZ c w r).val`
for every `0 < n` (composite included), every `c : ZMod n`, every `w r`. -/
theorem dTally_zmod {n : ℕ} (hn : 0 < n) (c : ZMod n) (w r : Bool) :
    dTally (tally n, tally c.val, true, w, r) = tally (dZ c w r).val ∧
    dTally (tally n, tally c.val, false, w, r) = tally (dZ c w r).val := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hc : ((tally c.val).length : ZMod n) = c := by
    simp [tally_length, ZMod.natCast_val, ZMod.cast_id]
  have hdiff : diffT (tally n, tally c.val, true, w, r) =
      tally ((indZ (n := n) r - indZ (n := n) w).val) := by
    unfold diffT
    rw [subModT_tally hn]
    congr 2
    rw [indT_length_cast, indT_length_cast]
    rfl
  have key : ∀ side : Bool,
      dTally (tally n, tally c.val, side, w, r) = tally (dZ c w r).val := by
    intro side
    unfold dTally
    rw [mulModT_tally hn]
    have hdiff' : diffT (tally n, tally c.val, side, w, r) =
        tally ((indZ (n := n) r - indZ (n := n) w).val) := by
      unfold diffT
      rw [subModT_tally hn]
      congr 2
      rw [indT_length_cast, indT_length_cast]
      rfl
    rw [hdiff']
    simp only [tally_length, hc]
    congr 2
    have hcast : ((((indZ (n := n) r - indZ (n := n) w).val) : ℕ) : ZMod n) =
        indZ (n := n) r - indZ (n := n) w := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [hcast]
    simp [dZ, ZMod.natCast_val, ZMod.cast_id]
  exact ⟨key true, key false⟩

/-- **Main theorem**: for every `0 < n` (no primality), every
`c : ZMod n` and all booleans, `pullPair` on the tally input is exactly
the pair of tallies of the `StrokeAlignCode.pullL`/`pullR` coefficients
`(tsgn side * d, -(tsgn side * d))`, `d = c * (refWeight - weight)`. -/
theorem pullPair_zmod {n : ℕ} (hn : 0 < n) (c : ZMod n)
    (side w r : Bool) :
    pullPair (tally n, tally c.val, side, w, r) =
      (tally (tsgnZ side * dZ c w r).val,
        tally (-(tsgnZ side * dZ c w r)).val) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hd : dTally (tally n, tally c.val, side, w, r) =
      tally (dZ c w r).val := by
    cases side with
    | true => exact (dTally_zmod hn c w r).1
    | false => exact (dTally_zmod hn c w r).2
  have hleft : leftTally (tally n, tally c.val, side, w, r) =
      tally (tsgnZ side * dZ c w r).val := by
    unfold leftTally
    rw [mulModT_tally hn, hd]
    simp only [tally_length]
    rw [sgnT_length_cast hn]
    congr 2
    have hcast : (((dZ c w r).val : ℕ) : ZMod n) = dZ c w r := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [hcast]
    rfl
  unfold pullPair
  rw [hleft, negT_tally hn, tally_length]
  congr 1
  congr 2
  have hcast : (((tsgnZ side * dZ c w r).val : ℕ) : ZMod n) =
      tsgnZ side * dZ c w r := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [hcast]

/-- Length form: both output lengths are the `.val`s above, hence `< n`. -/
theorem pullPair_zmod_length {n : ℕ} (hn : 0 < n) (c : ZMod n)
    (side w r : Bool) :
    (pullPair (tally n, tally c.val, side, w, r)).1.length =
        (tsgnZ side * dZ c w r).val ∧
      (pullPair (tally n, tally c.val, side, w, r)).2.length =
        (-(tsgnZ side * dZ c w r)).val := by
  rw [pullPair_zmod hn c side w r]
  simp [tally_length]

/-- Cast form: the output tally lengths, read back in `ZMod n`, are
exactly `tsgn side * d` and its negation. -/
theorem pullPair_zmod_cast {n : ℕ} (hn : 0 < n) (c : ZMod n)
    (side w r : Bool) :
    ((pullPair (tally n, tally c.val, side, w, r)).1.length : ZMod n) =
        tsgnZ side * dZ c w r ∧
      ((pullPair (tally n, tally c.val, side, w, r)).2.length : ZMod n) =
        -(tsgnZ side * dZ c w r) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h1, h2⟩ := pullPair_zmod_length hn c side w r
  rw [h1, h2]
  constructor <;> simp [ZMod.natCast_val, ZMod.cast_id]

/-- Prime-modulus corollary: feeding the `StrokeFieldInv` inverse tally
`invTally (tally p, tally a.val) = tally (a⁻¹).val` as the coefficient
`c = a⁻¹` gives exactly the pull pair above, for every prime `p`. -/
theorem pullPair_prime_inv {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (side w r : Bool) :
    pullPair (tally p, invTally (tally p, tally a.val), side, w, r) =
      (tally (tsgnZ side * dZ a⁻¹ w r).val,
        tally (-(tsgnZ side * dZ a⁻¹ w r)).val) := by
  rw [invTally_zmod a]
  exact pullPair_zmod (Fact.out : p.Prime).pos a⁻¹ side w r

#print axioms pullPair_poly
#print axioms subModT_tally
#print axioms negT_tally
#print axioms mulModT_tally
#print axioms dTally_zmod
#print axioms pullPair_zmod
#print axioms pullPair_zmod_cast
#print axioms pullPair_prime_inv

end AdaptiveTape.StrokeMinor.PullArith38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Native physical rank: digit decoding of `shiftFieldRowOrder` and the
corresponding split of the flat binary phrase into coefficient words.
Uniform in all inputs: `g`, `v`, `r`, `i` are universally quantified. -/

namespace AdaptiveTape.NativeGood

open Polynomial
open OAI.Computability.IntegerMultiplication.Bits

/-- Low `d` bits first, then the remaining high bits. -/
theorem phrase_split_nat {d s r : ℕ} (hr : r < 2 ^ (d + s)) :
    phrase (d + s) r = phrase d (r % 2 ^ d) ++ phrase s (r / 2 ^ d) := by
  have hdiv : r / 2 ^ d < 2 ^ s :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2
      (by simpa [pow_add, Nat.mul_comm] using hr)
  have hmod := Nat.mod_lt r (Nat.two_pow_pos d)
  apply word_inject
  · simp [phrase_length]
  · rw [value_phrase hr, value_append, phrase_length, value_phrase hmod,
      value_phrase hdiv]
    exact (Nat.mod_add_div r (2 ^ d)).symm

/-- The `i`-th coefficient of `shiftFieldRowOrder hg v r` is the field
element indexed by the `i`-th mixed-radix digit of `r`, by the
`finFunctionFinEquiv` digit formula. -/
theorem shiftFieldRowOrder_apply_digit {g : (ZMod 2)[X]} (hg : g.Monic)
    (v : ℕ) (r : Fin ((2 ^ g.natDegree) ^ v)) (i : Fin v) :
    shiftFieldRowOrder hg v r i =
      (shiftFieldIndex hg).symm
        ⟨r.val / (2 ^ g.natDegree) ^ i.val % (2 ^ g.natDegree),
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have hdigit : ((finFunctionFinEquiv.symm r) i).val =
      r.val / (2 ^ g.natDegree) ^ i.val % (2 ^ g.natDegree) :=
    finFunctionFinEquiv_symm_apply_val r i
  have hrow : shiftFieldRowOrder hg v r i =
      (shiftFieldIndex hg).symm ((finFunctionFinEquiv.symm r) i) := rfl
  rw [hrow]
  congr 1

theorem shiftFieldIndex_shiftFieldRowOrder {g : (ZMod 2)[X]} (hg : g.Monic)
    (v : ℕ) (r : Fin ((2 ^ g.natDegree) ^ v)) :
    (fun i => shiftFieldIndex hg (shiftFieldRowOrder hg v r i)) =
      fun i => (⟨r.val / (2 ^ g.natDegree) ^ i.val % (2 ^ g.natDegree),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ g.natDegree)) := by
  funext i
  rw [shiftFieldRowOrder_apply_digit hg v r i, Equiv.apply_symm_apply]

/-- The flat phrase of a packed row is the flattening, in coefficient
order, of the coefficient `phrase` words of its mixed-radix digits. -/
theorem phrase_eq_flatten_ofFn_digits {d v : ℕ} (r : Fin ((2 ^ d) ^ v)) :
    phrase (d * v) r.val =
      (List.ofFn (fun i : Fin v =>
        phrase d ((finFunctionFinEquiv.symm r) i).val)).flatten := by
  induction v with
  | zero => simp [phrase]
  | succ v ih =>
    -- q is r with its least significant digit removed
    have hqbound : r.val / 2 ^ d < (2 ^ d) ^ v := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]
      have hr : r.val < (2 ^ d) ^ v * 2 ^ d := by
        have h := r.isLt
        have h2 : r.val < 2 ^ d * (2 ^ d) ^ v := by simpa [pow_succ'] using h
        rwa [Nat.mul_comm] at h2
      exact hr
    let q : Fin ((2 ^ d) ^ v) := ⟨r.val / 2 ^ d, hqbound⟩
    have hlen : d * (v + 1) = d + d * v := by ring
    have hbound : r.val < 2 ^ (d + d * v) := by
      have hr : r.val < (2 ^ d) ^ (v + 1) := r.isLt
      have heq : (2 ^ d) ^ (v + 1) = 2 ^ (d + d * v) := by
        rw [← pow_mul, hlen]
      omega
    have hsplit := phrase_split_nat (d := d) (s := d * v) hbound
    have hhead : r.val % 2 ^ d = ((finFunctionFinEquiv.symm r) 0).val := by
      rw [finFunctionFinEquiv_symm_apply_val]
      simp
    have htail : ∀ i : Fin v,
        ((finFunctionFinEquiv.symm q) i).val =
          ((finFunctionFinEquiv.symm r) i.succ).val := by
      intro i
      rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
      show (r.val / 2 ^ d) / (2 ^ d) ^ i.val % 2 ^ d =
        r.val / (2 ^ d) ^ (i.val + 1) % 2 ^ d
      have hden : (2 ^ d) ^ (i.val + 1) = 2 ^ d * (2 ^ d) ^ i.val := pow_succ' _ _
      rw [Nat.div_div_eq_div_mul, hden]
    have hq : phrase (d * v) (r.val / 2 ^ d) =
        (List.ofFn (fun i : Fin v =>
          phrase d ((finFunctionFinEquiv.symm q) i).val)).flatten := ih q
    rw [hlen, hsplit, hhead, hq, List.ofFn_succ, List.flatten_cons]
    congr 1
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    exact congrArg (phrase d) (htail i)

/-- Digits written explicitly as `r.val / (2 ^ d) ^ i.val % (2 ^ d)`. -/
theorem phrase_eq_flatten_ofFn_digitExplicit {d v : ℕ}
    (r : Fin ((2 ^ d) ^ v)) :
    phrase (d * v) r.val =
      List.flatten (List.ofFn (fun i : Fin v =>
        phrase d (r.val / (2 ^ d) ^ i.val % (2 ^ d)))) := by
  rw [phrase_eq_flatten_ofFn_digits r]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext i
  rw [finFunctionFinEquiv_symm_apply_val]

/-- For the shift-field modulus, the flat physical word of a packed row is
the flattening of the coefficient words of `shiftFieldRowOrder hg v r`. -/
theorem phrase_eq_flatten_shiftFieldRowOrder_words {g : (ZMod 2)[X]}
    (hg : g.Monic) (v : ℕ) (r : Fin ((2 ^ g.natDegree) ^ v)) :
    phrase (g.natDegree * v) r.val =
      List.flatten (List.ofFn (fun i : Fin v =>
        phrase g.natDegree
          (shiftFieldIndex hg (shiftFieldRowOrder hg v r i)).val)) := by
  rw [phrase_eq_flatten_ofFn_digitExplicit r]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext i
  have h := congrArg Fin.val
    (congrFun (shiftFieldIndex_shiftFieldRowOrder hg v r) i)
  exact congrArg (phrase g.natDegree) h.symm

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.shiftFieldRowOrder_apply_digit
#print axioms AdaptiveTape.NativeGood.phrase_eq_flatten_ofFn_digits
#print axioms AdaptiveTape.NativeGood.phrase_eq_flatten_ofFn_digitExplicit
#print axioms AdaptiveTape.NativeGood.phrase_eq_flatten_shiftFieldRowOrder_words
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

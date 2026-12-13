/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFieldInv

/-!
# Odd prime inverse modulo `2^f` by the uniform tally scan

Per chapters 03 (§3: reductions mod the modulus after every scalar
operation; finite loops over enumerations in runtime order) and 04 (§1:
trace by construction, finite loop concatenates visited indices) of
`intmult-handoff/completion-proof`, this file applies the checked
uniform scan `AdaptiveTape.StrokeMinor.FieldInv28.invTally` (search
over `0, …, N`, hit test `(a * b) % N = 1`) with the modulus
`N = 2^f` — no primality of the modulus is assumed — and the input
tally `tally p` for an odd prime `p > 2` (all parameters `f`, `p`
vary; nothing is hardcoded):

`invTally (tally (2^f), tally p) = tally ((p : ZMod (2^f))⁻¹).val`

for every `f`, including `f = 0` (modulus `1`: no candidate hits since
everything is `0 % 1`, and both sides are the empty tally `[]`).

Since `p` is an odd prime it is coprime to `2`, hence to `2^f`
(`Nat.coprime_pow_right_iff` for `f > 0`); the inverse residue below
`2^f` therefore hits, and the hitting candidate below `2^f` is unique
because `ZMod.inv_eq_of_mul_eq_one` applies to units.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.OddInv38

open AdaptiveTape.StrokeMinor.FieldInv28
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly

/-- The scan used by `invTally` (candidates `tally 0, …, tally N`) is
`Poly`; re-exported here for the odd-inverse application. -/
theorem invTally_odd_poly : Poly invTally :=
  AdaptiveTape.StrokeMinor.FieldInv28.invTally_poly

/-- Length bound for scanned candidates of `invTally (tally N, _)`. -/
theorem cand_length_le (N : ℕ) {t : Tally}
    (ht : t ∈ rangeT (addTally (tally N, [()]))) : t.length ≤ N := by
  rw [AdaptiveTape.StrokeMinor.FieldInv28.invTally_candidates N] at ht
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ht
  rw [← hi]
  simp [tally_length, Nat.le_of_lt_succ i.isLt]

/-- Every `tally k` with `k ≤ N` is a scanned candidate. -/
theorem cand_mem (N k : ℕ) (hk : k < N + 1) :
    tally k ∈ rangeT (addTally (tally N, [()])) := by
  rw [AdaptiveTape.StrokeMinor.FieldInv28.invTally_candidates N]
  exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩

/-- **Main theorem**: for every `f` and every prime `p > 2`,
`invTally (tally (2^f), tally p) = tally ((p : ZMod (2^f))⁻¹).val`
exactly, including `f = 0`.  No primality is assumed for `2^f`; the
input `tally p` is used unnormalized (the hit test reduces products
modulo `2^f`, and `(p : ZMod (2^f))` is its cast). -/
theorem invTally_oddPrime_pow_two (f p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    invTally (tally (2 ^ f), tally p) =
      tally (((p : ZMod (2 ^ f))⁻¹).val) := by
  have hNpos : 0 < 2 ^ f := pow_pos (by norm_num) _
  haveI : NeZero (2 ^ f) := ⟨hNpos.ne'⟩
  set ctrl : Tally × Tally := (tally (2 ^ f), tally p) with hctrl
  set cand : List Tally := rangeT (addTally (tally (2 ^ f), [()])) with hcand
  have hfold : invTally (tally (2 ^ f), tally p) =
      cand.foldl (fun x b => invStep (ctrl, x, b)) [] := by
    simp only [invTally, trek, hctrl, hcand]
  have hhit_iff : ∀ k : ℕ, hitT (ctrl, [], tally k) = true ↔
      (p * k) % (2 ^ f) = 1 := by
    intro k
    have h := hitT_tally_iff (2 ^ f) p k ([] : Tally)
    exact h
  by_cases hf : f = 0
  · -- Modulus `1`: no hit (`x % 1 = 0 ≠ 1`); both sides are `[]`.
    subst hf
    have hspec := fold_invStep_spec ctrl cand []
    have hnohit : ¬ ∃ b ∈ cand, hitT (ctrl, [], b) = true := by
      rintro ⟨b, hb, hhit⟩
      have hb_len_le : b.length ≤ 2 ^ 0 := cand_length_le _ hb
      have hb_eq : b = tally b.length := tally_eq_len b
      rw [hb_eq] at hhit
      rw [hhit_iff] at hhit
      simp [Nat.mod_one] at hhit
    have hres : cand.foldl (fun x b => invStep (ctrl, x, b)) [] = [] := by
      rcases hspec with h | ⟨h, _⟩ | ⟨b, hb, _, hhit⟩
      · rw [h]
      · exact h
      · exact absurd ⟨b, hb, hhit⟩ hnohit
    have hv : (((p : ZMod (2 ^ 0))⁻¹).val) = 0 := by
      have hlt := ZMod.val_lt ((p : ZMod (2 ^ 0))⁻¹)
      simp at hlt ⊢
      omega
    rw [hfold, hres, hv]
    rfl
  · -- `f ≥ 1`: modulus `≥ 2`, `p` coprime to `2^f`, unit inverse hits.
    have hfpos : 0 < f := Nat.pos_of_ne_zero hf
    have hN2 : 2 ≤ 2 ^ f := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hfpos
    have hcop2 : Nat.Coprime p 2 := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hcop : Nat.Coprime p (2 ^ f) :=
      (Nat.coprime_pow_right_iff hfpos p 2).mpr hcop2
    set a : ZMod (2 ^ f) := (p : ZMod (2 ^ f)) with ha
    have hinv_lt : (a⁻¹).val < 2 ^ f := ZMod.val_lt a⁻¹
    have hprod_inv : (p * (a⁻¹).val) % (2 ^ f) = 1 := by
      have hh : ((p * (a⁻¹).val : ℕ) : ZMod (2 ^ f)) = ((1 : ℕ) : ZMod (2 ^ f)) := by
        have h := ZMod.mul_val_inv hcop
        simpa [ha] using h
      have hmod : p * (a⁻¹).val ≡ 1 [MOD 2 ^ f] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
      unfold Nat.ModEq at hmod
      rwa [Nat.mod_eq_of_lt hN2] at hmod
    have hex : ∃ b ∈ cand, hitT (ctrl, [], b) = true :=
      ⟨tally (a⁻¹).val, cand_mem _ _ (Nat.lt_succ_of_lt hinv_lt),
        (hhit_iff _).mpr hprod_inv⟩
    have hne : cand.foldl (fun x b => invStep (ctrl, x, b)) [] ≠ [] :=
      fold_invStep_ne_nil_of_exists ctrl cand hex
    rcases fold_invStep_spec ctrl cand [] with h | ⟨h, _⟩ | ⟨b, hb, hfoldb, hhit⟩
    · exact absurd h hne
    · exact absurd h hne
    · have hb_eq : b = tally b.length := tally_eq_len b
      rw [hb_eq] at hhit
      rw [hhit_iff] at hhit
      have hb_len_le : b.length ≤ 2 ^ f := cand_length_le _ hb
      have hb_len_lt : b.length < 2 ^ f := by
        rcases lt_or_eq_of_le hb_len_le with hlt | heq
        · exact hlt
        · exfalso
          rw [heq] at hhit
          simp at hhit
      have hcast : (b.length : ZMod (2 ^ f)) = a⁻¹ := by
        have hh : ((p * b.length : ℕ) : ZMod (2 ^ f)) = ((1 : ℕ) : ZMod (2 ^ f)) := by
          have hmod : p * b.length ≡ 1 [MOD 2 ^ f] := by
            unfold Nat.ModEq
            rw [hhit, Nat.mod_eq_of_lt hN2]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        push_cast at hh
        have hh2 : a * (b.length : ZMod (2 ^ f)) = 1 := hh
        exact (ZMod.inv_eq_of_mul_eq_one (2 ^ f) a (b.length : ZMod (2 ^ f)) hh2).symm
      have hlen_eq : b.length = (a⁻¹).val := by
        have h1 : ((b.length : ℕ) : ZMod (2 ^ f)) = (((a⁻¹).val : ℕ) : ZMod (2 ^ f)) := by
          rw [hcast, ZMod.natCast_val, ZMod.cast_id]
        have hval := congrArg ZMod.val h1
        rwa [ZMod.val_cast_of_lt hb_len_lt, ZMod.val_cast_of_lt hinv_lt] at hval
      rw [hfold, hfoldb, hb_eq, hlen_eq]

/-- Length form: the output length is exactly `((p : ZMod (2^f))⁻¹).val`. -/
theorem invTally_oddPrime_pow_two_length (f p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (invTally (tally (2 ^ f), tally p)).length =
      (((p : ZMod (2 ^ f))⁻¹).val) := by
  rw [invTally_oddPrime_pow_two f p hp hp2, tally_length]

/-- Cast form: the output tally, read back in `ZMod (2^f)`, is the
inverse of `(p : ZMod (2^f))` (in particular the input `tally p`
need not be normalized). -/
theorem invTally_oddPrime_pow_two_cast (f p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ((invTally (tally (2 ^ f), tally p)).length : ZMod (2 ^ f)) =
      ((p : ZMod (2 ^ f))⁻¹) := by
  haveI : NeZero (2 ^ f) := ⟨(pow_pos (by norm_num : (0:ℕ) < 2) f).ne'⟩
  rw [invTally_oddPrime_pow_two_length f p hp hp2, ZMod.natCast_val, ZMod.cast_id]

#print axioms invTally_odd_poly
#print axioms invTally_oddPrime_pow_two
#print axioms invTally_oddPrime_pow_two_length
#print axioms invTally_oddPrime_pow_two_cast

end AdaptiveTape.StrokeMinor.OddInv38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

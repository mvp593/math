/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.SplitterCoverage
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

namespace IntegerFactoring

open UniqueFactorizationMonoid

private theorem primeMultiset_injective {P : Finset Nat} (hprime : ∀ a ∈ P, a.Prime) :
    Function.Injective (fun xs : Multiset P => (xs.map Subtype.val).prod) := by
  have factors (xs : Multiset P) : normalizedFactors (xs.map Subtype.val).prod = xs.map Subtype.val := by
    apply Nat.factors_multiset_prod_of_irreducible
    intro a ha
    obtain ⟨g, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (Nat.irreducible_iff_prime).mpr (Nat.prime_iff.mp (hprime g g.property))
  intro xs ys h
  apply Multiset.map_injective Subtype.val_injective
  exact (factors xs).symm.trans ((congrArg normalizedFactors h).trans (factors ys))

/-- Products of a fixed number of listed primes stay distinct modulo `p`
when each integer product fits below `p`. -/
theorem primeProduct_card_le_closure {p B k : Nat} [Fact p.Prime] (good : List Nat)
    (hprime : ∀ a ∈ good, a.Prime) (hbound : ∀ a ∈ good, a ≤ B)
    (hcoprime : ∀ a ∈ good, a.Coprime p) (hfit : B ^ k < p) :
    (good.toFinset.card + k - 1).choose k ≤ Nat.card (Subgroup.closure (listedUnits p good)) := by
  classical
  let P := good.toFinset
  let H := Subgroup.closure (listedUnits p good)
  let u (a : P) : H := ⟨ZMod.unitOfCoprime a (hcoprime a (List.mem_toFinset.mp a.property)),
    Subgroup.subset_closure ⟨a, List.mem_toFinset.mp a.property, ZMod.coe_unitOfCoprime ..⟩⟩
  let value (xs : Multiset P) : Nat := (xs.map Subtype.val).prod
  let product (xs : Multiset P) : H := (xs.map u).prod
  have hcast (xs : Multiset P) : ((product xs : (ZMod p)ˣ) : ZMod p) = (value xs : ZMod p) := by
    induction xs using Multiset.induction_on with
    | empty => simp [product, value]
    | cons a xs ih =>
      simp only [product, value, Multiset.map_cons, Multiset.prod_cons, Subgroup.coe_mul,
        Units.val_mul, Nat.cast_mul]
      rw [show ((u a : (ZMod p)ˣ) : ZMod p) = (a.val : ZMod p) from
        ZMod.coe_unitOfCoprime a.val (hcoprime a (List.mem_toFinset.mp a.property)), ih]
  have hsize (s : Sym P k) : value s.val < p := by
    have h : value s.val ≤ B ^ (s.val).card := by
      induction s.val using Multiset.induction_on with
      | empty => simp [value]
      | cons a xs ih =>
        simpa only [value, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.pow_succ'] using
          Nat.mul_le_mul (hbound a (List.mem_toFinset.mp a.property)) ih
    exact h.trans_lt (s.property.symm ▸ hfit)
  let reduce (s : Sym P k) : H := product s.val
  have hinj : Function.Injective reduce := by
    intro s t h
    have he := congrArg (fun x : H => ((x : (ZMod p)ˣ) : ZMod p).val) h
    change ((product s.val : (ZMod p)ˣ) : ZMod p).val = ((product t.val : (ZMod p)ˣ) : ZMod p).val at he
    rw [hcast, hcast, ZMod.val_natCast_of_lt (hsize s), ZMod.val_natCast_of_lt (hsize t)] at he
    exact Subtype.ext (primeMultiset_injective (fun a ha => hprime a (List.mem_toFinset.mp ha)) he)
  have hc := Nat.card_le_card_of_injective reduce hinj
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_coe] at hc
  exact hc

/-- A dense list of primes has small index in the units modulo a prime
divisor. The numerical bound uses only the public bit length and window. -/
theorem listedPrime_index_le {n p bits β : Nat} [Fact p.Prime]
    (hn : 0 < n) (hpn : p ∣ n) (hbits : n < 2 ^ bits) (hβ : 0 < β) (good : List Nat)
    (hprime : ∀ a ∈ good, a.Prime) (hbound : ∀ a ∈ good, a ≤ 2 ^ β)
    (hcoprime : ∀ a ∈ good, a.Coprime p) (hdense : 2 ^ β ≤ 3 * β * good.toFinset.card) :
    (Subgroup.closure (listedUnits p good)).index ≤ 2 ^ β * 2 ^ (bits * Nat.clog 2 (6 * bits) / β) := by
  let B := 2 ^ β
  let k := Nat.log B (p - 1)
  let H := Subgroup.closure (listedUnits p good)
  have hp : p.Prime := Fact.out
  have hk : B ^ k ≤ p - 1 := Nat.pow_log_le_self B (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hnext : p - 1 < B ^ (k + 1) := Nat.lt_pow_succ_log_self (Nat.one_lt_pow hβ.ne' (by decide)) _
  have hused : β * k ≤ bits := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    rw [Nat.pow_mul]
    exact hk.trans ((Nat.sub_le ..).trans ((Nat.le_of_dvd hn hpn).trans hbits.le))
  have hpos : 0 < good.toFinset.card := by
    by_contra! h
    have he : good.toFinset.card = 0 := by omega
    simp [he] at hdense
  have hcard : (good.toFinset.card + k - 1).choose k ≤ Nat.card H :=
    primeProduct_card_le_closure good hprime hbound hcoprime (hk.trans_lt (Nat.sub_lt hp.pos (by decide)))
  have hmultisetBound : good.toFinset.card ^ k ≤ k ^ k * Nat.card H := by
    have h := Nat.pow_sub_le_descFactorial (good.toFinset.card + k - 1) k
    rw [show good.toFinset.card + k - 1 + 1 - k = good.toFinset.card by omega,
      Nat.descFactorial_eq_factorial_mul_choose] at h
    exact h.trans (Nat.mul_le_mul k.factorial_le_pow hcard)
  have hpower : 3 * β * k ≤ 6 * bits := by
    rw [Nat.mul_assoc]
    omega
  have hlarge : B ^ k ≤ (6 * bits) ^ k * Nat.card H := calc
    _ ≤ (3 * β * good.toFinset.card) ^ k := Nat.pow_le_pow_left hdense k
    _ = (3 * β) ^ k * good.toFinset.card ^ k := Nat.mul_pow ..
    _ ≤ (3 * β) ^ k * (k ^ k * Nat.card H) := Nat.mul_le_mul_left _ hmultisetBound
    _ = (3 * β * k) ^ k * Nat.card H := by rw [Nat.mul_pow (3 * β) k, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpower k)
  have hround : (6 * bits) ^ k ≤ 2 ^ (bits * Nat.clog 2 (6 * bits) / β) := by
    calc
      _ ≤ (2 ^ Nat.clog 2 (6 * bits)) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) k
      _ = 2 ^ (Nat.clog 2 (6 * bits) * k) := (Nat.pow_mul ..).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        apply (Nat.le_div_iff_mul_le hβ).mpr
        calc
          Nat.clog 2 (6 * bits) * k * β = (β * k) * Nat.clog 2 (6 * bits) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ hused
  apply Nat.le_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a := Nat.card H)
  calc
    H.index * Nat.card H = p - 1 := by rw [H.index_mul_card, Nat.card_eq_fintype_card, ZMod.card_units]
    _ < B ^ (k + 1) := hnext
    _ = B * B ^ k := Nat.pow_succ'
    _ ≤ B * (2 ^ (bits * Nat.clog 2 (6 * bits) / β) * Nat.card H) :=
      Nat.mul_le_mul_left _ (hlarge.trans (Nat.mul_le_mul_right _ hround))
    _ = _ := (Nat.mul_assoc ..).symm

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

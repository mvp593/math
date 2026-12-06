/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PerfectPower
import IntegerFactoring.SplitterCoverage
import Mathlib.Data.Nat.Factorization.PrimePow
import ToTuring.Lib.List1b

namespace IntegerFactoring

open Groundwork

def fermatOnUnit (n a : Nat) : Bool :=
  if a.Coprime n then decide (modularPower n a (n - 1) = 1) else true

/-- Primality test run after the perfect-power scan returned no divisor. -/
def checkPrimeAfterPower (n : Nat) (bases : List Nat) : Bool :=
  if n = 2 then true
  else if 2 < n ∧ n % 2 = 1 then
    bases.all (fermatOnUnit n) && (splitFromExponent n (n - 1) bases).isNone
  else false

set_option maxHeartbeats 1000000 in
private theorem fermatOnUnit_polyT : PolyT (fun p : Nat × Nat => fermatOnUnit p.1 p.2) := by
  let P := Nat × Nat
  have input := PolyT.id' (α := P)
  have number := PolyT.fst input
  have base := PolyT.snd input
  have gcdArgs : PolyT (fun p : P => (p.2, p.1)) := PolyT.prodMk base number
  have hc : PolyT (fun p : Nat × Nat => decide (p.2.gcd p.1 = 1)) :=
    PolyT.decide_eq (PolyT.comp gcd_polyT gcdArgs) (PolyT.const 1)
  have powerArgs : PolyT (fun p : P => (p.1, p.2, p.1 - 1)) :=
    PolyT.prodMk number (PolyT.prodMk base (PolyT.sub number (PolyT.const 1)))
  have hp : PolyT (fun p : Nat × Nat => modularPower p.1 p.2 (p.1 - 1)) :=
    PolyT.comp (f := fun p : Nat × Nat × Nat => modularPower p.1 p.2.1 p.2.2)
      modularPower_polyT powerArgs
  unfold fermatOnUnit Nat.Coprime
  exact PolyT.ite' hc (PolyT.decide_eq hp (PolyT.const 1)) (PolyT.const true)

set_option maxHeartbeats 1000000 in
theorem checkPrimeAfterPower_polyT :
    PolyT (fun p : Nat × List Nat => checkPrimeAfterPower p.1 p.2) := by
  let P := Nat × List Nat
  have args : PolyT (fun p : P × Nat => (p.1.1, p.2)) :=
    PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')
  have htest : PolyT (fun p : P × Nat => fermatOnUnit p.1.1 p.2) :=
    PolyT.comp fermatOnUnit_polyT args
  have hf : PolyT (fun p : Nat × List Nat => p.2.all (fermatOnUnit p.1)) :=
    PolyT.all (f := fun (p : P) a => fermatOnUnit p.1 a) htest (PolyT.snd PolyT.id')
  have input := PolyT.id' (α := P)
  have number := PolyT.fst input
  have splitArgs : PolyT (fun p : P => (p.1, p.1 - 1, p.2)) :=
    PolyT.prodMk number (PolyT.prodMk (PolyT.sub number (PolyT.const 1)) (PolyT.snd input))
  have hs : PolyT (fun p : Nat × List Nat => splitFromExponent p.1 (p.1 - 1) p.2) :=
    PolyT.comp (f := fun p : Nat × Nat × List Nat => splitFromExponent p.1 p.2.1 p.2.2)
      splitFromExponent_polyT splitArgs
  have htwo : PolyT (fun p : P => decide (p.1 = 2)) :=
    PolyT.decide_eq number (PolyT.const 2)
  have hodd : PolyT (fun p : P => decide (2 < p.1 ∧ p.1 % 2 = 1)) :=
    PolyT.decide_and (PolyT.decide_lt (PolyT.const 2) number)
      (PolyT.decide_eq (PolyT.mod number (PolyT.const 2)) (PolyT.const 1))
  unfold checkPrimeAfterPower
  exact PolyT.ite' htwo (PolyT.const true)
    (PolyT.ite' hodd (PolyT.and' hf (PolyT.optionIsNone hs)) (PolyT.const false))

theorem primeFactors_pair_of_no_power {n : Nat} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hs : perfectPowerDivisor n = none) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hnp : ¬ IsPrimePow n := by
    intro h
    obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff n).mp h
    by_cases hk2 : 2 ≤ k
    · exact perfectPowerDivisor_of_power hp.two_le hk2 he hs
    · have hk1 : k = 1 := by omega
      have heq : p = n := by simpa [hk1] using he
      exact hc (heq ▸ hp)
  obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hnp
  obtain ⟨pp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨p, q, pp, qp, hpq, hpn, hqn⟩

private theorem units_pow_one_of_fermat {n : Nat} (hn : 1 < n) (bases : List Nat)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤)
    (hfermat : bases.all (fermatOnUnit n) = true) : ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1 := by
  let f := powMonoidHom (α := (ZMod n)ˣ) (n - 1)
  have htop : (⊤ : Subgroup (ZMod n)ˣ) ≤ f.ker := by
    rw [← hgen, Subgroup.closure_le]
    rintro u ⟨a, ha, hu⟩
    have hc : a.Coprime n := (ZMod.isUnit_iff_coprime a n).mp (hu ▸ u.isUnit)
    have h := List.all_eq_true.mp hfermat a ha
    have hmod : a ^ (n - 1) % n = 1 := by
      simpa [fermatOnUnit, hc, modularPower_spec (by omega : n ≠ 0)] using h
    have hcast : ((a ^ (n - 1) : Nat) : ZMod n) = ((1 : Nat) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ n).mpr (by simpa [Nat.mod_eq_of_lt hn] using hmod)
    apply MonoidHom.mem_ker.mpr
    change u ^ (n - 1) = 1
    apply Units.ext
    simpa only [Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val, Units.val_one, hu] using hcast
  exact fun u => MonoidHom.mem_ker.mp (htop (Subgroup.mem_top u))

private theorem localOrder_dvd_of_units_pow_one {n p e : Nat} [NeZero n] [Fact p.Prime]
    (hpn : p ∣ n) (hkill : ∀ u : (ZMod n)ˣ, u ^ e = 1) : p - 1 ∣ e := by
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  have horder : orderOf g = p - 1 := by
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpn g
  have hpow := congrArg (ZMod.unitsMap hpn) (hkill u)
  rw [map_pow, hu, map_one] at hpow
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpow

private theorem odd_factor_above_two {n p : Nat} (hodd : n % 2 = 1) (hp : p.Prime) (hd : p ∣ n) :
    2 < p := by
  by_contra! hs
  have h : p = 2 := Nat.le_antisymm hs hp.two_le
  have hd' : 2 ∣ n := h ▸ hd
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd'
  omega

theorem checkPrimeAfterPower_complete {n : Nat} (hp : n.Prime) (bases : List Nat) :
    checkPrimeAfterPower n bases = true := by
  by_cases htwo : n = 2
  · simp [checkPrimeAfterPower, htwo]
  have hn : 2 < n := lt_of_le_of_ne hp.two_le (Ne.symm htwo)
  have hodd : n % 2 = 1 := hp.eq_two_or_odd.resolve_left htwo
  have hf : bases.all (fermatOnUnit n) = true := by
    apply List.all_eq_true.mpr
    intro a _
    by_cases hc : a.Coprime n
    · have hm : a ^ (n - 1) % n = 1 := by
        have h := Nat.ModEq.pow_card_sub_one_eq_one hp hc
        change a ^ (n - 1) % n = 1 % n at h
        simpa [Nat.mod_eq_of_lt (show 1 < n by omega)] using h
      simp [fermatOnUnit, hc, modularPower_spec (by omega : n ≠ 0), hm]
    · simp [fermatOnUnit, hc]
  have hs : splitFromExponent n (n - 1) bases = none := by
    cases h : splitFromExponent n (n - 1) bases with
    | none => rfl
    | some d =>
      obtain ⟨hd, hlt, hdvd⟩ := splitFromExponent_sound h
      have he := (Nat.dvd_prime_two_le hp hd).mp hdvd
      omega
  simp [checkPrimeAfterPower, htwo, hn, hodd, hf, hs]

theorem checkPrimeAfterPower_correct {n : Nat} (bases : List Nat)
    (hpowers : perfectPowerDivisor n = none)
    (hgen : Subgroup.closure (listedUnits n bases) = ⊤) :
    checkPrimeAfterPower n bases = true ↔ n.Prime := by
  refine ⟨fun h => ?_, fun h => checkPrimeAfterPower_complete h bases⟩
  by_cases htwo : n = 2
  · simpa [htwo] using Nat.prime_two
  by_cases htest : 2 < n ∧ n % 2 = 1
  · have hf : bases.all (fermatOnUnit n) = true ∧ splitFromExponent n (n - 1) bases = none := by
      simpa [checkPrimeAfterPower, htwo, htest, Option.isNone_iff_eq_none] using h
    by_contra hc
    obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ := primeFactors_pair_of_no_power (by omega) hc hpowers
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fact q.Prime := ⟨hq⟩
    letI : NeZero n := ⟨by omega⟩
    have hkill := units_pow_one_of_fermat (by omega : 1 < n) bases hgen hf.1
    have hpair := basePairs_generate_of_units_generate hpn hqn ((Nat.coprime_primes hp hq).mpr hpq) bases hgen
    exact splitFromExponent_of_generation (odd_factor_above_two htest.2 hp hpn)
      (odd_factor_above_two htest.2 hq hqn) (by omega) (by omega) hpn hqn
      (localOrder_dvd_of_units_pow_one hpn hkill) (localOrder_dvd_of_units_pow_one hqn hkill) bases hpair hf.2
  · simp [checkPrimeAfterPower, htwo, htest] at h

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.BinaryEncoding
import IntegerFactoring.FactorOutput
import ToTuring.Lib.Nat1

namespace IntegerFactoring

open Groundwork

/-- A polynomial-time TM2 fragment for the minimum of the decoded factors. -/
theorem leastPrime_polyT : PolyT (fun p : ℕ × List ℕ => leastPrime p.1 p.2) := by
  unfold leastPrime
  refine PolyT.foldl (l := fun p : ℕ × List ℕ => p.2) (a := fun p => p.1)
    (g := fun _ c a => min c a) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  refine ⟨id, PB.id', ?_⟩
  intro p k
  have h := len_nat_mono (leastPrime_le_seed p.1 (p.2.take k))
  have hseed : len p.1 ≤ len p := by
    rw [len_pair]
    omega
  exact h.trans hseed

/-- Read a list of little-endian factors and emit the little-endian minimum. -/
def leastPrimeWord (p : List Bool × List (List Bool)) : List Bool :=
  (leastPrime (PolyT.bval p.1) (p.2.map PolyT.bval)).bits

theorem leastPrimeWord_polyT : PolyT leastPrimeWord := by
  have hmap : PolyT (fun p : List Bool × List (List Bool) => p.2.map PolyT.bval) :=
    PolyT.map (f := fun _ w => PolyT.bval w) (by fun_prop) (by fun_prop)
  exact PolyT.bits (PolyT.comp leastPrime_polyT
    (PolyT.prodMk (PolyT.bval' (by fun_prop)) hmap))

theorem leastPrimeWord_correct {n : ℕ} {words : List (List Bool)} (hn : 2 ≤ n)
    (hprod : (words.map PolyT.bval).prod = n)
    (hprime : ∀ p ∈ words.map PolyT.bval, Nat.Prime p) :
    leastPrimeWord (Computability.encodeNat n, words) = Computability.encodeNat n.minFac := by
  rw [leastPrimeWord, encodeNat_eq_bits n, PolyT.bval_bits, leastPrime_eq_minFac hn hprod hprime,
    encodeNat_eq_bits n.minFac]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

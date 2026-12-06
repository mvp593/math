/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ExponentSaturation
import IntegerFactoring.ModularArithmeticMachine
import ToTuring.Lib.List1b

namespace IntegerFactoring

open Groundwork

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a * b ≤ a * 2 ^ b.size := Nat.mul_le_mul_left _ (Nat.lt_size_self b).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

private theorem size_foldLcm_le (seed : ℕ) (values : List ℕ) (B : ℕ)
    (h : ∀ a ∈ values, a.size ≤ B) :
    (foldLcm seed values).size ≤ seed.size + values.length * B := by
  induction values generalizing seed with
  | nil => simp [foldLcm]
  | cons a rest ih =>
    change (foldLcm (seed.lcm a) rest).size ≤ _
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have hstep : (seed.lcm a).size ≤ seed.size + B := by
      rw [Nat.lcm]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans
        ((size_mul_le seed a).trans (Nat.add_le_add_left ha _))
    calc
      (foldLcm (seed.lcm a) rest).size ≤ (seed.lcm a).size + rest.length * B :=
        ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
      _ ≤ seed.size + (a :: rest).length * B := by
        rw [List.length_cons, Nat.succ_mul]
        omega

theorem foldLcm_polyT : PolyT (fun p : ℕ × List ℕ => foldLcm p.1 p.2) := by
  have hlcm : PolyT (fun p : ℕ × ℕ => p.1.lcm p.2) := by
    unfold Nat.lcm
    have input := PolyT.id' (α := Nat × Nat)
    exact PolyT.div (PolyT.mul (PolyT.fst input) (PolyT.snd input)) gcd_polyT
  let Q := (Nat × List Nat) × Nat × Nat
  have input := PolyT.id' (α := Nat × List Nat)
  have step := PolyT.comp hlcm (PolyT.snd (PolyT.id' (α := Q)))
  unfold foldLcm
  refine PolyT.foldl (l := fun p : ℕ × List ℕ => p.2) (a := fun p => p.1)
    (g := fun _ a b => a.lcm b) (PolyT.snd input) (PolyT.fst input) step ?_
  · let sizePolynomial := PB.id'.add (PB.id'.mul PB.id')
    refine ⟨fun n => 3 * (n + n * n) + 2,
      ((PB.const 3).mul sizePolynomial).add (PB.const 2), ?_⟩
    intro p k
    let values := p.2.take k
    change len (foldLcm p.1 values) ≤ _
    have hp : len p.1 ≤ len p ∧ len p.2 ≤ len p := by
      obtain ⟨seed, values⟩ := p
      rw [len_pair]
      dsimp only
      omega
    have hsize (a : ℕ) : a.size ≤ len a := by rw [len_nat]; omega
    have hlength : values.length ≤ len p :=
      (List.length_take_le' _ _).trans ((length_le_len _).trans hp.2)
    have hentries : ∀ a ∈ values, a.size ≤ len p :=
      fun a ha => (hsize a).trans ((len_le_of_mem (List.mem_of_mem_take ha)).trans hp.2)
    have h := size_foldLcm_le p.1 values (len p) hentries
    have ht := h.trans (Nat.add_le_add ((hsize _).trans hp.1)
      (Nat.mul_le_mul_right (len p) hlength))
    rw [len_nat]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ht) 2

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

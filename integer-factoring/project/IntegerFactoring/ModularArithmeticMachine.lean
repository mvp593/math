/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ModularArithmetic
import ToTuring.Lib.Nat2

namespace IntegerFactoring

open Groundwork

private theorem modularPowerStep_polyT :
    PolyT (fun p : (ℕ × ℕ × List Bool) × ℕ × Bool =>
      modularPowerStep p.1.1 p.1.2.1 p.2.1 p.2.2) := by
  unfold modularPowerStep
  fun_prop

theorem modularPowerWord_polyT :
    PolyT (fun p : ℕ × ℕ × List Bool => modularPowerWord p.1 p.2.1 p.2.2) := by
  let seed := fun p : ℕ × ℕ × List Bool => if p.1 = 0 then 0 else 1 % p.1
  let interpret := fun p : ℕ × ℕ × List Bool =>
    (if p.1 = 0 then [] else p.2.2).foldl (modularPowerStep p.1 p.2.1) (seed p)
  have hinterp : PolyT interpret := by
    dsimp only [interpret, seed]
    refine PolyT.foldl (l := fun p : ℕ × ℕ × List Bool => if p.1 = 0 then [] else p.2.2)
      (a := fun p => if p.1 = 0 then 0 else 1 % p.1) (g := fun p => modularPowerStep p.1 p.2.1)
      (by fun_prop) (by fun_prop) modularPowerStep_polyT ?_
    refine ⟨id, PB.id', ?_⟩
    intro p k
    have hmodulus : len p.1 ≤ len p := by
      obtain ⟨n, l⟩ := p
      rw [len_pair]
      dsimp only
      omega
    by_cases hn : p.1 = 0
    · simpa [hn] using hmodulus
    · simp only [if_neg hn]
      apply le_trans _ hmodulus
      apply len_nat_mono
      simpa only [modularPowerWord, if_neg hn] using
        modularPowerWord_le p.1 p.2.1 (p.2.2.take k)
  exact hinterp.congr (fun p => by by_cases hn : p.1 = 0 <;> simp [interpret, seed, modularPowerWord, hn])

theorem littleEndianValue_eq_bval (digits : List Bool) : littleEndianValue digits = PolyT.bval digits :=
  littleEndianValue_eq_foldr_bit digits

theorem modularPower_polyT :
    PolyT (fun p : ℕ × ℕ × ℕ => modularPower p.1 p.2.1 p.2.2) := by
  let P := Nat × Nat × Nat
  let Q := Nat × Nat × List Bool
  let input (p : P) : Q := (p.1, p.2.1, p.2.2.bits.reverse)
  have hp := PolyT.id' (α := P)
  have hinput : PolyT input :=
    PolyT.prodMk (PolyT.fst hp) (PolyT.prodMk (PolyT.fst (PolyT.snd hp))
      (PolyT.reverse (PolyT.bits (PolyT.snd (PolyT.snd hp)))))
  have hstep : PolyT (fun q : Q => modularPowerWord q.1 q.2.1 q.2.2) := modularPowerWord_polyT
  have hr := PolyT.comp hstep hinput
  unfold modularPower
  exact hr

theorem euclidStep_polyT : PolyT euclidStep := by
  unfold euclidStep
  fun_prop

private theorem euclidRound_polyT : PolyT euclidRound := by
  unfold euclidRound
  exact PolyT.comp euclidStep_polyT euclidStep_polyT

private def binaryGcd (a b : ℕ) : ℕ := (euclidWord (a, b) b.bits).1

private theorem binaryGcd_spec (a b : ℕ) : binaryGcd a b = a.gcd b := by
  unfold binaryGcd
  rw [euclidWord_spec b.bits (a, b) (by
    simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self b)]

/-- Euclid on binary integers, with two remainder steps per input bit. -/
theorem gcd_polyT : PolyT (fun p : ℕ × ℕ => p.1.gcd p.2) := by
  have hfold : PolyT (fun p : ℕ × ℕ => euclidWord p p.2.bits) := by
    unfold euclidWord
    refine PolyT.foldl (l := fun p : ℕ × ℕ => p.2.bits) (a := id)
      (g := fun _ s _ => euclidRound s) (by fun_prop) PolyT.id' ?_ ?_
    · exact PolyT.comp euclidRound_polyT (by fun_prop)
    · refine ⟨fun b => 2 * b + 2, ((PB.const 2).mul PB.id').add (PB.const 2), ?_⟩
      intro p k
      let B := max p.1 p.2
      have hB : len B ≤ len p := by
        obtain ⟨a, b⟩ := p
        dsimp only [B]
        rw [len_pair]
        rcases le_total a b with h | h
        · rw [max_eq_right h]
          omega
        · rw [max_eq_left h]
          omega
      let q := euclidWord p (p.2.bits.take k)
      change len q ≤ 2 * len p + 2
      have h := euclidWord_le (p.2.bits.take k) p B (le_max_left _ _) (le_max_right _ _)
      have h₁ : len q.1 ≤ len p := (len_nat_mono h.1).trans hB
      have h₂ : len q.2 ≤ len p := (len_nat_mono h.2).trans hB
      rw [show len q = len q.1 + len q.2 + 2 from len_pair q.1 q.2]
      omega
  exact (PolyT.fst hfold).congr (fun p => binaryGcd_spec p.1 p.2)

theorem properGcd_polyT : PolyT (fun p : ℕ × ℕ => properGcd p.1 p.2) := by
  have hchecked : PolyT (fun q : ℕ × ℕ =>
      if 2 ≤ q.2 ∧ q.2 < q.1 then some q.2 else none) := by fun_prop
  exact PolyT.comp hchecked (PolyT.prodMk (by fun_prop) gcd_polyT)

private theorem squareFactorStep_polyT :
    PolyT (fun p : (ℕ × ℕ × List Bool) × (ℕ × Option ℕ) × Bool =>
      squareFactorStep p.1.1 p.2.1) := by
  let P := (ℕ × ℕ × List Bool) × (ℕ × Option ℕ) × Bool
  have hs : PolyT (fun p : P => squareMod p.1.1 p.2.1.1) := by
    unfold squareMod
    fun_prop
  have hp := PolyT.id' (α := P)
  have hn := PolyT.fst (PolyT.fst hp)
  have hstate := PolyT.fst (PolyT.snd hp)
  have hinput : PolyT (fun p : P => (p.1.1, p.2.1.1 - 1)) :=
    PolyT.prodMk hn (PolyT.sub (PolyT.fst hstate) (PolyT.const 1))
  have hd := PolyT.comp properGcd_polyT hinput
  have hf : PolyT (fun p : P => p.2.1.2.elim (properGcd p.1.1 (p.2.1.1 - 1)) some) :=
    PolyT.optionElim (f := fun _ d => some d) (PolyT.snd hstate) hd (PolyT.some' (PolyT.snd PolyT.id'))
  exact PolyT.prodMk hs hf

theorem squareFactor_polyT : PolyT (fun p : ℕ × ℕ × List Bool => squareFactor p.1 p.2.1 p.2.2) := by
  let seed : (ℕ × ℕ × List Bool) → ℕ × Option ℕ :=
    fun p => (if p.1 = 0 then 0 else p.2.1 % p.1, none)
  have hfold : PolyT (fun p : ℕ × ℕ × List Bool => squareFactorFold p.1 (seed p) p.2.2) := by
    unfold squareFactorFold
    refine PolyT.foldl (l := fun p : ℕ × ℕ × List Bool => p.2.2)
      (a := seed) (g := fun p s _ => squareFactorStep p.1 s)
      (by fun_prop) (by unfold seed; fun_prop) squareFactorStep_polyT ?_
    refine ⟨fun n => 2 * n + 6, ((PB.const 2).mul PB.id').add (PB.const 6), ?_⟩
    intro p k
    let q := squareFactorFold p.1 (seed p) (p.2.2.take k)
    change len q ≤ 2 * len p + 6
    have hmod : len p.1 ≤ len p := by
      obtain ⟨n, args⟩ := p
      rw [len_pair]
      dsimp only
      omega
    have hs : (seed p).1 ≤ p.1 := by
      dsimp only [seed]
      split
      · omega
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)).le
    have hr : len q.1 ≤ len p := (len_nat_mono (squareFactorFold_le p.1 _ (seed p) hs)).trans hmod
    have hanswer : len q.2 ≤ len p + 4 := by
      cases h : q.2 with
      | none => rw [len_none]; omega
      | some d =>
        have hf := squareFactorFold_sound p.1 (p.2.2.take k) (seed p)
          (by simp [seed]) d h
        have hd := (len_nat_mono hf.2.1.le).trans hmod
        rw [len_some]
        omega
    rw [show len q = len q.1 + len q.2 + 2 from len_pair q.1 q.2]
    omega
  exact PolyT.snd hfold

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

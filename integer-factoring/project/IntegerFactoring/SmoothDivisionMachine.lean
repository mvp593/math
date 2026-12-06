/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.SmoothDivision
import ToTuring.Lib.Nat2

namespace IntegerFactoring

open Groundwork

private theorem stripStep_polyT :
    PolyT (fun p : ℕ × ℕ × ℕ => stripStep p.1 p.2) := by
  unfold stripStep
  fun_prop

private theorem len_nat_succ_le (n : ℕ) : len (n + 1) ≤ len n + 3 := by
  have hs : (n + 1).size ≤ n.size + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h := Nat.lt_size_self n
    have hpos : 0 < (2 : ℕ) ^ n.size := by positivity
    omega
  rw [len_nat, len_nat]
  omega

private theorem stripStep_len (d : Nat) (s : Nat × Nat) :
    len (stripStep d s) ≤ len s + 3 := by
  obtain ⟨r, e⟩ := s
  unfold stripStep
  split
  · rw [len_pair (r / d) (e + 1), len_pair r e]
    have hr := len_nat_mono (Nat.div_le_self r d)
    have he := len_nat_succ_le e
    omega
  · omega

private abbrev StripInput := Nat × List Bool × (Nat × Nat)

private def stripRunStep (p : StripInput) (s : Nat × Nat) (_ : Bool) : Nat × Nat :=
  stripStep p.1 s

private abbrev StripTick := StripInput × (Nat × Nat) × Bool

private theorem stripRunArgs_polyT : PolyT (fun q : StripTick => (q.1.1, q.2.1)) :=
  let input := PolyT.id' (α := StripTick)
  PolyT.prodMk (PolyT.fst (PolyT.fst input)) (PolyT.fst (PolyT.snd input))

private theorem stripRunStep_polyT :
    PolyT (fun q : StripTick => stripRunStep q.1 q.2.1 q.2.2) :=
  (PolyT.comp stripStep_polyT stripRunArgs_polyT).congr (fun _ => rfl)

theorem stripFactor_polyT :
    PolyT (fun p : StripInput => stripFactor p.1 p.2.1 p.2.2) :=
  PolyT.foldl_add (g := stripRunStep)
    (PolyT.fst (PolyT.snd (PolyT.id' (α := StripInput))))
    (PolyT.snd (PolyT.snd (PolyT.id' (α := StripInput)))) stripRunStep_polyT
    ⟨fun _ => 3, PB.const 3, fun p s _ _ => stripStep_len p.1 s⟩

private abbrev SmoothStepInput := List Bool × (Nat × List (Nat × Nat)) × Nat

private def strippedFactor (p : SmoothStepInput) : Nat × Nat :=
  stripFactor p.2.2 p.1 (p.2.1.1, 0)

private theorem strippedFactorArgs_polyT :
    PolyT (fun p : SmoothStepInput => (p.2.2, p.1, (p.2.1.1, (0 : Nat)))) := by
  let P := SmoothStepInput
  have hp := PolyT.id' (α := P)
  have hs := PolyT.fst (PolyT.snd hp)
  have hd := PolyT.snd (PolyT.snd hp)
  exact PolyT.prodMk hd (PolyT.prodMk (PolyT.fst hp) (PolyT.prodMk (PolyT.fst hs) (PolyT.const 0)))

private theorem strippedFactor_polyT : PolyT strippedFactor :=
  (PolyT.comp stripFactor_polyT strippedFactorArgs_polyT).congr (fun _ => rfl)

private theorem smoothFoldStep_polyT :
    PolyT (fun p : SmoothStepInput => smoothFoldStep p.1 p.2.1 p.2.2) := by
  have hp := PolyT.id' (α := SmoothStepInput)
  have hs := PolyT.fst (PolyT.snd hp)
  have hd := PolyT.snd (PolyT.snd hp)
  exact PolyT.prodMk (PolyT.fst strippedFactor_polyT)
    (PolyT.cons' (PolyT.prodMk hd (PolyT.snd strippedFactor_polyT)) (PolyT.snd hs))

private abbrev SmoothInput := List Bool × List Nat × Nat

private abbrev SmoothState := Nat × List (Nat × Nat)

private def smoothTally (p : SmoothInput) : SmoothState :=
  p.2.1.foldl (smoothFoldStep p.1) (p.2.2, [])

private theorem smoothStep_len (p : SmoothInput) (s : SmoothState) (d : Nat) (hd : d ∈ p.2.1) :
    len (smoothFoldStep p.1 s d) ≤ len s + (2 * len p + 4) := by
  let stripped := stripFactor d p.1 (s.1, 0)
  have hstrip := stripFactor_bounds d p.1 (s.1, 0)
  have hr : len stripped.1 ≤ len s.1 := len_nat_mono hstrip.1
  have ht : len p.1 ≤ len p ∧ len p.2.1 ≤ len p := by
    obtain ⟨ticks, bases, n⟩ := p
    simp only [Prod.fst, Prod.snd, len_pair]
    omega
  have hd' := (len_le_of_mem hd).trans ht.2
  have he : len stripped.2 ≤ len p.1 := by
    have he' : stripped.2 ≤ p.1.length := by simpa only [Nat.zero_add] using hstrip.2
    have hx : stripped.2.size ≤ p.1.length :=
      (Nat.size_le_size he').trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    rw [len_nat, len_bools]
    omega
  let out := (stripped.1, (d, stripped.2) :: s.2)
  change len out ≤ len s + (2 * len p + 4)
  change len (stripped.1, (d, stripped.2) :: s.2) ≤ _
  rw [len_pair, len_cons, len_pair, show len s = len s.1 + len s.2 + 2 from len_pair s.1 s.2]
  omega

private abbrev SmoothTick := SmoothInput × SmoothState × Nat

private theorem smoothTickArgs_polyT : PolyT (fun q : SmoothTick => (q.1.1, q.2.1, q.2.2)) :=
  let input := PolyT.id' (α := SmoothTick)
  PolyT.prodMk (PolyT.fst (PolyT.fst input)) (PolyT.snd input)

private theorem smoothTick_polyT : PolyT (fun q : SmoothTick => smoothFoldStep q.1.1 q.2.1 q.2.2) :=
  (PolyT.comp smoothFoldStep_polyT smoothTickArgs_polyT).congr (fun _ => rfl)

private theorem smoothSeed_polyT : PolyT (fun p : SmoothInput => (p.2.2, ([] : List (Nat × Nat)))) :=
  PolyT.prodMk (PolyT.snd (PolyT.snd (PolyT.id' (α := SmoothInput)))) (PolyT.const [])

private theorem smoothTally_polyT : PolyT smoothTally :=
  PolyT.foldl_add (l := fun p : SmoothInput => p.2.1) (a := fun p => (p.2.2, []))
    (g := fun p s d => smoothFoldStep p.1 s d)
    (PolyT.fst (PolyT.snd (PolyT.id' (α := SmoothInput)))) smoothSeed_polyT smoothTick_polyT
    ⟨fun b => 2 * b + 4, ((PB.const 2).mul PB.id').add (PB.const 4), smoothStep_len⟩

theorem smoothDivision_polyT : PolyT (fun p : SmoothInput => smoothDivision p.1 p.2.1 p.2.2) :=
  (PolyT.prodMk (PolyT.fst smoothTally_polyT) (PolyT.reverse (PolyT.snd smoothTally_polyT))).congr
    (fun p => by rw [smoothTally, smoothFold_eq, List.append_nil, List.reverse_reverse])

/-- Supply a division slot for each bit of the value being marked. -/
def binarySmoothDivision (n : ℕ) (bases : List ℕ) : ℕ × List (ℕ × ℕ) :=
  smoothDivision n.bits bases n

private theorem binarySmoothArgs_polyT : PolyT (fun p : Nat × List Nat => (p.1.bits, p.2, p.1)) := by
  have hp := PolyT.id' (α := Nat × List Nat)
  have hn := PolyT.fst hp
  exact PolyT.prodMk (PolyT.bits hn) (PolyT.prodMk (PolyT.snd hp) hn)

theorem binarySmoothDivision_polyT :
    PolyT (fun p : ℕ × List ℕ => binarySmoothDivision p.1 p.2) :=
  (PolyT.comp smoothDivision_polyT binarySmoothArgs_polyT).congr (fun _ => rfl)

theorem binarySmoothDivision_exhausted (n : ℕ) (bases : List ℕ) (hn : 0 < n)
    (hb : ∀ d ∈ bases, 2 ≤ d) :
    0 < (binarySmoothDivision n bases).1 ∧
      ∀ d ∈ bases, ¬ d ∣ (binarySmoothDivision n bases).1 :=
  smoothDivision_exhausted _ bases n hn (by simpa [Nat.size_eq_bits_len] using Nat.lt_size_self n) hb

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

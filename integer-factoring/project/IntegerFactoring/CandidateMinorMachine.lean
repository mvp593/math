/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMinorSearch
import IntegerFactoring.MinorSweepMachine
import IntegerFactoring.FactoringScheduleMachine
import IntegerFactoring.ReconstructedOrderMachine

namespace IntegerFactoring

open Groundwork

private def longerBits (x y : List Bool) : List Bool :=
  if x.length ≤ y.length then y else x

private theorem longestBits_mem (xs : List (List Bool)) :
    xs.foldr longerBits [] = [] ∨ xs.foldr longerBits [] ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change longerBits x (xs.foldr longerBits []) = [] ∨ longerBits x (xs.foldr longerBits []) ∈ x :: xs
    unfold longerBits
    split
    · exact ih.imp_right (List.mem_cons_of_mem x)
    · exact Or.inr List.mem_cons_self

private theorem longestBits_length (xs : List (List Bool)) :
    (xs.foldr longerBits []).length = (xs.map List.length).foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (longerBits x (xs.foldr longerBits [])).length =
      max x.length ((xs.map List.length).foldr max 0)
    rw [← ih]
    unfold longerBits
    split
    · exact (Nat.max_eq_right ‹_›).symm
    · exact (Nat.max_eq_left (by omega)).symm

private theorem longestBits_polyT :
    PolyT (fun xs : List (List Bool) => xs.foldr longerBits []) := by
  have hstep : PolyT (fun p : List (List Bool) × List Bool × List Bool => longerBits p.2.1 p.2.2) := by
    unfold longerBits
    fun_prop
  refine PolyT.foldr (l := id) (a := fun _ => []) (g := fun _ x acc => longerBits x acc)
    PolyT.id' (PolyT.const []) hstep ⟨_, PB.id'.add (PB.const 2), ?_⟩
  intro xs i
  change len ((xs.drop i).foldr longerBits []) ≤ len xs + 2
  rcases longestBits_mem (xs.drop i) with h | h
  · rw [h, len_nil]
    omega
  · exact (len_le_of_mem (List.mem_of_mem_drop h)).trans (Nat.le_add_right _ _)

private theorem squareInputBits_unary : Unary squareInputBits := by
  let words (rows : List RelationEquation) :=
    (rows.flatMap augmentedCoefficients).map (fun a => a.natAbs.bits)
  have hflat : PolyT (fun rows : List RelationEquation => rows.flatMap augmentedCoefficients) :=
    PolyT.flatMap (by unfold augmentedCoefficients; fun_prop) PolyT.id'
  have hwords : PolyT words :=
    PolyT.map (by fun_prop : PolyT (fun p : List RelationEquation × Int => p.2.natAbs.bits)) hflat
  apply (Unary.of_length (PolyT.comp longestBits_polyT hwords)).congr
  intro rows
  change List.replicate ((words rows).foldr longerBits []).length () =
    List.replicate (squareInputBits rows) ()
  rw [longestBits_length]
  simp only [words, squareInputBits, List.map_map, Function.comp_def, Nat.size_eq_bits_len]

private theorem minorRounds_polyT : PolyT squareMinorReconstructionSlots := by
  have hw : Unary (fun rows : List RelationEquation => rows.length) := Unary.of_length PolyT.id'
  have hw' := hw.add (Unary.const 1)
  have hsize {f : List RelationEquation → Nat} (hf : Unary f) : Unary (fun rows => (f rows).size) :=
    Unary.of_le hf (PolyT.size' hf.poly) (fun rows => Nat.size_le.mpr Nat.lt_two_pow_self)
  have hstep := (((hsize hw).add squareInputBits_unary).mul hw).add (Unary.const 1)
  have hrounds := (hw.mul ((hstep.add (hsize hw')).add (Unary.const 2))).add (Unary.const 1)
  exact (boolSlots_polyT hrounds).congr (fun rows => by simp [squareMinorReconstructionSlots])

private theorem selectLogarithmicMinor_polyT :
    PolyT (fun p : List RelationEquation × List Nat => selectLogarithmicMinor p.1 p.2) := by
  let P := List RelationEquation × List Nat
  let read (p : P × RelationEquation) := p.1.2.map (fun j => p.2.1[j]?.getD 0)
  let Q := (P × RelationEquation) × Nat
  have q := PolyT.id' (α := Q)
  have column := PolyT.fst (PolyT.snd (PolyT.fst q))
  have hread : PolyT read := PolyT.map
    (f := fun (p : P × RelationEquation) j => p.2.1[j]?.getD 0)
    (PolyT.getD column (PolyT.snd q) (PolyT.const 0)) (PolyT.snd (PolyT.fst PolyT.id'))
  exact PolyT.map (PolyT.prodMk hread (by fun_prop)) (PolyT.fst PolyT.id')

private abbrev MinorOrderInput :=
  (Nat × Nat × Nat) × AffineRelationFamily × List RelationEquation × Nat × Nat × List Nat

theorem candidateMinorOrder_polyT :
    PolyT (fun p : MinorOrderInput =>
      candidateMinorOrder p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := MinorOrderInput
  let indices (p : P) := p.2.2.2.2.2
  let minor (p : P) := selectLogarithmicMinor p.2.2.1 (indices p)
  have input := PolyT.id' (α := P)
  have instanceArgs := PolyT.fst input
  have family := PolyT.fst (PolyT.snd input)
  have data := PolyT.snd (PolyT.snd input)
  have bounds := PolyT.snd data
  have idx := PolyT.snd (PolyT.snd bounds)
  have hminor : PolyT minor :=
    PolyT.comp selectLogarithmicMinor_polyT (PolyT.prodMk (PolyT.fst data) idx)
  have hcols : PolyT (fun p : P => List.replicate (indices p).length true) :=
    boolSlots_polyT (Unary.of_length idx)
  have hrounds : PolyT (fun p : P => squareMinorReconstructionSlots (minor p)) :=
    PolyT.comp minorRounds_polyT hminor
  have args : PolyT (fun p : P => ((p.1.1, p.1.2.1, p.2.1.1.natAbs, p.1.2.2),
      (List.replicate (indices p).length true, minor p, ([] : List Int)),
      p.2.2.2.1, p.2.2.2.2.1, squareMinorReconstructionSlots (minor p))) :=
    PolyT.prodMk (PolyT.prodMk (PolyT.fst instanceArgs) (PolyT.prodMk (PolyT.fst (PolyT.snd instanceArgs))
    (PolyT.prodMk (PolyT.natAbs (PolyT.fst family)) (PolyT.snd (PolyT.snd instanceArgs))))) (PolyT.prodMk
    (PolyT.prodMk hcols (PolyT.prodMk hminor (PolyT.const ([] : List Int))))
    (PolyT.prodMk (PolyT.fst bounds) (PolyT.prodMk (PolyT.fst (PolyT.snd bounds)) hrounds)))
  exact (PolyT.comp solveRoundedUnitOrderSlots_polyT args).congr (fun _ => rfl)

private abbrev MinorSearchInput :=
  (Nat × Nat × Nat) × AffineRelationFamily × List RelationEquation × Nat × Nat × List Unit

set_option maxHeartbeats 1000000 in
theorem searchCandidateMinorOrdersWithFuel_polyT :
    PolyT (fun p : MinorSearchInput =>
      searchCandidateMinorOrdersWithFuel p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := MinorSearchInput
  let visit (p : P) (indices : List Nat) :=
    candidateMinorOrder p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 indices
  let fuel (p : P) := p.2.2.2.2.2
  have context := PolyT.id' (α := P × List Nat)
  have problem := PolyT.fst context
  have data := PolyT.snd (PolyT.snd problem)
  have bounds := PolyT.snd data
  have hvisit : PolyT (fun q : P × List Nat => visit q.1 q.2) :=
    PolyT.comp candidateMinorOrder_polyT (PolyT.prodMk (PolyT.fst problem)
      (PolyT.prodMk (PolyT.fst (PolyT.snd problem)) (PolyT.prodMk (PolyT.fst data)
        (PolyT.prodMk (PolyT.fst bounds) (PolyT.prodMk (PolyT.fst (PolyT.snd bounds)) (PolyT.snd context))))))
  have input := PolyT.id' (α := P)
  have tail := PolyT.snd (PolyT.snd input)
  have hfuel : PolyT fuel := PolyT.snd (PolyT.snd (PolyT.snd tail))
  have family := PolyT.snd (PolyT.fst (PolyT.snd input))
  have rows := PolyT.length (PolyT.fst tail)
  have directions := PolyT.length (PolyT.snd family)
  have width := PolyT.length (PolyT.fst family)
  have hcolumns : PolyT (fun p : P => List.range ((fuel p).take p.2.1.2.2.length).length) :=
    PolyT.range (Unary.of_length (PolyT.take directions hfuel))
  have hrun := PolyT.comp (minorSweep_polyT visit hvisit)
    (PolyT.prodMk input (PolyT.prodMk rows (PolyT.prodMk hcolumns hfuel)))
  unfold searchCandidateMinorOrdersWithFuel
  exact PolyT.ite' (PolyT.decide_and (PolyT.decide_le rows directions)
    (PolyT.decide_lt directions width)) hrun (PolyT.const none)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

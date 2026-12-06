/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.AffineRelationFamily
import IntegerFactoring.RelationEliminationMachine

namespace IntegerFactoring

open Groundwork

private abbrev BasisState := List Unit × List (List Int)

private def freeBasisStep (pivot : Option RelationEquation) (s : BasisState) : BasisState :=
  let tail := s.2.map (0 :: ·)
  let zeros := s.1.map (fun _ => (0 : Int))
  (() :: s.1, if pivot.isNone then (1 :: zeros) :: tail else tail)

private theorem freeBasisFold_eq (pivots : RelationPivots) :
    pivots.foldr freeBasisStep ([], []) =
      (List.replicate pivots.length (), freeRelationBasis pivots) := by
  induction pivots with
  | nil => rfl
  | cons pivot rest ih =>
    cases pivot <;>
      simp [freeRelationBasis, freeBasisStep, List.foldr_cons, ih, List.replicate_succ, List.map_replicate]

private theorem freeBasisStep_polyT :
    PolyT (fun p : Option RelationEquation × BasisState => freeBasisStep p.1 p.2) := by
  let P := Option RelationEquation × BasisState
  have htail : PolyT (fun p : P => p.2.2.map (0 :: ·)) := PolyT.map (by fun_prop) (by fun_prop)
  have hzeros : PolyT (fun p : P => p.2.1.map fun _ => (0 : Int)) :=
    PolyT.map (PolyT.const 0) (by fun_prop)
  have hmore : PolyT (fun p : P => (1 :: p.2.1.map (fun _ => (0 : Int))) :: p.2.2.map (0 :: ·)) := by
    fun_prop
  have hs := PolyT.cond' (PolyT.optionIsNone (PolyT.fst PolyT.id')) hmore htail
  exact (PolyT.prodMk (by fun_prop : PolyT (fun p : P => () :: p.2.1)) hs).congr
    (fun p => by cases p.1 <;> simp [freeBasisStep])

private theorem basisList_len {α : Type} [Enc α] (xs : List α) (L : Nat) (h : ∀ x ∈ xs, len x ≤ L) :
    len xs ≤ xs.length * (L + 2) + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem freeBasisSuffix_len (pivots : RelationPivots) (k : Nat) :
    len ((pivots.drop k).foldr freeBasisStep ([], [])) ≤
      len pivots * (10 * len pivots + 4) + 4 * len pivots + 6 := by
  let L := len pivots
  let rest := pivots.drop k
  change len (rest.foldr freeBasisStep ([], [])) ≤ L * (10 * L + 4) + 4 * L + 6
  have hrest : rest.length ≤ L := by
    dsimp only [rest]
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans (length_le_len _)
  rw [freeBasisFold_eq]
  have hslots : len (List.replicate rest.length ()) ≤ 4 * L + 2 := by
    rw [len_units, List.length_replicate]
    omega
  have hwidth (v : List Int) (hv : v ∈ freeRelationBasis rest) : len v ≤ 10 * L + 2 := by
    have hvL : v.length ≤ L := (freeRelationBasis_width rest v hv).le.trans hrest
    have hsize (a : Int) (ha : a ∈ v) : len a ≤ 8 := by
      have hb := Nat.size_le_size (freeRelationBasis_coeff_le_one rest hv ha)
      rw [len_int]
      have hone : Nat.size 1 = 1 := by decide
      omega
    have hb := basisList_len v 8 hsize
    exact hb.trans (by simpa only [Nat.mul_comm] using
      Nat.add_le_add_right (Nat.mul_le_mul_right 10 hvL) 2)
  have hh := basisList_len (freeRelationBasis rest) (10 * L + 2) hwidth
  have hcount := (freeRelationBasis_length_le rest).trans hrest
  have hsum : len (freeRelationBasis rest) ≤ L * (10 * L + 4) + 2 :=
    hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (10 * L + 4) hcount) 2)
  rw [len_pair]
  omega

theorem freeRelationBasis_polyT : PolyT freeRelationBasis := by
  have hstep : PolyT (fun p : RelationPivots × Option RelationEquation × BasisState => freeBasisStep p.2.1 p.2.2) :=
    PolyT.comp freeBasisStep_polyT (PolyT.snd PolyT.id')
  have hL := PolyT.id' (α := RelationPivots)
  have hp := (PB.id'.mul (((PB.const 10).mul PB.id').add (PB.const 4))).add
    ((PB.const 4).mul PB.id')
  have hfold := PolyT.foldr (l := id) (g := fun _ p s => freeBasisStep p s) hL
    (PolyT.const (([], []) : BasisState)) hstep
    ⟨_, hp.add (PB.const 6), freeBasisSuffix_len⟩
  exact (PolyT.snd hfold).congr fun p => congrArg Prod.snd (freeBasisFold_eq p)

private theorem homogeneousPivots_polyT : PolyT homogeneousPivots := by
  unfold homogeneousPivots
  exact PolyT.map (PolyT.optionMap (by fun_prop) (PolyT.snd PolyT.id')) PolyT.id'

private def affineDirections (pivots : RelationPivots) : List (List Int) :=
  (freeRelationBasis pivots).map (fun free => (backSubstitute free (homogeneousPivots pivots)).2)

private def affineDirection (p : RelationPivots × List Int) : List Int :=
  (backSubstitute p.2 (homogeneousPivots p.1)).2

attribute [local irreducible] backSubstitute homogeneousPivots

private def affineDirectionArgs (p : RelationPivots × List Int) : List Int × RelationPivots :=
  (p.2, homogeneousPivots p.1)

private theorem affineDirectionArgs_polyT : PolyT affineDirectionArgs := by
  let P := RelationPivots × List Int
  have input := PolyT.id' (α := P)
  have neutral : PolyT (fun p : P => homogeneousPivots p.1) :=
    PolyT.comp homogeneousPivots_polyT (PolyT.fst input)
  exact PolyT.prodMk (PolyT.snd input) neutral

private theorem backSubstituteSnd_polyT :
    PolyT (fun p : List Int × RelationPivots => (backSubstitute p.1 p.2).2) :=
  PolyT.snd backSubstitute_polyT

set_option maxHeartbeats 4000000 in
private theorem affineDirection_polyT : PolyT affineDirection :=
  PolyT.comp (f := fun p : List Int × RelationPivots => (backSubstitute p.1 p.2).2)
    backSubstituteSnd_polyT affineDirectionArgs_polyT

private theorem affineDirections_polyT : PolyT affineDirections := by
  have hdir : PolyT (fun p : RelationPivots × List Int => affineDirection p) := affineDirection_polyT
  exact (PolyT.map (f := fun pivots free => affineDirection (pivots, free)) hdir freeRelationBasis_polyT).congr
    (fun _ => rfl)

attribute [local irreducible] affineDirections

private theorem residualConsistent_polyT : PolyT residualConsistent := by
  unfold residualConsistent
  have row := PolyT.snd (PolyT.id' (α := List RelationEquation × RelationEquation))
  exact PolyT.all (f := fun (_ : List RelationEquation) (r : RelationEquation) => decide (r.2 = 0))
    (PolyT.decide_eq (PolyT.snd row) (PolyT.const 0)) PolyT.id'

private def affinePayload (pivots : RelationPivots) : AffineRelationFamily :=
  let part := backSubstitute [] pivots
  (part.1, part.2, affineDirections pivots)

private theorem emptyBackSubstituteArgs_polyT :
    PolyT (fun p : RelationPivots => (([] : List Int), p)) :=
  PolyT.prodMk (PolyT.const []) PolyT.id'

set_option maxHeartbeats 12000000 in
private theorem emptyBackSubstitute_polyT : PolyT (fun p : RelationPivots => backSubstitute [] p) :=
  PolyT.comp (f := fun p : List Int × RelationPivots => backSubstitute p.1 p.2)
    (g := fun p : RelationPivots => (([] : List Int), p))
    backSubstitute_polyT emptyBackSubstituteArgs_polyT

private theorem mergeAffinePayload_polyT :
    PolyT (fun p : ScaledRelationPoint × List (List Int) => (p.1.1, p.1.2, p.2)) := by
  have input := PolyT.id' (α := ScaledRelationPoint × List (List Int))
  exact PolyT.prodMk (PolyT.fst (PolyT.fst input))
    (PolyT.prodMk (PolyT.snd (PolyT.fst input)) (PolyT.snd input))

set_option maxHeartbeats 4000000 in
private theorem affinePayload_polyT : PolyT affinePayload := by
  have h := PolyT.comp (f := fun p : ScaledRelationPoint × List (List Int) => (p.1.1, p.1.2, p.2))
    mergeAffinePayload_polyT (PolyT.prodMk emptyBackSubstitute_polyT affineDirections_polyT)
  exact h.congr (fun _ => rfl)

private def affineFamilyFromElimination (result : RelationPivots × List RelationEquation) :
    Option AffineRelationFamily :=
  if residualConsistent result.2 then
    let part := backSubstitute [] result.1
    some (part.1, part.2, affineDirections result.1)
  else none

set_option maxHeartbeats 4000000 in
private theorem affineFamilyFromElimination_polyT : PolyT affineFamilyFromElimination := by
  let P := RelationPivots × List RelationEquation
  have input := PolyT.id' (α := P)
  have pivots := PolyT.fst input
  have check : PolyT (fun p : P => residualConsistent p.2) :=
    PolyT.comp residualConsistent_polyT (PolyT.snd input)
  have family : PolyT (fun p : P => some (affinePayload p.1)) :=
    PolyT.some' (PolyT.comp affinePayload_polyT pivots)
  exact (PolyT.ite' (PolyT.decide_eq_true check) family (PolyT.const none)).congr (fun _ => rfl)

theorem buildAffineRelationFamilySlots_polyT :
    PolyT (fun p : List Bool × List RelationEquation => buildAffineRelationFamilySlots p.1 p.2) :=
  (PolyT.comp affineFamilyFromElimination_polyT forwardEliminateSlots_polyT).congr (fun _ => by
    simp only [affineFamilyFromElimination, buildAffineRelationFamilySlots, affineDirections])

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

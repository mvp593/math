/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationArithmeticMachine
import IntegerFactoring.EliminationMinorBound
import IntegerFactoring.DyadicRoundingMachine
import IntegerFactoring.ModularArithmeticMachine
import Mathlib.Data.Nat.Size
import ToTuring.Lib.List1b
import ToTuring.Lib.List2
import ToTuring.Lib.List3

namespace IntegerFactoring

open Groundwork

private theorem coefficientGcdSuffix_len (xs : List Int) (k : Nat) :
    len (coefficientGcd (xs.drop k)) ≤ 3 * len xs + 5 := by
  have hb (c : Int) (hc : c ∈ xs.drop k) : c.natAbs ≤ 2 ^ len xs := by
    exact int_abs_le_pow_len (len_le_of_mem (List.mem_of_mem_drop hc))
  have hs := Nat.size_le_size (coefficientGcd_le _ _ hb)
  rw [Nat.size_pow] at hs
  rw [len_nat]
  omega

private theorem coefficientGcdStep_polyT :
    PolyT (fun p : List Int × Int × Nat => p.2.1.natAbs.gcd p.2.2) :=
  let tick := PolyT.snd (PolyT.id' (α := List Int × Int × Nat))
  (PolyT.comp gcd_polyT (PolyT.prodMk (PolyT.natAbs (PolyT.fst tick)) (PolyT.snd tick))).congr (fun _ => rfl)

set_option maxHeartbeats 800000 in
private theorem coefficientGcd_polyT : PolyT coefficientGcd :=
  (PolyT.foldr (l := id) (a := fun _ => 0) (g := fun _ (c : Int) d => c.natAbs.gcd d)
    PolyT.id' (PolyT.const 0) coefficientGcdStep_polyT
    ⟨_, ((PB.const 3).mul PB.id').add (PB.const 5), coefficientGcdSuffix_len⟩).congr (fun _ => rfl)

private theorem equationDivisor_polyT : PolyT equationDivisor := by
  have input := PolyT.id' (α := RelationEquation)
  have hcontent : PolyT (fun r : RelationEquation => coefficientGcd (r.2 :: r.1)) :=
    PolyT.comp coefficientGcd_polyT (PolyT.cons' (PolyT.snd input) (PolyT.fst input))
  exact PolyT.ite' (PolyT.decide_eq hcontent (PolyT.const 0)) (PolyT.const 1) hcontent

private theorem equationCoeffDiv_polyT : PolyT (fun p : RelationEquation × Int => floorDivNat p.2 (equationDivisor p.1)) :=
  let tick := PolyT.id' (α := RelationEquation × Int)
  (PolyT.comp floorDivNat_polyT (PolyT.prodMk (PolyT.snd tick)
    (PolyT.comp equationDivisor_polyT (PolyT.fst tick)))).congr (fun _ => rfl)

set_option maxHeartbeats 800000 in
/-- Compute the primitive integer row using binary GCD and signed division. -/
theorem normalizeEquation_polyT : PolyT normalizeEquation := by
  have input := PolyT.id' (α := RelationEquation)
  have hmap := PolyT.map (f := fun (r : RelationEquation) c => floorDivNat c (equationDivisor r))
    equationCoeffDiv_polyT (PolyT.fst input)
  have hrhs := PolyT.comp (f := fun q : RelationEquation × Int => floorDivNat q.2 (equationDivisor q.1))
    equationCoeffDiv_polyT (PolyT.prodMk input (PolyT.snd input))
  exact (PolyT.prodMk hmap hrhs).congr (fun r => by simp [normalizeEquation, floorDivNat_spec])

set_option maxHeartbeats 1200000 in
private theorem crossCoefficients_polyT :
    PolyT (fun p : Int × Int × List Int × List Int => crossCoefficients p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := Int × Int × List Int × List Int
  have input := PolyT.id' (α := P)
  have xs := PolyT.fst (PolyT.snd (PolyT.snd input))
  have ys := PolyT.snd (PolyT.snd (PolyT.snd input))
  have common := PolyT.id' (α := P × Int × Int)
  have context := PolyT.fst common
  have coeffs := PolyT.snd common
  have paired := PolyT.map (f := fun (p : P) (q : Int × Int) => p.1 * q.1 - p.2.1 * q.2)
    (PolyT.subZ (PolyT.mulZ (PolyT.fst context) (PolyT.fst coeffs))
      (PolyT.mulZ (PolyT.fst (PolyT.snd context)) (PolyT.snd coeffs))) (PolyT.zip xs ys)
  have remaining := PolyT.id' (α := P × Int)
  have left := PolyT.map (f := fun (p : P) x => p.1 * x)
    (PolyT.mulZ (PolyT.fst (PolyT.fst remaining)) (PolyT.snd remaining))
    (PolyT.drop (PolyT.length ys) xs)
  have right := PolyT.map (f := fun (p : P) y => -(p.2.1 * y))
    (PolyT.negZ (PolyT.mulZ (PolyT.fst (PolyT.snd (PolyT.fst remaining))) (PolyT.snd remaining)))
    (PolyT.drop (PolyT.length xs) ys)
  exact (PolyT.append (PolyT.append paired left) right).congr
    (fun p => (crossCoefficients_eq_zip p.1 p.2.1 p.2.2.1 p.2.2.2).symm)

private theorem equationLead_polyT : PolyT equationLead :=
  PolyT.headD (PolyT.fst (PolyT.id' (α := RelationEquation))) (PolyT.const 0)

private theorem equationTail_polyT : PolyT equationTail :=
  let input := PolyT.id' (α := RelationEquation)
  PolyT.prodMk (PolyT.drop (PolyT.const 1) (PolyT.fst input)) (PolyT.snd input)

private theorem crossEquation_polyT : PolyT (fun p : RelationEquation × RelationEquation => crossEquation p.1 p.2) := by
  have input := PolyT.id' (α := RelationEquation × RelationEquation)
  have pivot := PolyT.fst input
  have row := PolyT.snd input
  have a := PolyT.comp equationLead_polyT pivot
  have b := PolyT.comp equationLead_polyT row
  have xs := PolyT.fst (PolyT.comp equationTail_polyT row)
  have ys := PolyT.fst (PolyT.comp equationTail_polyT pivot)
  exact PolyT.prodMk (PolyT.comp crossCoefficients_polyT
    (PolyT.prodMk a (PolyT.prodMk b (PolyT.prodMk xs ys))))
    (PolyT.subZ (PolyT.mulZ a (PolyT.snd row)) (PolyT.mulZ b (PolyT.snd pivot)))

private theorem pickRelationPivot_polyT : PolyT pickRelationPivot := by
  let P := List RelationEquation
  let zeroLead (r : RelationEquation) := decide (equationLead r = 0)
  have hzero : PolyT zeroLead := PolyT.decide_eq equationLead_polyT (PolyT.const 0)
  have test := PolyT.comp hzero (PolyT.snd (PolyT.id' (α := P × RelationEquation)))
  have hdrop : PolyT (fun rs : P => rs.dropWhile zeroLead) :=
    PolyT.dropWhile (f := fun (_ : P) r => zeroLead r) test PolyT.id'
  have htake : PolyT (fun rs : P => rs.takeWhile zeroLead) :=
    PolyT.takeWhile (f := fun (_ : P) r => zeroLead r) test PolyT.id'
  have args := PolyT.id' (α := P × RelationEquation × P)
  have keep : PolyT (fun q : P × RelationEquation × P => q.1.takeWhile zeroLead ++ q.2.2) :=
    PolyT.append (PolyT.comp (f := fun rs : P => rs.takeWhile zeroLead) htake (PolyT.fst args))
      (PolyT.snd (PolyT.snd args))
  exact (PolyT.listCases (d := fun _ => none)
    (f := fun (rs : P) pivot rest => some (pivot, rs.takeWhile zeroLead ++ rest))
    hdrop (PolyT.const none) (PolyT.some' (PolyT.prodMk (PolyT.fst (PolyT.snd args)) keep))).congr
    (fun rows => by
      simp only [pickRelationPivot_eq_scan, zeroLead]
      generalize rows.dropWhile (fun r => decide (equationLead r = 0)) = tail
      cases tail <;> rfl)

/-- One actual forward-elimination step has a polynomial-time TM2
implementation for binary integers and list-encoded rows. -/
theorem eliminateRelationColumn_polyT : PolyT eliminateRelationColumn := by
  let P := List RelationEquation
  let Q := P × RelationEquation × P
  have trim := PolyT.comp equationTail_polyT (PolyT.snd (PolyT.id' (α := P × RelationEquation)))
  have empty := PolyT.prodMk (PolyT.const (none : Option RelationEquation))
    (PolyT.map (f := fun (_ : P) r => equationTail r) trim PolyT.id')
  have result := PolyT.snd (PolyT.id' (α := Q))
  have tick := PolyT.id' (α := Q × RelationEquation)
  have pivot := PolyT.fst (PolyT.snd (PolyT.fst tick))
  have combine := PolyT.comp normalizeEquation_polyT (PolyT.comp crossEquation_polyT
    (PolyT.prodMk pivot (PolyT.snd tick)))
  have update := PolyT.map (f := fun (q : Q) r => normalizeEquation (crossEquation q.2.1 r))
    combine (PolyT.snd result)
  exact PolyT.optionElim (f := fun (_ : P) (found : RelationEquation × P) =>
    (some found.1, found.2.map fun r => normalizeEquation (crossEquation found.1 r)))
    pickRelationPivot_polyT empty (PolyT.prodMk (PolyT.some' (PolyT.fst result)) update)

private theorem len_list_le_mul {α : Type} [Enc α] (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, len x ≤ B) : len xs ≤ xs.length * (B + 2) + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons a as ih =>
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private def forwardEntryBits (n : Nat) : Nat := (n + 1 + n) * (n + 1) + 1

private def forwardRowLen (n : Nat) : Nat := (n + 1) * (3 * forwardEntryBits n + 7) + 2

private theorem forwardRowLen_pb : PB forwardRowLen := by
  have h := PB.id'.add (PB.const 1)
  have hb := (((h.add PB.id').mul h).add (PB.const 1))
  exact (h.mul (((PB.const 3).mul hb).add (PB.const 7))).add (PB.const 2)

private theorem forwardState_len (p : ForwardInput) (k : Nat) :
    let done := forwardEliminate ((forwardSlots p).take k).length (forwardRows p)
    len (done.1.reverse, done.2) ≤ 2 * len p * (forwardRowLen (len p) + 6) + 6 := by
  let L := len p
  let width := (forwardSlots p).length
  let rows := forwardRows p
  let steps := ((forwardSlots p).take k).length
  let done := forwardEliminate steps rows
  have hin : len p.1 ≤ L ∧ len p.2 ≤ L := by
    change len p.1 ≤ len p ∧ len p.2 ≤ len p
    rw [show len p = len p.1 + len p.2 + 2 from len_pair p.1 p.2]
    omega
  have hwidth : width ≤ L := by
    unfold width forwardSlots
    split
    · exact (length_le_len p.1).trans hin.1
    · exact Nat.zero_le _
  have hsteps : steps ≤ width := List.length_take_le' _ _
  have hrLen : rows.length ≤ L := by
    unfold rows forwardRows
    split
    · exact (length_le_len p.2).trans hin.2
    · exact Nat.zero_le _
  have hinWidth : ∀ r ∈ rows, r.1.length = width := by
    intro r hr
    by_cases hs : forwardShape p = true
    · have hh : p.2.all (fun r => decide (r.1.length = p.1.length)) = true := hs
      have ha := List.all_eq_true.mp hh
      simpa [rows, forwardRows, width, forwardSlots, hs] using
        (decide_eq_true_eq.mp (ha r (by simpa [rows, forwardRows, hs] using hr)))
    · simp [rows, forwardRows, hs] at hr
  have hinEntries : ∀ r ∈ rows, ∀ c ∈ augmentedCoefficients r, c.natAbs ≤ 2 ^ L := by
    intro r hr c hc
    have hm : r ∈ p.2 := by
      unfold rows forwardRows at hr
      split at hr
      · exact hr
      · simp at hr
    have hlen := (len_le_of_mem hm).trans hin.2
    rw [show len r = len r.1 + len r.2 + 2 from len_pair r.1 r.2] at hlen
    rcases List.mem_cons.mp hc with rfl | hc
    · exact int_abs_le_pow_len (by omega)
    · exact int_abs_le_pow_len ((len_le_of_mem hc).trans (by omega))
  have hw : ∀ r ∈ rows, r.1.length = steps + (width - steps) := by
    intro r hr
    rw [hinWidth r hr]
    omega
  have rowLen (r : RelationEquation) (hw : r.1.length ≤ L)
      (hb : ∀ c ∈ augmentedCoefficients r, c.natAbs.size ≤ forwardEntryBits L) : len r ≤ forwardRowLen L := by
    have he (c : Int) (hc : c ∈ augmentedCoefficients r) : len c ≤ 3 * forwardEntryBits L + 5 := by
      have hsize := hb c hc
      rw [len_int]
      omega
    have hn := len_list_le_mul r.1 (3 * forwardEntryBits L + 5)
      (fun c hc => he c (List.mem_cons.mpr (Or.inr hc)))
    rw [show 3 * forwardEntryBits L + 5 + 2 = 3 * forwardEntryBits L + 7 by omega] at hn
    have hc := Nat.mul_le_mul_right (3 * forwardEntryBits L + 7) hw
    have hb := he r.2 (List.mem_cons.mpr (Or.inl rfl))
    rw [show len r = len r.1 + len r.2 + 2 from len_pair r.1 r.2]
    unfold forwardRowLen
    rw [Nat.succ_mul]
    omega
  have sized (j : Nat) (hj : j ≤ L) (c : Int)
      (hc : c.natAbs.size ≤ ((j + 1).size + L) * (j + 1) + 1) :
      c.natAbs.size ≤ forwardEntryBits L := by
    have hs : (j + 1).size ≤ L + 1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.succ_le_succ hj)
    exact hc.trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right hs L) (Nat.succ_le_succ hj)))
  have activeLen (j : Nat) (hj : j ≤ width) (r : RelationEquation)
      (hr : r ∈ (forwardEliminate j rows).2) : len r ≤ forwardRowLen L := by
    have hrect : ∀ r ∈ rows, r.1.length = j + (width - j) := by
      intro r hm
      rw [hinWidth r hm]
      omega
    obtain ⟨_, _, _, hrows⟩ := forwardEliminate_sources j (width - j) rows hrect
    refine rowLen r ((hrows r hr).1.le.trans ((Nat.sub_le _ _).trans hwidth)) (fun c hc => ?_)
    exact sized j (hj.trans hwidth) c (forwardEliminate_entry_size j (width - j) L rows hrect hinEntries hr hc)
  have ha := len_list_le_mul done.2 (forwardRowLen L) (activeLen steps hsteps)
  have hap : done.2.length * (forwardRowLen L + 2) ≤ L * (forwardRowLen L + 2) :=
    Nat.mul_le_mul_right _ ((forwardEliminate_residualCount steps rows).trans hrLen)
  have hp := len_list_le_mul done.1.reverse (forwardRowLen L + 4) (by
    intro q hq
    cases q with
    | none => simp [len_none]
    | some r =>
      obtain ⟨j, hj, hr⟩ := forwardEliminate_pivot_mem_prefix (List.mem_reverse.mp hq)
      rw [len_some]
      exact Nat.add_le_add_right (activeLen j (hj.le.trans hsteps) r hr) 4)
  rw [show forwardRowLen L + 4 + 2 = forwardRowLen L + 6 by omega] at hp
  have hnp : done.1.reverse.length ≤ L := by
    rw [List.length_reverse]
    exact (forwardEliminate_length steps rows).le.trans (hsteps.trans hwidth)
  have hpp := Nat.mul_le_mul_right (forwardRowLen L + 6) hnp
  have hconv := Nat.mul_le_mul_left L (by omega : forwardRowLen L + 2 ≤ forwardRowLen L + 6)
  change len (done.1.reverse, done.2) ≤ 2 * L * (forwardRowLen L + 6) + 6
  rw [len_pair, Nat.two_mul, Nat.add_mul]
  omega

private theorem forwardShape_polyT : PolyT forwardShape := by
  have pair := PolyT.id' (α := ForwardInput × RelationEquation)
  exact PolyT.all (f := fun (p : ForwardInput) (r : RelationEquation) => decide (r.1.length = p.1.length))
    (PolyT.decide_eq (PolyT.length (PolyT.fst (PolyT.snd pair))) (PolyT.length (PolyT.fst (PolyT.fst pair))))
    (PolyT.snd PolyT.id')

private abbrev ForwardState := RelationPivots × List RelationEquation

private theorem forwardEliminateStep_polyT : PolyT forwardEliminateStep := by
  have input := PolyT.id' (α := ForwardState)
  have next := PolyT.comp eliminateRelationColumn_polyT (PolyT.snd input)
  exact PolyT.prodMk (PolyT.cons' (PolyT.fst next) (PolyT.fst input)) (PolyT.snd next)

/-- Compile the entire forward loop. The determinant proof bounds every
prefix state, including the saved pivots in reverse order. -/
theorem forwardEliminateSlots_polyT : PolyT (fun p : ForwardInput => forwardEliminateSlots p.1 p.2) := by
  have input := PolyT.id' (α := ForwardInput)
  have hshape := PolyT.decide_eq_true forwardShape_polyT
  have hs : PolyT forwardSlots := PolyT.ite' hshape (PolyT.fst input) (PolyT.const [])
  have hr : PolyT forwardRows := PolyT.ite' hshape (PolyT.snd input) (PolyT.const [])
  have tick := PolyT.id' (α := ForwardInput × ForwardState × Bool)
  have step := PolyT.comp forwardEliminateStep_polyT (PolyT.fst (PolyT.snd tick))
  have hfold : PolyT (fun p : ForwardInput =>
      (forwardSlots p).foldl (fun s _ => forwardEliminateStep s) (([] : RelationPivots), forwardRows p)) := by
    refine PolyT.foldl (g := fun _ s _ => forwardEliminateStep s) hs
      (PolyT.prodMk (PolyT.const []) hr) step ?_
    refine ⟨_, ((((PB.const 2).mul PB.id').mul (forwardRowLen_pb.add (PB.const 6))).add (PB.const 6)), ?_⟩
    intro p k
    simpa only [forwardEliminate_foldl, List.append_nil] using forwardState_len p k
  exact (PolyT.prodMk (PolyT.reverse (PolyT.fst hfold)) (PolyT.snd hfold)).congr
    (fun p => by simp [forwardEliminateSlots, forwardEliminate_foldl])

set_option maxHeartbeats 800000 in
private theorem backSubstituteStep_polyT :
    PolyT (fun p : Int × Option RelationEquation × ScaledRelationPoint => backSubstituteStep p.1 p.2.1 p.2.2) := by
  let P := Int × Option RelationEquation × ScaledRelationPoint
  let Found := P × RelationEquation
  have input := PolyT.id' (α := P)
  have point := PolyT.snd (PolyT.snd input)
  have scale := PolyT.fst point
  have free := PolyT.prodMk scale
    (PolyT.cons' (PolyT.mulZ (PolyT.fst input) scale) (PolyT.snd point))
  have found := PolyT.id' (α := Found)
  have row := PolyT.snd found
  have p := PolyT.snd (PolyT.snd (PolyT.fst found))
  have a := PolyT.comp equationLead_polyT row
  have tail := PolyT.fst (PolyT.comp equationTail_polyT row)
  have dot := PolyT.comp relationDot_polyT (PolyT.prodMk tail (PolyT.snd p))
  have x := PolyT.subZ (PolyT.mulZ (PolyT.snd row) (PolyT.fst p)) dot
  have tick := PolyT.id' (α := Found × Int)
  have values := PolyT.map (f := fun (q : Found) v => equationLead q.2 * v)
    (PolyT.mulZ (PolyT.comp (f := fun q : Found => equationLead q.2) a (PolyT.fst tick))
      (PolyT.snd tick)) (PolyT.snd p)
  exact PolyT.optionElim (f := fun (q : P) r => (equationLead r * q.2.2.1,
    (r.2 * q.2.2.1 - relationDot (equationTail r).1 q.2.2.2) :: q.2.2.2.map (equationLead r * ·)))
    (PolyT.fst (PolyT.snd input)) free (PolyT.prodMk (PolyT.mulZ a (PolyT.fst p)) (PolyT.cons' x values))

private abbrev BackInput := List Int × RelationPivots

private def paddedFree (p : BackInput) : List Int := p.1 ++ p.2.map (fun _ => 0)

private def backPointLen (L : Nat) : Nat := (L + 1) * (3 * (L * (2 * L + 2)) + 10) + 2

private theorem backPointLen_pb : PB backPointLen := by
  have h := PB.id'.mul (((PB.const 2).mul PB.id').add (PB.const 2))
  exact ((PB.id'.add (PB.const 1)).mul (((PB.const 3).mul h).add (PB.const 10))).add (PB.const 2)

private theorem backFold_len (p : BackInput) (k : Nat) :
    len (((p.2.zip (paddedFree p)).drop k).foldr (fun e s => backSubstituteStep e.2 e.1 s) (1, [])) ≤
      backPointLen (len p) := by
  let L := len p
  let free := (paddedFree p).drop k
  let pivots := p.2.drop k
  let point := backSubstitute free pivots
  have hin : len p.1 ≤ L ∧ len p.2 ≤ L := by
    change len p.1 ≤ len p ∧ len p.2 ≤ len p
    rw [show len p = len p.1 + len p.2 + 2 from len_pair p.1 p.2]
    omega
  have hlen : pivots.length ≤ L := (length_le_len _).trans ((len_drop_le _ _).trans hin.2)
  have hpad : pivots.length ≤ free.length := by
    simp only [pivots, free, paddedFree, List.length_drop, List.length_append, List.length_map]
    omega
  have hf (x : Int) (hx : x ∈ free) : x.natAbs ≤ 2 ^ L := by
    change x ∈ (p.1 ++ p.2.map (fun _ => 0)).drop k at hx
    rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hx | hx
    · exact int_abs_le_pow_len ((len_le_of_mem hx).trans hin.1)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_le _
  have hp (row : RelationEquation) (hr : some row ∈ pivots) : pivotRowBound L (2 ^ L) row := by
    have hm := (len_le_of_mem (List.mem_of_mem_drop hr)).trans hin.2
    rw [len_some, show len row = len row.1 + len row.2 + 2 from len_pair row.1 row.2] at hm
    exact ⟨(length_le_len row.1).trans (by omega), int_abs_le_pow_len (by omega),
      fun c hc => int_abs_le_pow_len ((len_le_of_mem hc).trans (by omega))⟩
  have hb := backSubstitute_power_bound free pivots L L L L Nat.lt_two_pow_self hf hp
  change point.1.natAbs ≤ _ ∧ ∀ a ∈ point.2, a.natAbs ≤ _ at hb
  let B := L * (2 * L + 2)
  have he : pivots.length * (max (L + L) L + 2) ≤ B := by
    rw [max_eq_left (by omega), ← Nat.two_mul]
    exact Nat.mul_le_mul_right _ hlen
  have width (x : Int) (hx : x.natAbs ≤ 2 ^ (pivots.length * (max (L + L) L + 2))) :
      len x ≤ 3 * B + 8 := by
    have hsize := Nat.size_le_size (hx.trans (Nat.pow_le_pow_right (by decide) he))
    rw [Nat.size_pow] at hsize
    rw [len_int]
    omega
  have hscale := width _ hb.1
  have hnums := len_list_le_mul point.2 (3 * B + 8) (fun x hx => width x (hb.2 x hx))
  rw [show 3 * B + 8 + 2 = 3 * B + 10 by omega] at hnums
  have hcount : point.2.length ≤ L := (backSubstitute_spec free pivots).1.le.trans hlen
  have hprod := Nat.mul_le_mul_right (3 * B + 10) hcount
  rw [List.zip_eq_zipWith, List.drop_zipWith, ← List.zip_eq_zipWith]
  change len (((pivots.zip free).foldr _ _)) ≤ _
  rw [backSubstitute_foldr_zip free pivots hpad]
  change len point ≤ _
  rw [show len point = len point.1 + len point.2 + 2 from len_pair point.1 point.2]
  change len point.1 + len point.2 + 2 ≤ (L + 1) * (3 * B + 10) + 2
  rw [Nat.succ_mul]
  omega

private theorem paddedFree_polyT : PolyT paddedFree := by
  have input := PolyT.id' (α := BackInput)
  exact PolyT.append (PolyT.fst input)
    (PolyT.map (f := fun (_ : BackInput) (_ : Option RelationEquation) => (0 : Int))
      (PolyT.const 0) (PolyT.snd input))

private abbrev BackTick := BackInput × (Option RelationEquation × Int) × ScaledRelationPoint

private theorem backTick_polyT : PolyT (fun q : BackTick => backSubstituteStep q.2.1.2 q.2.1.1 q.2.2) :=
  let tick := PolyT.snd (PolyT.id' (α := BackTick))
  (PolyT.comp backSubstituteStep_polyT (PolyT.prodMk (PolyT.snd (PolyT.fst tick))
    (PolyT.prodMk (PolyT.fst (PolyT.fst tick)) (PolyT.snd tick)))).congr (fun _ => rfl)

private def paddedBackSubstitute (p : BackInput) : ScaledRelationPoint :=
  (p.2.zip (paddedFree p)).foldr (fun e s => backSubstituteStep e.2 e.1 s) (1, [])

private theorem paddedBackSubstitute_polyT : PolyT paddedBackSubstitute :=
  (PolyT.foldr (l := fun p : BackInput => p.2.zip (paddedFree p))
    (g := fun _ e s => backSubstituteStep e.2 e.1 s)
    (PolyT.zip (PolyT.snd (PolyT.id' (α := BackInput))) paddedFree_polyT)
    (PolyT.const ((1, []) : ScaledRelationPoint)) backTick_polyT
    ⟨backPointLen, backPointLen_pb, backFold_len⟩).congr (fun _ => rfl)

/-- Polynomial-time back substitution on a supplied pivot trace. Its suffix
bound also covers arbitrary pivot lists, regardless of how they were made. -/
theorem backSubstitute_polyT : PolyT (fun p : BackInput => backSubstitute p.1 p.2) :=
  paddedBackSubstitute_polyT.congr (fun p => by
    simpa only [paddedBackSubstitute, paddedFree, List.map_const'] using backSubstitute_foldr p.1 p.2)

theorem solveRelationSystemSlots_polyT :
    PolyT (fun p : ForwardInput × List Int => solveRelationSystemSlots p.1.1 p.1.2 p.2) := by
  let P := ForwardInput × List Int
  let out (p : P) := forwardEliminateSlots p.1.1 p.1.2
  have input := PolyT.id' (α := P)
  have hout : PolyT out := PolyT.comp forwardEliminateSlots_polyT (PolyT.fst input)
  have hshape := PolyT.comp forwardShape_polyT (PolyT.fst input)
  have hback := PolyT.comp backSubstitute_polyT (PolyT.prodMk (PolyT.snd input) (PolyT.fst hout))
  have row := PolyT.snd (PolyT.id' (α := List RelationEquation × RelationEquation))
  have hcheck : PolyT residualConsistent := PolyT.all (f := fun (_ : List RelationEquation) (r : RelationEquation) =>
    decide (r.2 = 0))
    (PolyT.decide_eq (PolyT.snd row) (PolyT.const 0)) PolyT.id'
  have h := PolyT.ite' (PolyT.decide_eq_true (PolyT.and' hshape (PolyT.comp hcheck (PolyT.snd hout))))
    (PolyT.some' hback) (PolyT.const none)
  refine h.congr (fun p => ?_)
  by_cases hs : forwardShape p.1 = true
  · simp [out, solveRelationSystemSlots, solveRelationSystem, forwardEliminateSlots, forwardSlots, forwardRows, hs]
  · have hf : forwardShape p.1 = false := by cases he : forwardShape p.1 <;> simp_all
    simp [solveRelationSystemSlots, hf]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

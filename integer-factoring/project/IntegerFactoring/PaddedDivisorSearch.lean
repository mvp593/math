/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactoringDriver
import IntegerFactoring.FactoringParametersMachine
import IntegerFactoring.CandidateLocalMachine
import IntegerFactoring.CandidateRecoveryMachine
import IntegerFactoring.PaddedFactoring
import IntegerFactoring.PerfectPowerMachine
import ToTuring.Lib.List2

namespace IntegerFactoring

open Groundwork

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All explicit list allocations in the outer search use prefixes of the
supplied unary fuel. Counts themselves are computed in binary. -/
structure OuterFactoringBudget (bits slots : Nat) : Prop where
  index : factoringIndexCount bits ≤ slots
  width : factoringWidth bits ≤ slots
  target : factoringTargetBound bits ≤ slots
  wide : 2 * factoringBracketBudget bits ≤ slots
  narrow : factoringNarrowBound bits ≤ slots

theorem outerFactoringBudget_of_scale {bits slots : Nat} (hb : 0 < bits)
    (hslots : 2 ^ (120000 * factoringScale bits) ≤ slots) :
    OuterFactoringBudget bits slots := by
  let z := factoringLog bits
  let h := factoringHeight bits
  let v := factoringScale bits
  have hd := factoringDegree_pos hb
  have hz : 0 < z := Nat.succ_pos _
  have hzh : z ≤ h := Nat.le_mul_of_pos_left _ hd
  have hhv : h ≤ v := Nat.le_mul_of_pos_left _ hd
  have hpow {e : Nat} (he : e ≤ 120000 * v) : 2 ^ e ≤ slots :=
    (Nat.pow_le_pow_right (by decide) he).trans hslots
  have hshort : factoringNarrowBound bits ≤ 2 ^ (1 + 2 * z + 100000 * v) := by
    have hb2 : bits ^ 2 ≤ 2 ^ (2 * z) := by
      rw [Nat.mul_comm 2 z, Nat.pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
    change 2 * bits ^ 2 * 2 ^ (100000 * v) ≤ 2 ^ (1 + 2 * z + 100000 * v)
    rw [Nat.pow_add 2 (1 + 2 * z) (100000 * v), Nat.pow_add 2 1 (2 * z), Nat.pow_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb2)
  have hwide : 2 * factoringBracketBudget bits ≤ 2 ^ (1 + 2 * z + 100000 * v + 10000 * h) := by
    calc
      _ = factoringNarrowBound bits * factoringWidth bits := by
        simp only [factoringNarrowBound, factoringBracketBudget, Nat.mul_assoc]
      _ ≤ 2 ^ (1 + 2 * z + 100000 * v) * 2 ^ (10000 * h) :=
        Nat.mul_le_mul_right _ hshort
      _ = _ := (Nat.pow_add ..).symm
  have hindex : factoringIndexCount bits ≤ 2 ^ (1001 * v) := by
    simpa only [factoringIndexCap, List.length_replicate, v] using factoringIndexCap_length_le hb
  exact ⟨hindex.trans (hpow (by omega)), hpow (by omega : 10000 * h ≤ 120000 * v),
    hpow (by omega : 1000 * h ≤ 120000 * v), hwide.trans (hpow (by omega)), hshort.trans (hpow (by omega))⟩

private theorem cofactorBudget_le {A n m : Nat} (hA : 480000 ≤ A)
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    2 ^ (120000 * factoringScale (factoringLog m)) ≤ 2 ^ factoringBudgetExponent A n.size := by
  have hn : n ≠ 0 := by omega
  have hlogLe : m.log2 ≤ n.log2 := (Nat.le_log2 hn).mpr ((Nat.log2_self_le (by omega)).trans hmn)
  have hnsize : n.log2 < n.size := Nat.lt_size.mpr (Nat.log2_self_le hn)
  have hbits : factoringLog m ≤ n.size := by unfold factoringLog; omega
  have hscale := factoringScale_le_of_le hbits
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 120000 * (4 * factoringScale n.size) := Nat.mul_le_mul_left _ hscale
    _ = 480000 * factoringScale n.size := by rw [← Nat.mul_assoc]
    _ ≤ A * factoringScale n.size := Nat.mul_le_mul_right _ hA
    _ ≤ factoringBudgetExponent A n.size := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- The single budget computed from the original input covers all outer
allocations on its cofactors. -/
theorem outerFactoringBudget_on_cofactors {A n m : Nat} (hA : 480000 ≤ A)
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    OuterFactoringBudget (factoringLog m) (2 ^ factoringBudgetExponent A n.size) :=
  outerFactoringBudget_of_scale (Nat.succ_pos _) (cofactorBudget_le hA hm hmn)

/-- The same cofactor budget pays for root-refinement slots, logarithm
terms, coefficient precision, and visits in the full minor search tree. -/
theorem candidateRecoveryBudget_on_cofactors {A n m target : Nat} (hA : 480000 ≤ A)
    (hm : 2 ≤ m) (hmn : m ≤ n) {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (hf : candidateFiniteFamily m target fields = some (marks, family)) :
    let bits := factoringLog m
    let p := candidateOrderProjectionPrecision bits marks.length
    let fuel := 2 ^ factoringBudgetExponent A n.size
    (candidateRootRefinementSlots bits p).length ≤ fuel ∧
    candidateLogSeriesTerms bits p ≤ fuel ∧
    candidateLogWeightBits bits p ≤ fuel ∧
    minorEnumerationCalls (candidateOrderDimension bits) family.2.2.length + 1 ≤ fuel := by
  intro bits p fuel
  let h := factoringHeight bits
  let d := factoringDegree bits
  let v := factoringScale bits
  let P := (2 : Nat) ^ (40000 * h + 21)
  have hb : 0 < bits := Nat.succ_pos _
  have hd := factoringDegree_pos hb
  have hdh : d ≤ h := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hhv : h ≤ v := Nat.le_mul_of_pos_left _ hd
  have hwide := candidateFiniteFamily_marks_le hf
  have hp : p ≤ P := (candidateOrderSchedule_height_bounds hwide).1
  have hbound : 2 ^ (120000 * v) ≤ fuel := cofactorBudget_le hA hm hmn
  have htwo : P + P ≤ fuel := calc
    _ = 2 ^ (40000 * h + 22) := by rw [Nat.pow_succ 2 (40000 * h + 21), Nat.mul_two]
    _ ≤ 2 ^ (120000 * v) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ fuel := hbound
  have hP : 40000 * h + 21 ≤ P := Nat.lt_two_pow_self.le
  have hsize (k : Nat) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hdim : candidateOrderDimension bits ≤ 2 * factoringDegree bits := by
    unfold candidateOrderDimension
    omega
  have hcalls := minorEnumerationCalls_fixed_bound hb (candidateFiniteFamily_directions_le hf) hdim
  refine ⟨?_, ?_, ?_, hcalls.trans ((Nat.pow_le_pow_right (by decide)
    (by omega : 50000 * v ≤ 120000 * v)).trans hbound)⟩
  · simp only [candidateRootRefinementSlots, List.length_replicate]
    change 9905 * h + (p + 5) ≤ fuel
    omega
  · unfold candidateLogSeriesTerms
    change (10000 * h + 3).size + (p + 5) ≤ fuel
    have hs := hsize (10000 * h + 3)
    omega
  · unfold candidateLogWeightBits
    change p + 3 + d.size + (10000 * h).size ≤ fuel
    have hsd := hsize d
    have hsh := hsize (10000 * h)
    omega

theorem recoverFactoringOrderWithFuel_eq_on_cofactors {A n m target : Nat} (hA : 480000 ≤ A)
    (hm : 2 ≤ m) (hmn : m ≤ n) (fields : List Int × List Int) :
    recoverFactoringOrderWithFuel (List.replicate (2 ^ factoringBudgetExponent A n.size) ()) m target fields =
      recoverFactoringOrder m target fields := by
  apply recoverFactoringOrderWithFuel_eq
    (by simpa only [candidateRecoveryFuel, List.length_replicate] using cofactorBudget_le hA hm hmn)
  intro marks family hf
  simp only [List.length_replicate]
  refine ⟨(candidateFiniteFamily_directions_le hf).trans (outerFactoringBudget_on_cofactors hA hm hmn).width, ?_⟩
  exact (Nat.le_succ _).trans (candidateRecoveryBudget_on_cofactors hA hm hmn hf).2.2.2

def evaluateFactoringCandidateWithFuel (fuel : List Unit) (n target : Nat)
    (p : Perturbation) : Option CandidateAnswer :=
  let bits := factoringLog n
  if candidateRecoveryFuel bits ≤ fuel.length ∧
      2 ≤ target ∧ target ≤ factoringTargetBound bits then do
    let prepared ← factoringCandidateFieldsOrDivisorWithFuel fuel n target p
    prepared.elim (fun d => some (.inl d)) (recoverFactoringOrderWithFuel fuel n target)
  else none

theorem evaluateFactoringCandidateWithFuel_eq_on_cofactors {A n m : Nat} (hA : 480000 ≤ A)
    (hm : 2 ≤ m) (hmn : m ≤ n) {target : Nat}
    (htarget : target ∈ factoringTargetPrimes (factoringLog m)) (p : Perturbation) :
    evaluateFactoringCandidateWithFuel (List.replicate (2 ^ factoringBudgetExponent A n.size) ()) m target p =
      evaluateFactoringCandidate m (recoverFactoringOrder m) target p := by
  have hfuel := cofactorBudget_le hA hm hmn
  have ht := mem_factoringTargetPrimes.mp htarget
  have hmasks : 2 ^ factoringDegree (factoringLog m) ≤ 2 ^ factoringBudgetExponent A n.size := by
    have hd := factoringDegree_pos (Nat.succ_pos m.log2)
    have hdh : factoringDegree (factoringLog m) ≤ factoringHeight (factoringLog m) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hhv : factoringHeight (factoringLog m) ≤ factoringScale (factoringLog m) :=
      Nat.le_mul_of_pos_left _ hd
    apply Nat.le_trans _ hfuel
    apply Nat.pow_le_pow_right (by decide)
    have h := hdh.trans hhv
    omega
  have htargetFuel := ht.2.2.trans (outerFactoringBudget_on_cofactors hA hm hmn).target
  have hprepared := factoringCandidateFieldsOrDivisorWithFuel_eq (n := m) (target := target) (p := p)
    (fuel := List.replicate (2 ^ factoringBudgetExponent A n.size) ())
    (by simpa only [List.length_replicate] using hmasks)
    (by simpa only [List.length_replicate] using htargetFuel)
  simp only [evaluateFactoringCandidateWithFuel, candidateRecoveryFuel, List.length_replicate,
    hfuel, ht.1.two_le, ht.2.2, and_self, if_true]
  rw [hprepared]
  unfold evaluateFactoringCandidate
  rcases factoringCandidateFieldsOrDivisor m target p with _ | data
  · rfl
  · rcases data with _ | fields
    · rfl
    · exact recoverFactoringOrderWithFuel_eq_on_cofactors hA hm hmn fields

theorem evaluateFactoringCandidateWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Perturbation =>
      evaluateFactoringCandidateWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × Perturbation
  let Fields := List Int × List Int
  let Q := P × Sum Nat Fields
  have input := PolyT.id' (α := P)
  have fuel := PolyT.fst input
  have number := PolyT.fst (PolyT.snd input)
  have target := PolyT.fst (PolyT.snd (PolyT.snd input))
  have hscale : Unary (fun p : P => factoringScale (factoringLog p.2.1)) :=
    factoringInputScale_unary.comp number
  have hcount : PolyT (fun p : P => candidateRecoveryFuel (factoringLog p.2.1)) :=
    PolyT.two_pow ((Unary.const 120000).mul hscale)
  have htarget : PolyT (fun p : P => factoringTargetBound (factoringLog p.2.1)) :=
    PolyT.comp (f := fun n : Nat => factoringTargetBound (factoringLog n))
      (g := fun p : P => p.2.1) factoringTargetBound_polyT number
  have hcheck := PolyT.decide_and (PolyT.decide_le hcount (PolyT.length fuel))
    (PolyT.decide_and (PolyT.decide_le (PolyT.const 2) target) (PolyT.decide_le target htarget))
  have args := PolyT.id' (α := Q × Fields)
  have ctx := PolyT.fst (PolyT.fst args)
  have hfields : PolyT (fun r : Q × Fields =>
      recoverFactoringOrderWithFuel r.1.1.1 r.1.1.2.1 r.1.1.2.2.1 r.2) :=
    PolyT.comp (f := fun p : (List Unit × Nat × Nat) × (List Int × List Int) =>
        recoverFactoringOrderWithFuel p.1.1 p.1.2.1 p.1.2.2 p.2)
      (g := fun r : Q × Fields => ((r.1.1.1, r.1.1.2.1, r.1.1.2.2.1), r.2))
      recoverFactoringOrderWithFuel_polyT
      (PolyT.prodMk (PolyT.prodMk (PolyT.fst ctx) (PolyT.prodMk (PolyT.fst (PolyT.snd ctx))
        (PolyT.fst (PolyT.snd (PolyT.snd ctx))))) (PolyT.snd args))
  have hbranch : PolyT (fun q : Q =>
      q.2.elim (fun d => some (.inl d)) (recoverFactoringOrderWithFuel q.1.1 q.1.2.1 q.1.2.2.1)) :=
    PolyT.sumElim (s := fun q : Q => q.2)
      (f := fun (_ : Q) d => some (.inl d : CandidateAnswer))
      (g := fun (q : Q) fields => recoverFactoringOrderWithFuel q.1.1 q.1.2.1 q.1.2.2.1 fields)
      (PolyT.snd (PolyT.id' (α := Q)))
      (PolyT.some' (PolyT.inl' (PolyT.snd (PolyT.id' (α := Q × Nat))))) hfields
  exact PolyT.ite' hcheck (PolyT.optionBind (f := fun (p : P) (data : Sum Nat Fields) =>
    data.elim (fun d => some (.inl d)) (recoverFactoringOrderWithFuel p.1 p.2.1 p.2.2.1))
    hbranch factoringCandidateFieldsOrDivisorWithFuel_polyT)
    (PolyT.const none)

private def paddedTargets (fuel : List Unit) (bits : Nat) : List Nat :=
  factoringPrimeWindow (2 ^ (factoringTargetBits bits - 1)) (fuel.take (factoringTargetBound bits)).length

private def paddedBox (fuel : List Unit) (bits : Nat) : List Perturbation :=
  coefficientBoxFromCaps (fuel.take (2 * factoringBracketBudget bits), fuel.take (factoringNarrowBound bits))

private def paddedPresieve (fuel : List Unit) (n : Nat) : Option Nat :=
  let bits := factoringLog n
  boundedPresieve n (factoringRootBase n) (fuel.take (factoringIndexCount bits)).length
    (fuel.take (factoringWidth bits)).length

private def paddedSearch (fuel : List Unit) (n : Nat)
    (evaluate : Nat → Perturbation → Option CandidateAnswer) (bases : List Nat) : Option Nat :=
  let bits := factoringLog n
  searchCandidateDivisor n evaluate (paddedTargets fuel bits) (paddedBox fuel bits)
    (fuel.take (factoringIndexCount bits)) bases

/-- Run the same guards, candidate sweep, and splitting pass as the
scheduled driver, using fuel prefixes for the explicit scans. -/
def paddedFactoringDivisor (threshold k : Nat)
    (evaluate : List Unit → Nat → Nat → Perturbation → Option CandidateAnswer)
    (fuel : List Unit) (n : Nat) : Option Nat :=
  withTrialFallback threshold (fun m =>
    let bases := factoringBases k m
    (perfectPowerDivisor m).orElse (fun _ =>
      if checkPrimeAfterPower m bases then none
      else (paddedPresieve fuel m).orElse (fun _ => paddedSearch fuel m (evaluate fuel m) bases))) n

theorem paddedFactoringDivisor_eq_scheduled (threshold k : Nat)
    (evaluate : List Unit → Nat → Nat → Perturbation → Option CandidateAnswer)
    (recover : Nat → Nat → List Int × List Int → Option CandidateAnswer)
    (fuel : List Unit) (n : Nat) (hbudget : OuterFactoringBudget (factoringLog n) fuel.length)
    (heval : ∀ a ∈ factoringTargetPrimes (factoringLog n), ∀ p ∈ factoringCoefficientBox (factoringLog n),
      evaluate fuel n a p = evaluateFactoringCandidate n (recover n) a p) :
    paddedFactoringDivisor threshold k evaluate fuel n = scheduledFactoringDivisor threshold k recover n := by
  let bits := factoringLog n
  change OuterFactoringBudget bits fuel.length at hbudget
  have htarget : paddedTargets fuel bits = factoringTargetPrimes bits := by
    simp only [paddedTargets, factoringTargetPrimes, List.length_take, Nat.min_eq_left hbudget.target]
  have range_eq (cap : List Unit) : saturationIndices cap = List.range' 1 cap.length := by
    unfold saturationIndices
    simpa only [List.range_eq_range', Nat.add_comm 1, Nat.zero_add] using
      (List.map_add_range' (a := 1) 0 cap.length 1)
  have hbox : paddedBox fuel bits = factoringCoefficientBox bits := by
    simp only [paddedBox, coefficientBoxFromCaps, factoringCoefficientBox, range_eq, List.length_take,
      Nat.min_eq_left hbudget.wide, Nat.min_eq_left hbudget.narrow]
  have hcap : fuel.take (factoringIndexCount bits) = factoringIndexCap bits := by
    have same : fuel = List.replicate fuel.length () :=
      List.eq_replicate_of_mem (fun x _ => Subsingleton.elim x ())
    nth_rw 1 [same]
    simp only [List.take_replicate, Nat.min_eq_left hbudget.index, factoringIndexCap]
  have hsieve : paddedPresieve fuel n = factoringPresieve n := by
    change boundedPresieve n (factoringRootBase n) (fuel.take (factoringIndexCount bits)).length
      (fuel.take (factoringWidth bits)).length = factoringPresieve n
    simp only [factoringPresieve, hcap, List.length_take, Nat.min_eq_left hbudget.width]
    rfl
  dsimp only [bits] at htarget hbox hcap
  have hsearch :
      paddedSearch fuel n (evaluate fuel n) (factoringBases k n) =
        searchFactoringDivisor n (recover n) (factoringBases k n) := by
    simp only [paddedSearch, searchFactoringDivisor, htarget, hbox, hcap, searchCandidateDivisor]
    rw [searchCertificates_congr_on n heval]
  simp only [paddedFactoringDivisor, scheduledFactoringDivisor, withTrialFallback, tryFactoringDivisor, hsieve, hsearch]

private theorem clog_two_eq_size_pred (n : Nat) : Nat.clog 2 n = (n - 1).size := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    apply Nat.le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_size_self n)
    · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide) (n + 1))

private theorem lowerTarget_polyT : PolyT (fun n => 2 ^ (factoringTargetBits (factoringLog n) - 1)) :=
  PolyT.two_pow (Unary.of_le factoringInputTargetBits_unary
    (PolyT.sub factoringInputTargetBits_unary.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..))

private theorem indexCount_polyT : PolyT (fun n => factoringIndexCount (factoringLog n)) := by
  let e (n : Nat) := factoringLog n * Nat.clog 2 (6 * factoringLog n) / factoringTargetBits (factoringLog n)
  have hlog : PolyT (fun n => Nat.clog 2 (6 * factoringLog n)) :=
    (PolyT.size' (PolyT.sub (PolyT.mul (PolyT.const 6) factoringLog_unary.poly) (PolyT.const 1))).congr
      (fun n => (clog_two_eq_size_pred (6 * factoringLog n)).symm)
  have he : PolyT e := PolyT.div (PolyT.mul factoringLog_unary.poly hlog) factoringInputTargetBits_unary.poly
  have heu : Unary e := Unary.of_le factoringInputScale_unary he
    (fun n => factoringIndexExponent_le (Nat.succ_pos n.log2))
  exact PolyT.two_pow (factoringInputTargetBits_unary.add heu)

private theorem narrowBound_polyT : PolyT (fun n => factoringNarrowBound (factoringLog n)) := by
  have hscale : PolyT (fun n => factoringBoxScale (factoringLog n)) :=
    PolyT.two_pow ((Unary.const 100000).mul factoringInputScale_unary)
  have hb := factoringLog_unary.poly
  unfold factoringNarrowBound
  simp only [Nat.pow_two]
  exact PolyT.mul (PolyT.mul (PolyT.const 2) (PolyT.mul hb hb)) hscale

private theorem wideBound_polyT : PolyT (fun n => 2 * factoringBracketBudget (factoringLog n)) := by
  apply (PolyT.mul narrowBound_polyT factoringInputWidth_polyT).congr
  intro n
  simp only [factoringNarrowBound, factoringBracketBudget, Nat.mul_assoc]

attribute [local irreducible] searchCandidateDivisor factoringPrimeWindow coefficientBoxFromCaps boundedPresieve

theorem paddedFactoringDivisor_polyT (threshold k : Nat)
    (evaluate : List Unit → Nat → Nat → Perturbation → Option CandidateAnswer)
    (heval : PolyT (fun p : List Unit × Nat × Nat × Perturbation => evaluate p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    PolyT (fun p : List Unit × Nat => paddedFactoringDivisor threshold k evaluate p.1 p.2) := by
  let P := List Unit × Nat
  have hfuel : PolyT (fun p : P => p.1) := PolyT.fst PolyT.id'
  have hn : PolyT (fun p : P => p.2) := PolyT.snd PolyT.id'
  have hprefix {f : Nat → Nat} (hf : PolyT f) : PolyT (fun p : P => p.1.take (f p.2)) :=
    PolyT.take (PolyT.comp (f := f) (g := fun p : P => p.2) hf hn) hfuel
  have htarget : PolyT (fun p : P => paddedTargets p.1 (factoringLog p.2)) := by
    have hlow : PolyT (fun p : P => 2 ^ (factoringTargetBits (factoringLog p.2) - 1)) :=
      PolyT.comp (f := fun n : Nat => 2 ^ (factoringTargetBits (factoringLog n) - 1))
        (g := fun p : P => p.2) lowerTarget_polyT hn
    have hslots : PolyT (fun p : P => p.1.take (factoringTargetBound (factoringLog p.2))) :=
      hprefix (f := fun n => factoringTargetBound (factoringLog n)) factoringTargetBound_polyT
    have hinput : PolyT (fun p : P => (2 ^ (factoringTargetBits (factoringLog p.2) - 1),
        p.1.take (factoringTargetBound (factoringLog p.2)))) := PolyT.prodMk hlow hslots
    exact PolyT.comp (f := fun x : Nat × List Unit => factoringPrimeWindow x.1 x.2.length)
      (g := fun p : P => (2 ^ (factoringTargetBits (factoringLog p.2) - 1),
        p.1.take (factoringTargetBound (factoringLog p.2)))) factoringPrimeWindow_polyT hinput
  have hbox : PolyT (fun p : P => paddedBox p.1 (factoringLog p.2)) := by
    have wide : PolyT (fun p : P => p.1.take (2 * factoringBracketBudget (factoringLog p.2))) :=
      hprefix (f := fun n => 2 * factoringBracketBudget (factoringLog n)) wideBound_polyT
    have narrow : PolyT (fun p : P => p.1.take (factoringNarrowBound (factoringLog p.2))) :=
      hprefix (f := fun n => factoringNarrowBound (factoringLog n)) narrowBound_polyT
    have input : PolyT (fun p : P => (p.1.take (2 * factoringBracketBudget (factoringLog p.2)),
        p.1.take (factoringNarrowBound (factoringLog p.2)))) := PolyT.prodMk wide narrow
    exact PolyT.comp (f := coefficientBoxFromCaps)
      (g := fun p : P => (p.1.take (2 * factoringBracketBudget (factoringLog p.2)),
        p.1.take (factoringNarrowBound (factoringLog p.2)))) coefficientBoxFromCaps_polyT input
  have hindex : PolyT (fun p : P => p.1.take (factoringIndexCount (factoringLog p.2))) :=
    hprefix (f := fun n => factoringIndexCount (factoringLog n)) indexCount_polyT
  have hbases : PolyT (fun p : P => factoringBases k p.2) :=
    PolyT.comp (f := factoringBases k) (g := fun p : P => p.2) (factoringBases_polyT k) hn
  have hpre : PolyT (fun p : P => paddedPresieve p.1 p.2) := by
    have root : PolyT (fun p : P => factoringRootBase p.2) :=
      PolyT.comp (f := factoringRootBase) (g := fun p : P => p.2) factoringRootBase_polyT hn
    have width : PolyT (fun p : P => p.1.take (factoringWidth (factoringLog p.2))) :=
      hprefix (f := fun n => factoringWidth (factoringLog n)) factoringInputWidth_polyT
    have input : PolyT (fun p : P => (p.2, factoringRootBase p.2,
        p.1.take (factoringIndexCount (factoringLog p.2)), p.1.take (factoringWidth (factoringLog p.2)))) :=
      PolyT.prodMk hn (PolyT.prodMk root (PolyT.prodMk hindex width))
    exact PolyT.comp (f := fun p : Nat × Nat × List Unit × List Unit =>
      boundedPresieve p.1 p.2.1 p.2.2.1.length p.2.2.2.length)
      (g := fun p : P => (p.2, factoringRootBase p.2, p.1.take (factoringIndexCount (factoringLog p.2)),
        p.1.take (factoringWidth (factoringLog p.2)))) boundedPresieve_polyT input
  have hsearch : PolyT (fun p : P => paddedSearch p.1 p.2 (evaluate p.1 p.2) (factoringBases k p.2)) := by
    have input : PolyT (fun p : P => (p.1, p.2, paddedTargets p.1 (factoringLog p.2),
        paddedBox p.1 (factoringLog p.2), p.1.take (factoringIndexCount (factoringLog p.2)), factoringBases k p.2)) :=
      PolyT.prodMk hfuel (PolyT.prodMk hn (PolyT.prodMk htarget (PolyT.prodMk hbox (PolyT.prodMk hindex hbases))))
    change PolyT (fun p : P => searchCandidateDivisor p.2 (evaluate p.1 p.2)
      (paddedTargets p.1 (factoringLog p.2)) (paddedBox p.1 (factoringLog p.2))
      (p.1.take (factoringIndexCount (factoringLog p.2))) (factoringBases k p.2))
    exact PolyT.comp (f := fun p : List Unit × Nat × List Nat × List Perturbation × List Unit × List Nat =>
      searchCandidateDivisor p.2.1 (evaluate p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (g := fun p : P => (p.1, p.2, paddedTargets p.1 (factoringLog p.2),
        paddedBox p.1 (factoringLog p.2), p.1.take (factoringIndexCount (factoringLog p.2)), factoringBases k p.2))
      (searchCandidateDivisor_polyT evaluate heval) input
  have hcontinue := PolyT.optionElim (f := fun (_ : P) d => some d) hpre hsearch
    (PolyT.some' (PolyT.snd PolyT.id'))
  have hprime : PolyT (fun p : P => checkPrimeAfterPower p.2 (factoringBases k p.2)) :=
    PolyT.comp (f := fun p : Nat × List Nat => checkPrimeAfterPower p.1 p.2)
      (g := fun p : P => (p.2, factoringBases k p.2)) checkPrimeAfterPower_polyT (PolyT.prodMk hn hbases)
  have hafter := PolyT.cond' hprime (PolyT.const (none : Option Nat)) hcontinue
  have hstep := PolyT.optionElim (f := fun (_ : P) d => some d)
    (PolyT.comp perfectPowerDivisor_polyT hn) hafter
    (PolyT.some' (PolyT.snd PolyT.id'))
  apply withTrialFallback_polyT threshold (fun fuel m =>
    (perfectPowerDivisor m).orElse (fun _ =>
      if checkPrimeAfterPower m (factoringBases k m) then none
      else (paddedPresieve fuel m).orElse (fun _ => paddedSearch fuel m (evaluate fuel m) (factoringBases k m))))
  apply hstep.congr
  intro p
  cases perfectPowerDivisor p.2 with
  | some d => rfl
  | none =>
    cases hp : checkPrimeAfterPower p.2 (factoringBases k p.2) with
    | false => cases paddedPresieve p.1 p.2 <;> simp [hp]
    | true => simp [hp]

/-- The polynomial-time candidate evaluator supplies only the inner work.
The outer search, recursion, and construction of the budget are handled here. -/
theorem twoThirds_of_paddedCandidates (A threshold k : Nat) (hA : 480000 ≤ A)
    (evaluate : List Unit → Nat → Nat → Perturbation → Option CandidateAnswer)
    (recover : Nat → Nat → List Int × List Int → Option CandidateAnswer)
    (heval : PolyT (fun p : List Unit × Nat × Nat × Perturbation => evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hadequate : ∀ n m : Nat, 2 ≤ m → m ≤ n →
      ∀ a ∈ factoringTargetPrimes (factoringLog m), ∀ p ∈ factoringCoefficientBox (factoringLog m),
        evaluate (List.replicate (2 ^ factoringBudgetExponent A n.size) ()) m a p =
          evaluateFactoringCandidate m (recover m) a p)
    (hdivisor : ∀ n : Nat, 2 ≤ n →
      (scheduledFactoringDivisor threshold k recover n).elim n.Prime (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n)) :
    TwoThirdsBound := by
  apply twoThirds_of_paddedDivisor A (paddedFactoringDivisor threshold k evaluate)
    (paddedFactoringDivisor_polyT threshold k evaluate heval)
  intro n m hm hmn
  let fuel := List.replicate (2 ^ factoringBudgetExponent A n.size) ()
  have hbudget : OuterFactoringBudget (factoringLog m) fuel.length := by
    simpa only [fuel, List.length_replicate] using outerFactoringBudget_on_cofactors hA hm hmn
  change (paddedFactoringDivisor threshold k evaluate fuel m).elim m.Prime
    (fun d => 2 ≤ d ∧ d < m ∧ d ∣ m)
  rw [paddedFactoringDivisor_eq_scheduled threshold k evaluate recover fuel m hbudget (hadequate n m hm hmn)]
  exact hdivisor m hm

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

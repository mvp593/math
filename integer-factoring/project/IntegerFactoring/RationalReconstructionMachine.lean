/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RationalReconstruction
import IntegerFactoring.LcmMachine
import ToTuring.Lib.List1b
import ToTuring.Lib.Int

namespace IntegerFactoring

open Groundwork

private abbrev TraceInput := Nat × Nat × List Bool
private abbrev TraceState := ConvergentState × List (Nat × Nat)

private theorem convergentStep_polyT : PolyT convergentStep := by
  have input := PolyT.id' (α := ConvergentState)
  have remainder := PolyT.fst input
  have previous := PolyT.fst (PolyT.snd input)
  have current := PolyT.snd (PolyT.snd input)
  have divisor := PolyT.snd remainder
  have quotient := PolyT.div (PolyT.fst remainder) divisor
  have advance := PolyT.prodMk (PolyT.comp euclidStep_polyT remainder) (PolyT.prodMk current
    (PolyT.prodMk (PolyT.add (PolyT.mul quotient (PolyT.fst current)) (PolyT.fst previous))
      (PolyT.add (PolyT.mul quotient (PolyT.snd current)) (PolyT.snd previous))))
  exact PolyT.ite' (PolyT.decide_eq divisor (PolyT.const 0)) input advance

private theorem convergentTraceStep_polyT : PolyT convergentTraceStep := by
  have input := PolyT.id' (α := TraceState)
  have state := PolyT.fst input
  have seen := PolyT.snd input
  have next := PolyT.comp convergentStep_polyT state
  have finished := PolyT.decide_eq (PolyT.snd (PolyT.fst state)) (PolyT.const 0)
  exact PolyT.prodMk next
    (PolyT.ite' finished seen (PolyT.cons' (PolyT.snd (PolyT.snd next)) seen))

private theorem len_pair_list_bound (xs : List (Nat × Nat)) (B : Nat)
    (h : ∀ q ∈ xs, len q ≤ B) : len xs ≤ xs.length * (B + 2) + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons q qs ih =>
    have haq := h q (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem convergentPrefix_len (p : TraceInput) (k : Nat) :
    len (((p.2.2.take k).foldl (fun st _ => convergentTraceStep st)
      ((convergentInitial p.1 p.2.1, []) : TraceState))) ≤
      6 * len p + 32 + len p * (2 * len p + 4) := by
  let L := len p
  let out := convergentTrace (p.2.2.take k) (convergentInitial p.1 p.2.1)
  have hin : len p.1 ≤ L ∧ len p.2.1 ≤ L ∧ len p.2.2 ≤ L := by
    change len p.1 ≤ len p ∧ len p.2.1 ≤ len p ∧ len p.2.2 ≤ len p
    rw [show len p = len p.1 + (len p.2.1 + len p.2.2 + 2) + 2 by
      exact (len_pair p.1 p.2).trans (by rw [len_pair p.2.1 p.2.2])]
    omega
  let B := max 1 (max p.1 p.2.1)
  have ha : p.1 ≤ B := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hb : p.2.1 ≤ B := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hconst : 1 ≤ B := Nat.le_max_left _ _
  have lenMax : len (max p.1 p.2.1) ≤ L := by
    rcases Nat.le_total p.1 p.2.1 with h | h
    · simpa only [max_eq_right h] using hin.2.1
    · simpa only [max_eq_left h] using hin.1
  have lenB : len B ≤ L + 3 := by
    rcases Nat.le_total 1 (max p.1 p.2.1) with h | h
    · simpa only [B, max_eq_right h] using lenMax.trans (Nat.le_add_right _ _)
    · have hh := hin.1
      rw [len_nat] at hh
      rw [show B = 1 from max_eq_left h, len_nat, show Nat.size 1 = 1 by decide]
      omega
  have hi := convergentInitial_invariant p.1 p.2.1
  have hinit : convergentStateBound B (convergentInitial p.1 p.2.1) :=
    ⟨ha, hb, Nat.zero_le _, hconst, hconst, Nat.zero_le _⟩
  obtain ⟨hra, hrb, hpa, hpb, hca, hcb⟩ :=
    convergentTrace_state_bound (p.2.2.take k) _ ha hb hi hinit
  have hw (x : Nat) (hx : x ≤ B) := (len_nat_mono hx).trans lenB
  have hstate : len out.1 ≤ 6 * L + 28 := by
    change len ((out.1.1.1, out.1.1.2), (out.1.2.1.1, out.1.2.1.2), (out.1.2.2.1, out.1.2.2.2)) ≤ _
    simp only [len_pair]
    have ha' := hw out.1.1.1 hra
    have hb' := hw out.1.1.2 hrb
    have hp' := hw out.1.2.1.1 hpa
    have hq' := hw out.1.2.1.2 hpb
    have hc' := hw out.1.2.2.1 hca
    have hd' := hw out.1.2.2.2 hcb
    omega
  have hlen : out.2.reverse.length ≤ L := by
    rw [List.length_reverse]
    exact (convergentTrace_length _ _).trans ((List.length_take_le' _ _).trans
      ((length_le_len _).trans hin.2.2))
  have helem (q : Nat × Nat) (hq : q ∈ out.2.reverse) : len q ≤ 2 * L + 2 := by
    obtain ⟨h₁, h₂⟩ := convergentTrace_entry_bounds (p.2.2.take k) _ hi (List.mem_reverse.mp hq)
    rw [show len q = len q.1 + len q.2 + 2 from len_pair q.1 q.2]
    have h₁' := (len_nat_mono h₁).trans hin.1
    have h₂' := (len_nat_mono h₂).trans hin.2.1
    omega
  have hlist := len_pair_list_bound out.2.reverse (2 * L + 2) helem
  rw [show 2 * L + 2 + 2 = 2 * L + 4 by omega] at hlist
  have hprod := Nat.mul_le_mul_right (2 * L + 4) hlen
  rw [convergentTrace_foldl, List.append_nil]
  change len (out.1, out.2.reverse) ≤ 6 * L + 32 + L * (2 * L + 4)
  rw [len_pair]
  omega

private theorem convergentTraceInitial_polyT :
    PolyT (fun p : TraceInput => (convergentTrace p.2.2 (convergentInitial p.1 p.2.1)).2) := by
  let seed : TraceInput → TraceState := fun p => (convergentInitial p.1 p.2.1, [])
  have hs : PolyT seed := by unfold seed convergentInitial; fun_prop
  have hstep := PolyT.comp convergentTraceStep_polyT
    (PolyT.fst (PolyT.snd (PolyT.id' (α := TraceInput × TraceState × Bool))))
  have hslots := PolyT.snd (PolyT.snd (PolyT.id' (α := TraceInput)))
  have hf := PolyT.foldl (l := fun p : TraceInput => p.2.2) (a := seed)
    (g := fun _ st _ => convergentTraceStep st) hslots hs hstep
    ⟨_, (((PB.const 6).mul PB.id').add (PB.const 32)).add
      (PB.id'.mul (((PB.const 2).mul PB.id').add (PB.const 4))), convergentPrefix_len⟩
  have hrev : PolyT (fun st : TraceState => st.2.reverse) := by fun_prop
  exact (PolyT.comp hrev hf).congr (fun p => by simp [seed, convergentTrace_foldl])

private abbrev CoordinateInput := Int × Nat × Nat × Nat × List Bool

private theorem reconstructCoordinate_polyT :
    PolyT (fun p : CoordinateInput => reconstructCoordinate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let trace (p : CoordinateInput) := (convergentTrace (twoConvergentSlots p.2.2.2.2)
    (convergentInitial p.1.natAbs p.2.1)).2
  let Q := CoordinateInput × ReconstructedFraction
  have input := PolyT.id' (α := CoordinateInput)
  have qinput := PolyT.id' (α := Q)
  have context := PolyT.fst qinput
  have hparams := PolyT.snd context
  have hden := PolyT.fst hparams
  have hmax := PolyT.fst (PolyT.snd hparams)
  have htol := PolyT.fst (PolyT.snd (PolyT.snd hparams))
  have fraction := PolyT.snd qinput
  have numer := PolyT.fst fraction
  have denom := PolyT.snd fraction
  have hslots : PolyT twoConvergentSlots := by
    exact (show PolyT (fun xs : List Bool => xs.flatMap (fun _ => [false, false])) by fun_prop).congr
      (fun xs => (twoConvergentSlots_eq_flatMap xs).symm)
  have ht : PolyT trace := PolyT.comp
    (f := fun p : TraceInput => (convergentTrace p.2.2 (convergentInitial p.1 p.2.1)).2) convergentTraceInitial_polyT
    (PolyT.prodMk (PolyT.natAbs (PolyT.fst input)) (PolyT.prodMk (PolyT.fst (PolyT.snd input))
      (PolyT.comp hslots (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd input)))))))
  have hs : PolyT (fun p : CoordinateInput => signedConvergents p.1 p.2.1 p.2.2.2.2) := by
    let U := CoordinateInput × (Nat × Nat)
    have args := PolyT.id' (α := U)
    have hn := PolyT.fst (PolyT.fst args)
    have hf := PolyT.snd args
    have ha := PolyT.natCast (PolyT.fst hf)
    have hsign := PolyT.ite' (PolyT.decide_ltZ hn (PolyT.const 0)) (PolyT.negZ ha) ha
    exact PolyT.map (f := fun (p : CoordinateInput) (r : Nat × Nat) =>
      ((if p.1 < 0 then -Int.ofNat r.1 else Int.ofNat r.1), r.2))
      (PolyT.prodMk hsign (PolyT.snd hf)) ht
  have error := PolyT.subZ (PolyT.mulZ (PolyT.fst context) (PolyT.natCast denom))
    (PolyT.mulZ numer (PolyT.natCast hden))
  have hp : PolyT (fun q : Q => decide (reconstructionPasses q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.2)) :=
    PolyT.decide_and (PolyT.decide_lt (PolyT.const 0) hden)
      (PolyT.decide_and (PolyT.decide_lt (PolyT.const 0) denom)
        (PolyT.decide_and (PolyT.decide_le denom hmax)
          (PolyT.decide_le (PolyT.mul (PolyT.natAbs error) htol) (PolyT.mul hden denom))))
  exact PolyT.head? (PolyT.filter hp hs)

private abbrev VectorInput := Int × List Int × Nat × Nat × List Bool

private theorem reconstructVector_polyT :
    PolyT (fun p : VectorInput => reconstructVector p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let opts (p : VectorInput) := p.2.1.map (fun n => reconstructCoordinate (signedScaleNumerator p.1 n)
    p.1.natAbs p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have args := PolyT.id' (α := VectorInput × Int)
  have vector := PolyT.fst args
  have scale := PolyT.fst vector
  have coefficient := PolyT.snd args
  have rest := PolyT.snd (PolyT.snd vector)
  have signed := PolyT.ite' (PolyT.decide_ltZ scale (PolyT.const 0)) (PolyT.negZ coefficient) coefficient
  have hstep := PolyT.comp reconstructCoordinate_polyT
    (PolyT.prodMk signed (PolyT.prodMk (PolyT.natAbs scale) rest))
  have ho : PolyT opts := PolyT.map (f := fun (p : VectorInput) n =>
    reconstructCoordinate (signedScaleNumerator p.1 n) p.1.natAbs p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    hstep (PolyT.fst (PolyT.snd (PolyT.id' (α := VectorInput))))
  have hguard := PolyT.all (f := fun (_ : VectorInput) value => value.isSome)
    (PolyT.optionIsSome (PolyT.snd PolyT.id')) ho
  have hvalues := PolyT.filterMap (f := fun _ entry => entry) (PolyT.snd PolyT.id') ho
  have hc := PolyT.ite' (PolyT.decide_eq_true hguard) (PolyT.some' hvalues) (PolyT.const none)
  exact hc.congr (fun p => (mapM_option_eq_checked_map _ _).symm)

private def denominatorFoldInput (xs : List ReconstructedFraction) : Nat × List Nat :=
  (1, (xs.map Prod.snd).reverse)

private theorem denominatorFoldInput_polyT : PolyT denominatorFoldInput :=
  PolyT.prodMk (PolyT.const 1) (PolyT.reverse (PolyT.map
    (f := fun (_ : List ReconstructedFraction) (q : ReconstructedFraction) => q.2)
    (PolyT.snd (PolyT.snd PolyT.id')) PolyT.id'))

private theorem denominatorFoldInput_spec (xs : List ReconstructedFraction) :
    foldLcm (denominatorFoldInput xs).1 (denominatorFoldInput xs).2 = commonDenominator xs := by
  simp only [denominatorFoldInput, foldLcm, List.foldl_reverse, List.foldr_map, commonDenominator]
  exact congrArg (fun f => xs.foldr f 1) (funext fun r => funext fun d => Nat.lcm_comm d r.2)

set_option maxHeartbeats 800000 in
private theorem commonDenominator_polyT : PolyT commonDenominator :=
  (PolyT.comp (f := fun p : Nat × List Nat => foldLcm p.1 p.2)
    foldLcm_polyT denominatorFoldInput_polyT).congr denominatorFoldInput_spec

/-- Compile the actual continued-fraction reconstruction routine with a
unary round schedule and a binary denominator LCM. -/
theorem reconstructedExponent_polyT :
    PolyT (fun p : VectorInput => reconstructedExponent p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hden : PolyT (fun p : VectorInput × List ReconstructedFraction => commonDenominator p.2) :=
    PolyT.comp commonDenominator_polyT (PolyT.snd PolyT.id')
  exact PolyT.optionMap (f := fun _ => commonDenominator) hden reconstructVector_polyT

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactoringParameters
import IntegerFactoring.FactoringScheduleMachine
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace IntegerFactoring

open Groundwork

theorem trialPrimeOn_polyT :
    PolyT (fun p : Nat × List Nat => trialPrimeOn p.1 p.2) := by
  let P := Nat × List Nat
  have tick := PolyT.id' (α := P × Nat)
  have number := PolyT.fst (PolyT.fst tick)
  have divisor := PolyT.snd tick
  have hd := PolyT.decide_lt divisor (PolyT.const 2)
  have hn := PolyT.decide_le number divisor
  have hr := PolyT.decide_ne (PolyT.mod number divisor) (PolyT.const 0)
  have input := PolyT.id' (α := P)
  exact PolyT.and' (PolyT.decide_le (PolyT.const 2) (PolyT.fst input))
    (PolyT.all (f := fun (p : P) d => decide (d < 2 ∨ p.1 ≤ d ∨ p.1 % d ≠ 0))
      (PolyT.decide_or hd (PolyT.decide_or hn hr)) (PolyT.snd input))

/-- The unary upper bound pays for both the candidate and divisor scans. -/
theorem factoringPrimesThrough_polyT :
    PolyT (fun slots : List Unit => factoringPrimesThrough slots.length) := by
  let values (slots : List Unit) := List.range (slots.length + 1)
  have hv : PolyT values := PolyT.range ((Unary.of_length PolyT.id').add (Unary.const 1))
  have input := PolyT.id' (α := List Unit × Nat)
  have hp : PolyT (fun q : List Unit × Nat => trialPrimeOn q.2 (values q.1)) :=
    PolyT.comp trialPrimeOn_polyT (PolyT.prodMk (PolyT.snd input) (PolyT.comp hv (PolyT.fst input)))
  exact PolyT.filter (f := fun slots n => trialPrimeOn n (values slots)) hp hv

theorem factoringPrimeWindow_polyT :
    PolyT (fun p : Nat × List Unit => factoringPrimeWindow p.1 p.2.length) := by
  have hv : PolyT (fun p : Nat × List Unit => factoringPrimesThrough p.2.length) :=
    PolyT.comp (f := fun slots : List Unit => factoringPrimesThrough slots.length) factoringPrimesThrough_polyT
      (PolyT.snd (PolyT.id' (α := Nat × List Unit)))
  have tick := PolyT.id' (α := (Nat × List Unit) × Nat)
  exact PolyT.filter (f := fun (p : Nat × List Unit) q => decide (p.1 < q))
    (PolyT.decide_lt (PolyT.fst (PolyT.fst tick)) (PolyT.snd tick)) hv

theorem factoringInputTargetBits_unary : Unary (fun n => factoringTargetBits (factoringLog n)) :=
  (Unary.const 1000).mul factoringInputHeight_unary

theorem factoringTargetBound_polyT : PolyT (fun n => factoringTargetBound (factoringLog n)) :=
  PolyT.two_pow factoringInputTargetBits_unary

private theorem natListProd_polyT : PolyT (fun xs : List Nat => xs.prod) := by
  have hf : PolyT (fun xs : List Nat => xs.foldl (· * ·) 1) := by
    refine PolyT.foldl (l := id) (a := fun _ => 1) (g := fun _ acc p => acc * p)
      PolyT.id' (PolyT.const 1) (by fun_prop) ?_
    refine ⟨fun b => 3 * (b * b) + 5, ((PB.const 3).mul (PB.id'.mul PB.id')).add (PB.const 5), ?_⟩
    intro xs k
    let L := len xs
    let pre := xs.take k
    have hcoeff (p : Nat) (hp : p ∈ pre) : p ≤ 2 ^ L := by
      have hl : len p ≤ L := len_le_of_mem (List.mem_of_mem_take hp)
      rw [len_nat] at hl
      exact (Nat.lt_size_self p).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlen : pre.length ≤ L := (List.length_take_le' _ _).trans (length_le_len xs)
    have hprod : pre.prod ≤ 2 ^ (L * L) := by
      calc
        _ ≤ (2 ^ L) ^ pre.length := List.prod_le_pow_length _ _ hcoeff
        _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_right (Nat.two_pow_pos _) hlen
        _ = _ := (Nat.pow_mul ..).symm
    have hs : pre.prod.size ≤ L * L + 1 :=
      Nat.size_le.mpr (hprod.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    change len (pre.foldl (· * ·) 1) ≤ 3 * (L * L) + 5
    rw [← List.prod_eq_foldl, len_nat]
    omega
  exact hf.congr fun _ => List.prod_eq_foldl.symm

theorem factoringPrimorial_polyT :
    PolyT (fun slots : List Unit => factoringPrimorial slots.length) :=
  (PolyT.comp natListProd_polyT factoringPrimesThrough_polyT).congr (fun _ => rfl)

/-- On a binary cofactor, the degree of the primorial scan is bounded by
the cofactor's bit length. -/
theorem factoringInputPrimorial_polyT :
    PolyT (fun n : Nat => factoringPrimorial (factoringDegree (factoringLog n))) := by
  have hw : PolyT (fun n : Nat => List.replicate (factoringDegree (factoringLog n)) ()) :=
    factoringInputDegree_unary
  exact (PolyT.comp factoringPrimorial_polyT hw).congr fun n => by simp

private theorem clogThree_polyT : PolyT (Nat.clog 3) := by
  let P := Nat × List Bool
  have input := PolyT.id' (α := P)
  have hstep : PolyT (fun q : P × (Nat × Nat) × Bool => ceilThirdStep q.2.1) := by
    unfold ceilThirdStep
    fun_prop
  have hf : PolyT (fun p : P => p.2.foldl (fun s _ => ceilThirdStep s) (p.1, 0)) := by
    refine PolyT.foldl (l := fun p : P => p.2) (a := fun p => (p.1, 0))
      (g := fun _ s _ => ceilThirdStep s) (PolyT.snd input)
      (PolyT.prodMk (PolyT.fst input) (PolyT.const 0)) hstep ?_
    refine ⟨fun L => 4 * L + 4, ((PB.const 4).mul PB.id').add (PB.const 4), ?_⟩
    intro p k
    let out := (p.2.take k).foldl (fun s _ => ceilThirdStep s) (p.1, 0)
    obtain ⟨hl, hr⟩ := ceilThirdFold_bounds (p.2.take k) (p.1, 0)
    change out.1 ≤ p.1 at hl
    change out.2 ≤ 0 + (p.2.take k).length at hr
    have hleft : len out.1 ≤ len p := (len_nat_mono hl).trans (by rw [len_pair]; omega)
    have hslots : (p.2.take k).length ≤ len p :=
      (List.length_take_le' _ _).trans ((length_le_len p.2).trans (by rw [len_pair]; omega))
    have hcount : out.2 ≤ len p := by omega
    have hsize : out.2.size ≤ len p :=
      Nat.size_le.mpr (Nat.lt_of_le_of_lt hcount Nat.lt_two_pow_self)
    change len out ≤ 4 * len p + 4
    rw [show len out = len out.1 + len out.2 + 2 from len_pair out.1 out.2, len_nat out.2]
    omega
  have harg : PolyT (fun n : Nat => (n, n.bits)) := PolyT.prodMk PolyT.id' (PolyT.bits PolyT.id')
  refine (PolyT.comp hf.snd harg).congr (fun n => ?_)
  have h := ceilThirdFold_count n.bits (n, 0)
  simpa only [Prod.fst, Prod.snd, Nat.zero_add, Nat.min_eq_right (clog_three_le_bitLength n)] using h

private theorem leadingPower_polyT : PolyT (fun q : Nat => (3 : Nat) ^ max 1 (Nat.clog 3 q)) := by
  have he : PolyT (fun q : Nat => max 1 (Nat.clog 3 q)) := by
    have h := clogThree_polyT
    fun_prop
  have hs : Unary (fun n : Nat => n.bits.length + 1) :=
    (Unary.of_length (PolyT.bits PolyT.id')).add (Unary.const 1)
  apply PolyT.pow_unary (PolyT.const 3)
  exact Unary.of_le hs he (fun q => by have := clog_three_le_bitLength q; omega)

private theorem factoringAmplitude_polyT : PolyT factoringAmplitude := by
  have hz := factoringLog_unary.poly
  have hguard : PolyT (fun n : Nat => factoringGuard (factoringLog n)) :=
    PolyT.two_pow ((Unary.const 100).mul factoringInputHeight_unary)
  have htargets : PolyT (fun n : Nat => factoringTargetBound (factoringLog n)) :=
    PolyT.two_pow ((Unary.const 1000).mul factoringInputHeight_unary)
  have hscale : Unary (fun n : Nat => factoringScale (factoringLog n)) :=
    factoringInputDegree_unary.mul factoringInputHeight_unary
  have hbox : PolyT (fun n : Nat => factoringBoxScale (factoringLog n)) :=
    PolyT.two_pow ((Unary.const 100000).mul hscale)
  have hwidth := factoringInputWidth_polyT
  have hprimorial := factoringInputPrimorial_polyT
  have hbase := factoringRootBase_polyT
  unfold factoringAmplitude factoringBracketBudget
  simp only [Nat.pow_two]
  fun_prop

theorem factoringLeadingCoefficient_polyT : PolyT factoringLeadingCoefficient := by
  let half (n : Nat) := factoringPrimorial (factoringDegree (factoringLog n)) / 2
  let quotient (n : Nat) := (factoringAmplitude n - 1) /
    (half n * (factoringWidth (factoringLog n)) ^ factoringDegree (factoringLog n)) + 1
  have hhalf : PolyT half := PolyT.div factoringInputPrimorial_polyT (PolyT.const 2)
  have hpower : PolyT (fun n : Nat => (factoringWidth (factoringLog n)) ^ factoringDegree (factoringLog n)) :=
    PolyT.pow_unary factoringInputWidth_polyT factoringInputDegree_unary
  have hquot : PolyT quotient := by
    exact PolyT.add (PolyT.div (PolyT.sub factoringAmplitude_polyT (PolyT.const 1))
      (PolyT.mul hhalf hpower)) (PolyT.const 1)
  exact (PolyT.mul hhalf (PolyT.comp leadingPower_polyT hquot)).congr (fun _ => rfl)

theorem factoringCandidateSlots_polyT :
    PolyT (fun p : Nat × Nat => factoringCandidateSlots p.1 p.2) := by
  let count (p : Nat × Nat) :=
    max (factoringLog p.1) (max (2 * factoringDegree (factoringLog p.1) + 1) (factoringLog p.2))
  have hb : Unary (fun p : Nat × Nat => factoringLog p.1) := factoringLog_unary.comp (by fun_prop)
  have hd : Unary (fun p : Nat × Nat => factoringDegree (factoringLog p.1)) :=
    factoringInputDegree_unary.comp (by fun_prop)
  have hsize : Unary (fun p : Nat × Nat => 2 * factoringDegree (factoringLog p.1) + 1) :=
    ((Unary.const 2).mul hd).add (Unary.const 1)
  have ht : Unary (fun p : Nat × Nat => factoringLog p.2) := factoringLog_unary.comp (by fun_prop)
  have hcount : PolyT count := by
    have h₁ := hb.poly
    have h₂ := hsize.poly
    have h₃ := ht.poly
    unfold count
    fun_prop
  exact boolSlots_polyT (Unary.of_le (hb.add (hsize.add ht)) hcount (by intro p; omega))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

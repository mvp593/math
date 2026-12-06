/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactoringSchedule
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

theorem boolSlots_polyT {α : Type} [Enc α] {f : α → Nat} (hf : Unary f) :
    PolyT (fun p => List.replicate (f p) true) :=
  (PolyT.map (f := fun _ (_ : Unit) => true) (PolyT.const true) hf).congr fun p => by simp

private abbrev RootSearchInput := Nat × List Unit × List Unit × Nat

private theorem floorRootPrefix_len (p : RootSearchInput) (k : Nat) :
    len ((p.2.2.1.take k).foldl (fun state _ => floorRootStep p.1 p.2.1.length state)
      (p.2.2.2, 2 ^ p.2.2.1.length)) ≤ 6 * len p + 18 := by
  let L := len p
  let seed := (p.2.2.2, (2 : Nat) ^ p.2.2.1.length)
  let state := (p.2.2.1.take k).foldl (fun state _ => floorRootStep p.1 p.2.1.length state) seed
  have hlen : len p.2.2.1 ≤ L ∧ len p.2.2.2 ≤ L := by
    obtain ⟨n, degree, slots, low⟩ := p
    simp only [L, Prod.fst, Prod.snd, len_pair]
    omega
  have hslots : p.2.2.1.length ≤ L := (length_le_len _).trans hlen.1
  have hlo : seed.1 ≤ 2 ^ L := by
    change p.2.2.2 ≤ 2 ^ L
    have h := hlen.2
    rw [len_nat] at h
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hstride : seed.2 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hslots
  have hseed : seed.1 + seed.2 ≤ 2 ^ (L + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add hlo hstride
  have hsum : state.1 + state.2 ≤ 2 ^ (L + 1) :=
    (floorRootStep_fold_bound p.1 p.2.1.length (p.2.2.1.take k) seed).trans hseed
  have hcap := hsum.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (show L + 1 < L + 2 by omega))
  have hleft : state.1.size ≤ L + 2 := Nat.size_le.mpr (by omega)
  have hright : state.2.size ≤ L + 2 := Nat.size_le.mpr (by omega)
  change len (state.1, state.2) ≤ 6 * L + 18
  rw [len_pair state.1 state.2, len_nat state.1, len_nat state.2]
  exact by omega

/-- The degree and the count of searched bits are supplied in unary.
The compared integer and the initial lower bound are binary. -/
theorem floorRootDigits_polyT :
    PolyT (fun p : RootSearchInput => floorRootDigits p.1 p.2.1.length p.2.2.1.length p.2.2.2) := by
  let seed (p : RootSearchInput) := (p.2.2.2, (2 : Nat) ^ p.2.2.1.length)
  let step (p : RootSearchInput) (state : Nat × Nat) (_ : Unit) := floorRootStep p.1 p.2.1.length state
  have hp : PolyT (fun p : RootSearchInput => (2 : Nat) ^ p.2.2.1.length) :=
    PolyT.two_pow (Unary.of_length (by fun_prop))
  have hseed : PolyT seed := by unfold seed; fun_prop
  have hstep : PolyT (fun q : RootSearchInput × (Nat × Nat) × Unit => step q.1 q.2.1 q.2.2) := by
    let Q := RootSearchInput × (Nat × Nat) × Unit
    have hq := PolyT.id' (α := Q)
    have hctx := PolyT.fst hq
    have hs := PolyT.fst (PolyT.snd hq)
    have hlo := PolyT.fst hs
    have hstride := PolyT.div (PolyT.snd hs) (PolyT.const 2)
    have hmid := PolyT.add hlo hstride
    have hpow := PolyT.pow_unary hmid (Unary.of_length (PolyT.fst (PolyT.snd hctx)))
    have htest := PolyT.decide_le hpow (PolyT.fst hctx)
    exact PolyT.prodMk (PolyT.ite' htest hmid hlo) hstride
  have hf := PolyT.foldl (l := fun p : RootSearchInput => p.2.2.1) (a := seed) (g := step)
    (by fun_prop) hseed hstep
    ⟨_, ((PB.const 6).mul PB.id').add (PB.const 18), floorRootPrefix_len⟩
  exact hf.fst.congr (fun p => congrArg Prod.fst
    (floorRootStep_fold_spec p.1 p.2.1.length p.2.2.1 p.2.2.2))

theorem factoringLog_unary : Unary factoringLog := by
  have hf : PolyT factoringLog := by
    unfold factoringLog
    exact PolyT.add (PolyT.log2' PolyT.id') (PolyT.const 1)
  have hs : Unary (fun n : Nat => n.bits.length + 1) :=
    (Unary.of_length (PolyT.bits PolyT.id')).add (Unary.const 1)
  apply Unary.of_le hs hf
  intro n
  rw [Nat.size_eq_bits_len]
  unfold factoringLog
  by_cases h : n = 0
  · subst n
    decide
  · have hn := (Nat.log2_lt h).mpr (Nat.lt_size_self n)
    omega

theorem factoringDegree_polyT : PolyT factoringDegree := by
  let arg (bits : Nat) : RootSearchInput :=
    (bits / factoringLog bits, [(), (), ()], List.replicate (factoringLog bits) (), 0)
  have hslots : PolyT (fun bits => List.replicate (factoringLog bits) ()) := factoringLog_unary
  have hlog := factoringLog_unary.poly
  have harg : PolyT arg := by unfold arg; fun_prop
  refine (PolyT.comp floorRootDigits_polyT harg).congr ?_
  intro bits
  simp [arg, factoringDegree]

theorem factoringInputDegree_unary : Unary (fun n : Nat => factoringDegree (factoringLog n)) :=
  Unary.of_le factoringLog_unary (PolyT.comp factoringDegree_polyT factoringLog_unary.poly)
    (fun n => factoringDegree_le_bits (factoringLog n))

theorem factoringRootBase_polyT : PolyT factoringRootBase := by
  let arg (n : Nat) : RootSearchInput :=
    (n - 1, List.replicate (factoringDegree (factoringLog n)) (), List.replicate (factoringLog n) (), 0)
  have hd : PolyT (fun n : Nat => List.replicate (factoringDegree (factoringLog n)) ()) :=
    factoringInputDegree_unary
  have hb : PolyT (fun n : Nat => List.replicate (factoringLog n) ()) := factoringLog_unary
  have harg : PolyT arg := by unfold arg; fun_prop
  refine (PolyT.add (PolyT.comp floorRootDigits_polyT harg) (PolyT.const 1)).congr ?_
  intro n
  simp [arg, factoringRootBase, factoringLog]

theorem factoringInputHeight_unary : Unary (fun n : Nat => factoringHeight (factoringLog n)) :=
  factoringInputDegree_unary.mul (factoringLog_unary.comp factoringLog_unary.poly)

theorem factoringInputScale_unary : Unary (fun n : Nat => factoringScale (factoringLog n)) :=
  factoringInputDegree_unary.mul factoringInputHeight_unary

theorem factoringInputBracketBits_unary : Unary (fun n : Nat => factoringBracketBits (factoringLog n)) :=
  (Unary.const 95).mul factoringInputHeight_unary

theorem factoringInputWidth_polyT : PolyT (fun n : Nat => factoringWidth (factoringLog n)) :=
  PolyT.two_pow ((Unary.const 10000).mul factoringInputHeight_unary)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

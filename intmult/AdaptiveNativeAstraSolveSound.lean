/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveTest
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Soundness and completeness of the monic-relation search

For a successful candidate, choose a root β in the algebraic closure.
The X-test implies β^q=β, so β is in the target finite field. The pair
tests give q distinct evaluations, whence the powers span the field.
Conversely a primitive element gives one successful coefficient tuple.
Only the *proof* uses the primitive element and the algebraic closure. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open Module Polynomial
set_option maxHeartbeats 1400000

noncomputable section
variable {p n : ℕ} {K : Type} [Field K]

def candidate (p n i : ℕ) : Header :=
  (Carry.born p,digits p n i,tally (p^n-2))

def tuples (p n : ℕ) (i : Fin (p^n)) := digits p n i.val

@[simp] theorem candidate_width (p n i : ℕ) : width (candidate p n i) = n := by
  simp [width,candidate,digits]

def Accepts (p n : ℕ) (d : Header) := test (d,List.ofFn (tuples p n),tally (p^n)) = true

/-- The coefficient-tuple relation always has a root over the algebraic closure. -/
private theorem closure_root (d : Header) (hn : 0 < width d) (K : Type) [Field K] :
    ∃ β : AlgebraicClosure K, read d β d.2.1 = β ^ width d := by
  let c (i : ℕ) := (value (d.2.1[i]?.getD []) : AlgebraicClosure K)
  let f : (AlgebraicClosure K)[X] := ∑ i ∈ Finset.range (width d), C (c i) * X ^ i
  have hf : f.natDegree < width d := by
    suffices f.natDegree ≤ width d - 1 by omega
    apply Polynomial.natDegree_sum_le_of_forall_le; intro i hi
    have h := Finset.mem_range.mp hi
    refine (natDegree_mul_le.trans ?_)
    rw [natDegree_C,natDegree_X_pow]; omega
  have hd : (X ^ width d - f).degree ≠ 0 := by
    have hh : f.natDegree < (X ^ width d : (AlgebraicClosure K)[X]).natDegree := by
      rw [natDegree_X_pow]; exact hf
    have ht := natDegree_sub_eq_left_of_natDegree_lt hh
    rw [natDegree_X_pow] at ht
    intro h; rw [natDegree, h] at ht; simp at ht; omega
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_root (X ^ width d - f) hd
  refine ⟨β,?_⟩
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero] at hβ
  symm; simpa [f,eval_finsetSum,c,read] using hβ

variable [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] [Finite K]

omit [Algebra (ZMod p) K] [CharP K p] [Finite K] in
private theorem candidate_valid {i : ℕ} {α : K} (hn : 0 < n) (hc : Nat.card K = p^n)
    (hr : read (candidate p n i) α (digits p n i) = α^n) : Valid (candidate p n i) p α := by
  have hp := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p^n := hp.trans (Nat.le_self_pow hn.ne' p)
  refine ⟨⟨(Fact.out : p.Prime).pos, Carry.birthValue p, by simpa using hn,?_⟩,?_⟩
  · rw [candidate_width]; exact hr
  · simp only [candidate,tally_length,hc]; omega

theorem accepted_root (K : Type) [Field K] [Finite K] [CharP K p] {i : ℕ}
    (hn : 0 < n) (hc : Nat.card K = p^n) (ht : Accepts p n (candidate p n i)) :
    ∃ α : K, Valid (candidate p n i) p α := by
  let d := candidate p n i
  have hd : 0 < width d := by simpa [d] using hn
  obtain ⟨β,hβ⟩ := closure_root d hd K
  have hp : Present d p β := ⟨(Fact.out : p.Prime).pos, Carry.birthValue p,hd,hβ⟩
  have hb := hp.root_test ht
  let ι := algebraMap K (AlgebraicClosure K)
  have hh : IsRoot ((X ^ Nat.card K - X : K[X]).map ι) β := by
    simp [IsRoot.def,hc,hb]
  have hne : (X ^ Nat.card K - X : K[X]) ≠ 0 := by
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  obtain ⟨α,he⟩ := (Polynomial.splits_X_pow_nat_card_sub_X (K := K)).mem_range_of_isRoot hne hh
  refine ⟨α,candidate_valid hn hc ?_⟩
  apply ι.injective
  rw [← he, show width d = n from candidate_width _ _ _] at hβ
  simpa only [d,read,map_sum,map_mul,map_natCast,map_pow,candidate] using hβ

omit [CharP K p] [Finite K] in
private theorem presentation_of_basis {d : Header} {α : K} (v : Valid d p α)
    (B : Basis (Fin n) (ZMod p) K) (hB : ∀ i, B i = α ^ i.val) (hd : width d = n) :
    ∃ P : Presentation p K, P.d = d := by
  subst n; exact ⟨⟨d,α,v,B,hB⟩,rfl⟩

/-- Every successful candidate supplies a power-basis interpretation. -/
theorem accepted_sound (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] [Finite K] {i : ℕ}
    (hn : 0 < n) (hc : Nat.card K = p^n) (hf : finrank (ZMod p) K = n)
    (ht : Accepts p n (candidate p n i)) : ∃ P : Presentation p K, P.d = candidate p n i := by
  let _ := Fintype.ofFinite K
  obtain ⟨α,v⟩ := accepted_root K hn hc ht
  let d := candidate p n i
  let b : Fin n → K := fun i => α ^ i.val
  have hall : Function.Surjective (read d α ∘ tuples p n) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨v.distinct_test _ ht,?_⟩).2
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]
  have hs : ⊤ ≤ Submodule.span (ZMod p) (Set.range b) := by
    intro y _; obtain ⟨k,rfl⟩ := hall y
    rw [Function.comp_apply,read,show width d = n from candidate_width _ _ _,← Fin.sum_univ_eq_sum_range]
    apply Submodule.sum_mem; intro t _
    have hmem := Submodule.subset_span (R := ZMod p) (s := Set.range b) (Set.mem_range_self t)
    have hm := Submodule.smul_mem (Submodule.span (ZMod p) (Set.range b))
      (value ((tuples p n k)[t.val]?.getD []) : ZMod p) hmem
    simpa only [Algebra.smul_def,map_natCast,b] using hm
  have hc' : Fintype.card (Fin n) = finrank (ZMod p) K := by rw [Fintype.card_fin,hf]
  let B := basisOfTopLeSpanOfCardEqFinrank b hs hc'
  exact presentation_of_basis v B (fun i => by simp [B,b]) (candidate_width _ _ _)

omit [CharP K p] [Finite K] in
private theorem basis_tuple (B : Basis (Fin n) (ZMod p) K) (x : K) :
    ∃ i : Fin (p^n), ∀ j : Fin n,
      (value ((digits p n i.val)[j.val]?.getD []) : ZMod p) = B.coord j x := by
  let f : Fin n → Fin p := fun j => ⟨(B.coord j x).val, ZMod.val_lt _⟩
  let i := finFunctionFinEquiv f
  refine ⟨i, fun j => ?_⟩
  have hj : j.val < (digits p n i.val).length := by simp [digits]
  have h : i.val / p^j.val % p = (B.coord j x).val := by
    change ((finFunctionFinEquiv.symm i) j).val = (f j).val
    rw [show i = finFunctionFinEquiv f from rfl,Equiv.symm_apply_apply]
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  simp [digits,Carry.birthValue,h]

/-- Existence of an accepted relation by enumerating the tuple which
represents the nth power of a primitive element. -/
theorem accepted_exists (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] [Finite K]
    (hn : 0 < n) (hc : Nat.card K = p^n) (hf : finrank (ZMod p) K = n) :
    ∃ i : Fin (p^n), Accepts p n (candidate p n i.val) := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p) K
  have hd : pb.dim = n := pb.finrank.symm.trans hf
  let B := pb.basis.reindex (finCongr hd)
  have hB : ∀ j, B j = pb.gen ^ j.val := by intro j; simp [B]
  obtain ⟨i,hi⟩ := basis_tuple B (pb.gen ^ n)
  let d := candidate p n i.val
  have hv : Valid d p pb.gen := by
    apply candidate_valid hn hc
    rw [read_eq_basis _ _ (candidate_width _ _ _) B hB]
    apply B.equivFun.injective; rw [B.equivFun.apply_symm_apply]
    exact funext hi
  obtain ⟨P,hP⟩ := presentation_of_basis hv B hB (candidate_width _ _ _)
  have hw : width P.d = n := hP ▸ candidate_width _ _ _
  have hi' : Function.Injective (read P.d P.α ∘ tuples p n) := by
    have h := P.point_injective (r := p^n) (by rw [hw])
    unfold Presentation.point at h
    rw [hw] at h; exact h
  refine ⟨i,?_⟩
  have htest := P.test_complete hc (tuples p n) hi'
  rw [hP] at htest; exact htest
end

#print axioms accepted_root
#print axioms accepted_sound
#print axioms accepted_exists
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

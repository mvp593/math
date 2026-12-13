/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveNodes

/-! # A bounded, field-independent modulus test

The candidate header specifies a monic relation `X^n = c(X)`. Verify
`X^q = X` by powering and compare each pair of distinct coefficient tuples
by checking the proposed inverse of their difference. Tests use only the
actual tape arithmetic. On every root of an accepted relation all these
tests therefore hold as identities. The time here is polynomial in `q`,
which for the native frame is at most `p * R`. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep
set_option maxHeartbeats 1500000

/-- Uniform conjunction (including the empty conjunction). -/
def every (l : List Bool) := l.foldl (fun b c => b && c) true

@[fun_prop] theorem every_poly : Poly every := by
  have f : Poly (fun p : Bool × Bool => p.1 && p.2) := (Easy.finite _).poly
  have h := Poly.fold_left f 1 0 (by
    intro s l _; simp only [pow_zero,one_mul]; exact le_of_eq (show size (_ : Bool) = 1 from rfl))
  exact (show Poly (fun l : List Bool => (l,true)) by fun_prop).compose h

theorem every_eq (l : List Bool) : every l = true ↔ ∀ b ∈ l, b = true := by
  have h (c : Bool) : l.foldl (fun b c => b && c) c = true ↔ c = true ∧ ∀ b ∈ l, b = true := by
    induction l generalizing c with
    | nil => simp
    | cons x l ih => simp [ih,and_assoc]
  simpa [every] using h true

@[simp] theorem every_tab {A : Type} (f : A × Tally → Bool) (a : A) (n : ℕ) :
    every (tab f (a,tally n)) = true ↔ ∀ i : Fin n, f (a,tally i.val) = true := by
  simp [every_eq]

def zeroBit (w : Word) := !(more (w,[]))
def zeroE (q : Header × E) := every ((clean q).map zeroBit)

@[fun_prop] theorem zeroBit_poly : Poly zeroBit :=
  ((easy_more (show Easy (fun w : Word => (w,([] : Word))) by fun_prop)).compose Iter.negate).poly
@[fun_prop] theorem zeroE_poly : Poly zeroE :=
  (clean_poly.compose (Poly.maps _ zeroBit_poly)).compose every_poly

theorem zeroBit_eq (w : Word) : zeroBit w = true ↔ value w = 0 := by
  simp [zeroBit,← Bool.not_eq_true,more_lt]

theorem zeroE_eq (d : Header) (x : E) : zeroE (d,x) = true ↔ ∀ w ∈ clean (d,x), value w = 0 := by
  simp [zeroE,every_eq,zeroBit_eq]

abbrev TestArgs := Header × Row × Tally

def same (q : Tally × Tally) := decide (q.1.length = q.2.length)
@[fun_prop] theorem same_poly : Poly same := Iter.linked.poly

def unitTest (q : TestArgs × Tally) : Bool :=
  let d := q.1.1
  let a := q.1.2.1
  let i := q.1.2.2
  let j := q.2
  let x := minusE (d,entry (a,i),entry (a,j))
  bif same (i,j) then true else zeroE (d,minusE (d,timesE (d,x,invE (d,x)),[[true]]))

def rowTest (q : TestArgs × Tally) : Bool :=
  every (tab unitTest ((q.1.1,q.1.2.1,q.2),q.1.2.2))

def xTest (q : Header × Tally) : Bool :=
  let x := shift (q.1,[[true]])
  zeroE (q.1,minusE (q.1,powE (q.1,x,q.2),x))

def test (q : TestArgs) : Bool :=
  bif xTest (q.1,q.2.2) then every (tab rowTest (q,q.2.2)) else false

@[fun_prop] theorem unitTest_poly : Poly unitTest := by unfold unitTest; dsimp only; fun_prop
@[fun_prop] theorem rowTest_poly : Poly rowTest :=
  ((show Poly (fun q : TestArgs × Tally => ((q.1.1,q.1.2.1,q.2),q.1.2.2)) by fun_prop).compose
    (tab_poly unitTest_poly)).compose every_poly
@[fun_prop] theorem xTest_poly : Poly xTest := by unfold xTest; dsimp only; fun_prop
@[fun_prop] theorem test_poly : Poly test :=
  Poly.choose ((show Poly (fun q : TestArgs => (q.1,q.2.2)) by fun_prop).compose xTest_poly)
    (((show Poly (fun q : TestArgs => (q,q.2.2)) by fun_prop).compose (tab_poly rowTest_poly)).compose
      every_poly) (Easy.const false).poly

theorem test_eq (d : Header) (a : Row) (q : ℕ) :
    test (d,a,tally q) = true ↔ xTest (d,tally q) = true ∧
      ∀ i j : Fin q, unitTest ((d,a,tally i.val),tally j.val) = true := by
  unfold test
  cases xTest (d,tally q) <;> simp only [ Bool.cond_true,Bool.cond_false,
    Bool.false_eq_true, true_and, false_and,every_tab,rowTest]

theorem unitTest_eq {q : ℕ} (d : Header) (a : Fin q → E) (i j : Fin q) :
    let x := minusE (d,a i,a j)
    unitTest ((d,List.ofFn a,tally i.val),tally j.val) = true ↔
      (i ≠ j → zeroE (d,minusE (d,timesE (d,x,invE (d,x)),[[true]])) = true) := by
  by_cases he : i = j
  · subst j; simp [unitTest,same]
  · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp [unitTest,same,hn,he]

noncomputable section
variable {K : Type} [Field K] {p : ℕ} [CharP K p]

namespace Present
variable {d : Header} {α : K} (h : Present d p α)
include h

theorem zeroE_read {x : E} (hx : zeroE (d,x) = true) : read d α x = 0 := by
  rw [← h.read_clean x,read]
  apply Finset.sum_eq_zero; intro i hi
  have ht : i < (clean (d,x)).length := by rw [clean_length]; exact Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem ht,Option.getD_some,
    (zeroE_eq d x).mp hx _ (List.getElem_mem ht),Nat.cast_zero,zero_mul]

theorem root_test {a : Row} {q : ℕ} (ht : test (d,a,tally q) = true) : α ^ q = α := by
  have hx := ((test_eq d a q).mp ht).1
  unfold xTest at hx
  have he := h.zeroE_read hx
  simp only [h.read_minus,h.read_pow,h.read_shift,h.read_one,one_mul,tally_length,sub_eq_zero] at he
  exact he

theorem distinct_test {q : ℕ} (a : Fin q → E) (ht : test (d,List.ofFn a,tally q) = true) :
    Function.Injective (read d α ∘ a) := by
  intro i j hij
  by_contra hn
  have hu := (unitTest_eq d a i j).mp (((test_eq _ _ _).mp ht).2 i j) hn
  have he := h.zeroE_read hu
  change read d α (a i) = read d α (a j) at hij
  simp only [h.read_minus,h.read_times,h.read_one,hij,sub_self,zero_mul,zero_sub,neg_eq_zero,
    one_ne_zero] at he
end Present

namespace Presentation
variable [Fact p.Prime] [Algebra (ZMod p) K] (P : Presentation p K)

theorem zeroE_complete {x : E} (hx : read P.d P.α x = 0) : zeroE (P.d,x) = true := by
  rw [zeroE_eq]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
  have hlt : i < width P.d := by rwa [clean_length] at hi
  have he := P.coord_read (clean (P.d,x)) ⟨i,hlt⟩
  rw [P.valid.read_clean,hx,map_zero] at he
  simp only [List.getElem?_eq_getElem hi,Option.getD_some] at he
  have hp : 0 < value P.d.1 := P.valid.modulus.symm ▸ P.valid.prime
  have hval := liveFieldStep_value (P.d.1,[true],zeros P.d,x) hp i hi
  have hv : value (clean (P.d,x))[i] < p := by
    refine lt_of_eq_of_lt hval ?_
    exact lt_of_lt_of_eq (Nat.mod_lt _ hp) P.valid.modulus
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hv] using congrArg ZMod.val he.symm

theorem test_complete [Finite K] {q : ℕ} (hc : Nat.card K = q) (a : Fin q → E)
    (ha : Function.Injective (read P.d P.α ∘ a)) : test (P.d,List.ofFn a,tally q) = true := by
  rw [test_eq]
  constructor
  · unfold xTest; apply P.zeroE_complete
    let _ := Fintype.ofFinite K
    rw [P.valid.read_minus,P.valid.read_pow,tally_length,← hc,Nat.card_eq_fintype_card,
      FiniteField.pow_card,sub_self]
  · intro i j; apply (unitTest_eq P.d a i j).mpr; intro hn
    let x := minusE (P.d,a i,a j)
    have hx : read P.d P.α x ≠ 0 := by
      unfold x; rw [P.valid.read_minus]; exact sub_ne_zero.mpr (fun e => hn (ha e))
    apply P.zeroE_complete
    rw [P.valid.read_minus,P.valid.read_times,P.valid.read_inv P.valid.card x hx,
      mul_inv_cancel₀ hx,P.valid.read_one,sub_self]
end Presentation
end

#print axioms test_poly
#print axioms Present.distinct_test
#print axioms Present.root_test
#print axioms Presentation.test_complete
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

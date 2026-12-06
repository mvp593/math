/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.List.Sort

/-! Soundness of sparse certificates. The checker only manipulates lists; its
correctness does not require its sorting order to have any algebraic meaning. -/
namespace Quartic.Sparse

variable {K A R : Type*} [CommRing A] [CommRing R]

/-- Interpret a term list using a coefficient homomorphism and a monomial evaluator. -/
def eval (f : A →+* R) (v : K → R) (ts : List (K × A)) : R :=
  (ts.map fun (k, a) => f a * v k).sum

@[simp] theorem eval_nil (f : A →+* R) (v : K → R) : eval f v [] = 0 := rfl

@[simp] theorem eval_cons (f : A →+* R) (v : K → R) (k : K) (a : A)
    (ts : List (K × A)) : eval f v ((k, a) :: ts) = f a * v k + eval f v ts := rfl

@[simp] theorem eval_append (f : A →+* R) (v : K → R) (s t : List (K × A)) :
    eval f v (s ++ t) = eval f v s + eval f v t := by
  simp [eval]

theorem eval_perm (f : A →+* R) (v : K → R) {s t : List (K × A)} (h : s.Perm t) :
    eval f v s = eval f v t := (h.map _).sum_eq

/-- Sparse distributive multiplication. `keyMul` can include monomial sorting. -/
def mul (keyMul : K → K → K) (s t : List (K × A)) : List (K × A) :=
  s.flatMap fun (k, a) => t.map fun (l, b) => (keyMul k l, a * b)

theorem eval_mul (f : A →+* R) (v : K → R) (keyMul : K → K → K)
    (hv : ∀ k l, v (keyMul k l) = v k * v l) (s t : List (K × A)) :
    eval f v (mul keyMul s t) = eval f v s * eval f v t := by
  have row (k : K) (a : A) :
      eval f v (t.map fun (l, b) => (keyMul k l, a * b)) = f a * v k * eval f v t := by
    induction t with
    | nil => simp
    | cons b t ih =>
      rcases b with ⟨l, b⟩
      simp only [List.map_cons, eval_cons, map_mul, hv, ih, mul_add]
      ac_rfl
  induction s with
  | nil => simp [mul]
  | cons a s ih =>
    rcases a with ⟨k, a⟩
    simpa only [mul, List.flatMap_cons, eval_append, row, eval_cons, add_mul] using
      congrArg (fun x => f a * v k * eval f v t + x) ih

section Collect
variable [DecidableEq K] [DecidableEq A]

/-- Insert a term into a list ordered by `le`, collecting identical keys.
Sound even when the input is not ordered. -/
def insert (le : K → K → Bool) (k : K) (a : A) : List (K × A) → List (K × A)
  | [] => if a = 0 then [] else [(k, a)]
  | (l, b) :: ts =>
    if k = l then
      if a + b = 0 then ts else (l, a + b) :: ts
    else if le k l then
      if a = 0 then (l, b) :: ts else (k, a) :: (l, b) :: ts
    else (l, b) :: insert le k a ts

theorem eval_insert (f : A →+* R) (v : K → R) (le : K → K → Bool)
    (k : K) (a : A) (ts : List (K × A)) :
    eval f v (insert le k a ts) = f a * v k + eval f v ts := by
  induction ts with
  | nil => by_cases h : a = 0 <;> simp [insert, h]
  | cons p ts ih =>
    rcases p with ⟨l, b⟩
    by_cases h : k = l
    · subst l
      by_cases h₀ : a + b = 0
      · simp only [insert, ite_true, h₀, eq_self, eval_cons]
        rw [← add_assoc, ← add_mul, ← map_add, h₀, map_zero, zero_mul, zero_add]
      · simp [insert, h₀, add_mul, add_assoc]
    · by_cases hle : le k l = true
      · by_cases h₀ : a = 0 <;> simp [insert, h, hle, h₀]
      · have he : le k l = false := Bool.eq_false_iff.mpr hle
        simp [insert, h, he, ih]
        ac_rfl

/-- A simple kernel-reducible normalizer for small sparse expressions. -/
def collect (le : K → K → Bool) : List (K × A) → List (K × A)
  | [] => []
  | (k, a) :: ts => insert le k a (collect le ts)

@[simp] theorem eval_collect (f : A →+* R) (v : K → R) (le : K → K → Bool)
    (ts : List (K × A)) : eval f v (collect le ts) = eval f v ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => rcases p with ⟨k, a⟩; simp [collect, eval_insert, ih]

private theorem eval_split (f : A →+* R) (v : K → R) (p : K → Bool) (s : List (K × A)) :
    eval f v s = eval f v (s.filter fun t => p t.1) + eval f v (s.filter fun t => !p t.1) := by
  induction s with
  | nil => simp
  | cons t s ih =>
    rcases t with ⟨k, a⟩
    cases h : p k <;> simp [h, ih] <;> ac_rfl

/-- Compare by splitting into buckets first, then collecting within a bucket.
The hash only affects the size of the computations, not soundness. -/
def check (le : K → K → Bool) (hash : K → Nat) : Nat → List (K × A) → List (K × A) → Bool
  | 0, s, t => decide (collect le s = collect le t)
  | n+1, s, t =>
    let p := fun (a : K × A) => (hash a.1).testBit n
    check le hash n (s.filter p) (t.filter p) &&
      check le hash n (s.filter fun a => !p a) (t.filter fun a => !p a)

theorem eval_eq_of_check (f : A →+* R) (v : K → R) (le : K → K → Bool) (hash : K → Nat)
    (n : Nat) (s t : List (K × A)) (h : check le hash n s t = true) : eval f v s = eval f v t := by
  induction n generalizing s t with
  | zero =>
    have hc : collect le s = collect le t := of_decide_eq_true h
    simpa using congrArg (eval f v) hc
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rw [eval_split f v (fun k => (hash k).testBit n) s,
      eval_split f v (fun k => (hash k).testBit n) t,
      ih _ _ h.1, ih _ _ h.2]

end Collect
end Quartic.Sparse
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

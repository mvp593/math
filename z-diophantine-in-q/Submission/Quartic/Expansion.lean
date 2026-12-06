/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.Polynomial
import Quartic.Sparse

namespace Quartic
open MvPolynomial

abbrev Key (n : Nat) := List (Fin n) × Nat

private def insertVar {n : Nat} (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: insertVar i m

private theorem insertVar_perm {n : Nat} (i : Fin n) (m : List (Fin n)) :
    (insertVar i m).Perm (i :: m) := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    by_cases h : i ≤ j
    · simp [insertVar, h]
    · exact (by simpa [insertVar, h] using (List.Perm.cons j ih).trans (List.Perm.swap i j m))

def sortVars {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | i :: m => insertVar i (sortVars m)

@[simp] theorem sortVars_singleton {n : Nat} (i : Fin n) : sortVars [i] = [i] := rfl

theorem sortVars_perm {n : Nat} (m : List (Fin n)) : (sortVars m).Perm m := by
  induction m with
  | nil => rfl
  | cons i m ih => exact (insertVar_perm i _).trans (ih.cons i)

def keyMul {n : Nat} (a b : Key n) : Key n := (sortVars (a.1 ++ b.1), a.2 + b.2)

def keyLE {n : Nat} (a b : Key n) : Bool :=
  if a.2 == b.2 then decide (a.1 ≤ b.1) else a.2 < b.2

def keyHash {n : Nat} (a : Key n) : Nat := a.1.foldl (fun h i => 271 * h + i.val + 1) a.2

def squares {n : Nat} (rows : List (Raw n)) : Raw n :=
  rows.flatMap fun r => Sparse.mul keyMul r r

def profileTerms {n : Nat} (xs : List (Entry n)) : Raw n :=
  xs.flatMap fun (m, a, b, c) => [((m, 0), a), ((m, 1), b), ((m, 2), c)]

def keyEval {n : Nat} {R : Type*} [CommRing R] (c : R) (x : Fin n → R) (m : Key n) : R :=
  c ^ m.2 * (m.1.map x).prod

def tableEval {n : Nat} {R : Type*} [CommRing R] (c : R) (x : Fin n → R) (r : Raw n) : R :=
  Sparse.eval (Int.castRingHom R) (keyEval c x) r

private theorem exponent_prod {n : Nat} (m : List (Fin n)) (x : Fin n → ℚ) :
    (exponent m).prod (fun i e => x i ^ e) = (m.map x).prod := by
  induction m with
  | nil => simp [exponent]
  | cons a m ih =>
    have he : exponent (a :: m) = Finsupp.single a 1 + exponent m := by
      ext i
      simp [exponent, Finsupp.single_apply, List.count_cons] <;> omega
    rw [he, Finsupp.prod_add_index' (fun i => pow_zero (x i))
      (fun i b₁ b₂ => pow_add (x i) b₁ b₂),
      Finsupp.prod_single_index (by simp), ih]
    simp [List.prod_cons]

private theorem eval_fromProfiles (n : Nat) (c : Int) (xs : List (Entry n))
    (x : Fin n → ℚ) :
    (fromProfiles c xs).eval₂ (Int.castRingHom ℚ) x =
      tableEval (c : ℚ) x (profileTerms xs) := by
  induction xs with
  | nil => simp [fromProfiles, profileTerms, tableEval, Sparse.eval]
  | cons a xs ih =>
    rcases a with ⟨m, p⟩
    have hsingle : (monomial (exponent m) (p.value c)).eval₂
        (Int.castRingHom ℚ) x = tableEval (c : ℚ) x (profileTerms [(m, p)]) := by
      rw [MvPolynomial.eval₂_monomial, exponent_prod]
      simp [tableEval, profileTerms, Sparse.eval, keyEval, Profile.value]
      ring
    change (monomial (exponent m) (p.value c) + fromProfiles c xs).eval₂
        (Int.castRingHom ℚ) x = _
    rw [MvPolynomial.eval₂_add, ih]
    simp only [profileTerms, List.flatMap_cons, tableEval, Sparse.eval_append]
    rw [hsingle]
    simp [profileTerms, tableEval]

private theorem keyEval_mul {n : Nat} {R : Type*} [CommRing R] (c : R) (x : Fin n → R)
    (a b : Key n) : keyEval c x (keyMul a b) = keyEval c x a * keyEval c x b := by
  have hp := ((sortVars_perm (a.1 ++ b.1)).map x).prod_eq
  simp only [keyEval, keyMul, hp, pow_add, List.map_append, List.prod_append]
  ac_rfl

theorem tableEval_squares {n : Nat} {R : Type*} [CommRing R] (c : R) (x : Fin n → R)
    (rows : List (Raw n)) : tableEval c x (squares rows) = (rows.map fun r => tableEval c x r ^ 2).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [tableEval, squares, List.flatMap_cons, Sparse.eval_append,
      List.map_cons, List.sum_cons, pow_two] at ih ⊢
    rw [ih, Sparse.eval_mul _ _ _ (keyEval_mul c x)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem expansion_checked : Sparse.check keyLE keyHash 10 (squares v45Rows) v45Terms = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem profiles_checked : Sparse.check keyLE keyHash 10 (profileTerms v45Profiles) v45Terms = true := by
  decide +kernel

theorem tableEval_v45 {R : Type*} [CommRing R] (c : R) (x : Fin 257 → R) :
    tableEval c x (profileTerms v45Profiles) = (v45Rows.map fun r => tableEval c x r ^ 2).sum := by
  rw [← tableEval_squares]
  exact (Sparse.eval_eq_of_check _ _ _ _ _ _ _ profiles_checked).trans
    (Sparse.eval_eq_of_check _ _ _ _ _ _ _ expansion_checked).symm

theorem P_eval_eq_sum_squares (x : Fin 257 → ℚ) :
    P.eval₂ (Int.castRingHom ℚ) x =
      (v45Rows.map fun r => tableEval (parameter : ℚ) x r ^ 2).sum := by
  calc
    P.eval₂ (Int.castRingHom ℚ) x =
        tableEval (parameter : ℚ) x (profileTerms v45Profiles) := by
      change (fromProfiles parameter v45Profiles).eval₂ (Int.castRingHom ℚ) x = _
      exact eval_fromProfiles 257 parameter v45Profiles x
    _ = (v45Rows.map fun r => tableEval (parameter : ℚ) x r ^ 2).sum :=
      tableEval_v45 (parameter : ℚ) x

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

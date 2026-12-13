/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeSpecialization
import OAI.Computability.NearSquareRoot.InterchangeCompiledAtlas
import OAI.Computability.NearSquareRoot.InterchangeSupportCompile
import OAI.Computability.SpaceSimulation.Evaluation.Field

/-! A bounded, deterministic coefficient encoder for a *given* prime radix.
This isolates the finite data constructor used by the rectangle-atlas compiler:
there is no search over ROM codes or choice of a code for each rational. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace Interchange

open IntegerMultiplication.Port
open Interchange.Support
open NearSquareRoot.InterchangeStageLift

/-- Explicit empty-star/identity-diagonal witness for the identity matrix,
the base case of `factor_stars`. -/
theorem identity_star_factorization {I : Type} [DecidableEq I] [Fintype I] :
    ∃ (L R : List (List (Matrix.TransvectionStruct I ℚ))) (D : I → ℚ),
      (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧
      L.length + R.length ≤ 3 * Fintype.card I ∧
      (1 : Matrix I I ℚ) =
        (L.flatten.map Matrix.TransvectionStruct.toMatrix).prod * Matrix.diagonal D *
          (R.flatten.map Matrix.TransvectionStruct.toMatrix).prod ∧
      ∀ i, D i ≠ 0 := by
  refine ⟨[], [], fun _ => 1, by simp, by simp, by simp, ?_, by simp⟩
  simp

/-- Explicit list form of the forward and reverse rational matrix entries on
`Fin d`; unlike `Finset.toList`, this uses the canonical `List.finRange`. -/
def addressCoefficientList {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) : List ℚ :=
  ((List.finRange d).flatMap fun i =>
      (List.finRange d).map fun j => addressMatrix e i j) ++
    ((List.finRange d).flatMap fun i =>
      (List.finRange d).map fun j => addressMatrix e.symm i j)

theorem addressCoefficientList_spec {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) (q : ℚ) :
    q ∈ addressCoefficientList e ↔ q ∈ addressCoefficients e := by
  simp [addressCoefficientList, addressCoefficients, List.mem_flatMap, List.mem_finRange]

namespace Support.Word

/-- A duplicate-preserving traversal of the rational matrix coefficients
touched by a syntax tree. It avoids classical equality on `Piece` and keeps
all occurrences. -/
def coefficientList {J : Type} {rank : J → ℕ} : Word J rank → List ℚ
  | .idle => []
  | .atom a => addressCoefficientList a.change
  | .seq u v => coefficientList u ++ coefficientList v
  | .symm u => coefficientList u

end Support.Word

/-- The smallest dense syntax node, carrying an identity matrix on a chosen
active slot set. This is the identity factor used by the star decomposition. -/
def identityWord {J : Type} [DecidableEq J] (rank : J → ℕ) {d : ℕ}
    (slot : Fin d ↪ Spot J) : Support.Word J rank :=
  .atom (.dense slot (LinearEquiv.refl ℚ (Fin d → ℚ)))

theorem identityWord_address {J : Type} [DecidableEq J] (rank : J → ℕ) {d : ℕ}
    (slot : Fin d ↪ Spot J) :
    (identityWord rank slot).address = LinearEquiv.refl ℚ (Duplex J ℚ) := by
  apply LinearEquiv.ext
  intro x
  change update slot id x = x
  exact update_id slot x

/-- The explicit coefficient stream attached to the identity word is exactly
the identity matrix's forward and reverse address coefficients. -/
theorem identityWord_coefficients {J : Type} [DecidableEq J] (rank : J → ℕ) {d : ℕ}
    (slot : Fin d ↪ Spot J) :
    Support.Word.coefficientList (identityWord rank slot) =
      addressCoefficientList (LinearEquiv.refl ℚ (Fin d → ℚ)) := rfl

/-- A full width-independent compiled run for the identity factor. The empty
instruction list fixes every selected field and every spectator. -/
theorem identityWord_runs {J : Type} [DecidableEq J] (rank : J → ℕ) (b : ℕ) {d : ℕ}
    (slot : Fin d ↪ Spot J) :
    Support.Runs (b := b) rank 0
      (fun f => LinearEquiv.refl (Tower b f) (Duplex J (Tower b f))) := by
  refine ⟨[], by simp, by simp, by simp⟩

/-- Exactly the finite matrix-coefficient catalog that `compile_frame` sends
through `compile_words`, specialized to its rectangle atlas. -/
noncomputable def frameCoefficientCatalog {L B : Type} {r : B → Rectangle L}
    {a m : ℕ} [DecidableEq L] [Fintype L] [Fintype B]
    (A : RectangleAtlas r a) : Finset ℚ :=
  (Finset.univ : Finset (RectangleAtlas.Chart r m)).biUnion fun c =>
    ((RectangleAtlas.Chart.word A c).atoms).biUnion fun piece =>
      addressCoefficients piece.change

/-- The direct signed numerator/denominator encoding.  Its runtime data are
just the sign and the two natural-number counts; proof arguments are erased. -/
def encodeRational (p : ℕ) (hp : Nat.Prime p) (x : ℚ)
    (hd : x.den < p) (hn : x.num.natAbs < p) : Pinpoint p := by
  by_cases hz : x.num = 0
  · exact none
  · exact some ⟨decide (x.num < 0),
      Nug.small hp x.num.natAbs (Int.natAbs_ne_zero.mpr hz) hn,
      Nug.small hp x.den x.den_ne_zero hd⟩

theorem encodeRational_token {p : ℕ} (hp : Nat.Prime p) (x : ℚ)
    (hd : x.den < p) (hn : x.num.natAbs < p) (j : ℕ) :
    Token x ((encodeRational p hp x hd hn).stamp j) := by
  by_cases hz : x.num = 0
  · have ex : x = 0 := by
      nth_rw 1 [← x.num_div_den]
      rw [hz, Int.cast_zero, zero_div]
    simp only [encodeRational, dif_pos hz, Pinpoint.stamp]
    change Token x (0 : Tower p j)
    rw [ex]
    exact Token.zero
  · let a := decide (x.num < 0)
    let u := Nug.small hp x.num.natAbs (Int.natAbs_ne_zero.mpr hz) hn
    let v := Nug.small hp x.den x.den_ne_zero hd
    simp only [encodeRational, dif_neg hz, Pinpoint.stamp]
    change Token x (Span.land j ⟨a,u,v⟩)
    refine ⟨↑x.den,x.num,?_,?_,?_⟩
    · simpa [v,Nug.small] using (v.own j).isUnit
    · change (↑(x.den:ℤ) : Tower p j) * (↑(Span.fold j ⟨a,u,v⟩) : Tower p j) = _
      let c : Tower p j := (Span.polarity p j a : (Tower p j)ˣ)
      have h0 : c * (u.count : Tower p j) = x.num := by
        dsimp only [a,c,Span.polarity,u,Nug.small]
        generalize ht : x.num = z
        cases z <;> simp
        simp [show ∀ k : ℕ, ¬(k : ℤ) < 0 from by simp]
      rw [Int.cast_natCast, ← (show (v.own j : Tower p j) = x.den from rfl), Span.fold]
      simp only [Units.val_mul]
      change _ * (c * (u.own j : Tower p j) * _) = _
      rw [mul_comm (v.own j : Tower p j), mul_assoc (c * _), Units.inv_mul, mul_one]
      exact h0
    · rw [Int.cast_natCast, mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den.symm

/-- A concrete integer threshold above the workspace floor and every stored
coefficient numerator and denominator. -/
def coefficientRadixFloor (W : ℕ) (coeff : Finset ℚ) : ℕ :=
  W + ∑ x ∈ coeff, (x.den + x.num.natAbs)

/-- Deterministic prime radix for the finite rational catalog. It reuses
`Fifths.Modulus.chosen`, a bounded `Scan.pick` over `rangeSize(floor)`; the
candidate range is explicit rather than a search through ROM strings. -/
def coefficientPrime (W : ℕ) (coeff : Finset ℚ) : Fifths.Modulus :=
  Fifths.Modulus.chosen (coefficientRadixFloor W coeff)

theorem coefficientPrime_spec (W : ℕ) (coeff : Finset ℚ) :
    coefficientRadixFloor W coeff < (coefficientPrime W coeff).n ∧
      (coefficientPrime W coeff).n < Fifths.Modulus.rangeSize
        (coefficientRadixFloor W coeff) := by
  constructor
  · have h := Fifths.Modulus.chosen_large (coefficientRadixFloor W coeff)
    simpa [coefficientPrime] using (Nat.lt_of_succ_lt h)
  · exact Fifths.Modulus.chosen_small (coefficientRadixFloor W coeff)

theorem coefficientRadixFloor_bounds {W p : ℕ} (coeff : Finset ℚ)
    (hfloor : coefficientRadixFloor W coeff < p) :
    ∀ x ∈ coeff, x.den < p ∧ x.num.natAbs < p := by
  intro x hx
  have hs : x.den + x.num.natAbs ≤ ∑ q ∈ coeff, (q.den + q.num.natAbs) :=
    Finset.single_le_sum (fun q _ => Nat.zero_le (q.den + q.num.natAbs)) hx
  constructor <;> unfold coefficientRadixFloor at hfloor <;> omega

/-- Given a radix above every numerator and denominator, this is the whole
finite coefficient table used by , with a default for values
outside the requested finite support. -/
 theorem encodeRational_none_iff {p : ℕ} (hp : Nat.Prime p) (x : ℚ)
    (hd : x.den < p) (hn : x.num.natAbs < p) :
    encodeRational p hp x hd hn = none ↔ x = 0 := by
  by_cases hz : x.num = 0
  · have ex : x = 0 := by
      nth_rw 1 [← x.num_div_den]
      rw [hz, Int.cast_zero, zero_div]
    simp [encodeRational, hz, ex]
  · have ex : x ≠ 0 := by
      intro hx
      subst x
      exact hz rfl
    simp [encodeRational, hz, ex]

/-- Sum-based selector floor for a duplicate-preserving coefficient stream. -/
def listCoefficientFloor (W : ℕ) (coeff : List ℚ) : ℕ :=
  W + (coeff.map fun q => q.den + q.num.natAbs).sum

private theorem list_term_le_sum {α : Type} (f : α → ℕ) (l : List α) (x : α)
    (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with h | h
    · subst a
      omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

theorem listCoefficientFloor_bounds {W p : ℕ} (coeff : List ℚ)
    (hfloor : listCoefficientFloor W coeff < p) :
    ∀ q ∈ coeff, q.den < p ∧ q.num.natAbs < p := by
  intro q hq
  have hsum := list_term_le_sum (fun x : ℚ => x.den + x.num.natAbs) coeff q hq
  constructor <;> unfold listCoefficientFloor at hfloor <;> omega

/-- Deterministic prime choice and coefficient table for a finite stream. The
prime scan examines only candidates below `rangeSize(listCoefficientFloor …)`. -/
def listCoefficientPrime (W : ℕ) (coeff : List ℚ) : Fifths.Modulus :=
  Fifths.Modulus.chosen (listCoefficientFloor W coeff)

theorem listCoefficientPrime_spec (W : ℕ) (coeff : List ℚ) :
    listCoefficientFloor W coeff < (listCoefficientPrime W coeff).n ∧
      (listCoefficientPrime W coeff).n < Fifths.Modulus.rangeSize
        (listCoefficientFloor W coeff) := by
  constructor
  · have h := Fifths.Modulus.chosen_large (listCoefficientFloor W coeff)
    simpa [listCoefficientPrime] using (Nat.lt_of_succ_lt h)
  · exact Fifths.Modulus.chosen_small (listCoefficientFloor W coeff)

def listCoefficientTable (W : ℕ) (coeff : List ℚ) :
    ℚ → Pinpoint (listCoefficientPrime W coeff).n := fun q =>
  if hq : q ∈ coeff then
    encodeRational (listCoefficientPrime W coeff).n
      (listCoefficientPrime W coeff).prime q
      ((listCoefficientFloor_bounds coeff
        (listCoefficientPrime_spec W coeff).1 q hq).1)
      ((listCoefficientFloor_bounds coeff
        (listCoefficientPrime_spec W coeff).1 q hq).2)
  else none

theorem listCoefficientTable_spec (W : ℕ) (coeff : List ℚ) :
    ∀ q ∈ coeff,
      (listCoefficientTable W coeff q = none ↔ q = 0) ∧
      ∀ j, Token q ((listCoefficientTable W coeff q).stamp j) := by
  intro q hq
  simp only [listCoefficientTable, dif_pos hq]
  constructor
  · exact encodeRational_none_iff _ _ _ _
  · intro j
    exact encodeRational_token _ _ _ _ _

/-- Deterministic finite code for every actual address coefficient in the
identity word, with its empty pivot run certified above. -/
theorem identityWord_code_spec {J : Type} [DecidableEq J] (rank : J → ℕ)
    (W : ℕ) {d : ℕ} (slot : Fin d ↪ Spot J) :
    ∀ q ∈ Support.Word.coefficientList (identityWord rank slot),
      (listCoefficientTable W
        (Support.Word.coefficientList (identityWord rank slot)) q = none ↔ q = 0) ∧
      ∀ j, Token q ((listCoefficientTable W
        (Support.Word.coefficientList (identityWord rank slot)) q).stamp j) := by
  exact listCoefficientTable_spec W (Support.Word.coefficientList (identityWord rank slot))

def encodeCoefficientTable (p : ℕ) (hp : Nat.Prime p) (coeff : Finset ℚ)
    (hd : ∀ x ∈ coeff, x.den < p) (hn : ∀ x ∈ coeff, x.num.natAbs < p) : ℚ → Pinpoint p :=
  fun x => if hx : x ∈ coeff then encodeRational p hp x (hd x hx) (hn x hx) else none

theorem encodeCoefficientTable_spec {p : ℕ} (hp : Nat.Prime p) (coeff : Finset ℚ)
    (hd : ∀ x ∈ coeff, x.den < p) (hn : ∀ x ∈ coeff, x.num.natAbs < p) :
    ∀ x ∈ coeff, (encodeCoefficientTable p hp coeff hd hn x = none ↔ x = 0) ∧
      ∀ j, Token x ((encodeCoefficientTable p hp coeff hd hn x).stamp j) := by
  intro x hx
  simp only [encodeCoefficientTable, dif_pos hx]
  constructor
  · constructor
    · intro h
      by_cases hz : x.num = 0
      · have ex : x = 0 := by
          nth_rw 1 [← x.num_div_den]
          rw [hz, Int.cast_zero, zero_div]
        exact ex
      · simp [encodeRational, hz] at h
    · intro hz
      subst x
      simp [encodeRational]
  · intro j
    exact encodeRational_token hp x (hd x hx) (hn x hx) j

/-- The deterministic finite coefficient table for a bounded finite catalog. -/
def coefficientTable (W : ℕ) (coeff : Finset ℚ) :
    ℚ → Pinpoint (coefficientPrime W coeff).n :=
  encodeCoefficientTable (coefficientPrime W coeff).n
    (coefficientPrime W coeff).prime coeff
    (fun x hx => (coefficientRadixFloor_bounds coeff
      (coefficientPrime_spec W coeff).1 x hx).1)
    (fun x hx => (coefficientRadixFloor_bounds coeff
      (coefficientPrime_spec W coeff).1 x hx).2)

theorem coefficientTable_spec (W : ℕ) (coeff : Finset ℚ) :
    ∀ x ∈ coeff,
      (coefficientTable W coeff x = none ↔ x = 0) ∧
      ∀ j, Token x ((coefficientTable W coeff x).stamp j) := by
  intro x hx
  exact encodeCoefficientTable_spec (coefficientPrime W coeff).prime coeff
    (fun q hq => (coefficientRadixFloor_bounds coeff
      (coefficientPrime_spec W coeff).1 q hq).1)
    (fun q hq => (coefficientRadixFloor_bounds coeff
      (coefficientPrime_spec W coeff).1 q hq).2) x hx

/-- The explicit bounded table for the finite catalog of a given atlas. The
catalog currently uses the upstream atlas enumeration, hence this wrapper is
noncomputable even though `coefficientTable` itself is executable. -/
noncomputable def frameCoefficientTable {L B : Type} {r : B → Rectangle L} {a m W : ℕ}
    [DecidableEq L] [Fintype L] [Fintype B] (A : RectangleAtlas r a) :
    ℚ → Pinpoint (coefficientPrime W (frameCoefficientCatalog (m := m) A)).n :=
  coefficientTable W (frameCoefficientCatalog (m := m) A)

theorem frameCoefficientTable_spec {L B : Type} {r : B → Rectangle L}
    {a m W : ℕ} [DecidableEq L] [Fintype L] [Fintype B]
    (A : RectangleAtlas r a) :
    ∀ x ∈ frameCoefficientCatalog (m := m) A,
      (frameCoefficientTable (m := m) (W := W) A x = none ↔ x = 0) ∧
      ∀ j, Token x ((frameCoefficientTable (m := m) (W := W) A x).stamp j) :=
  coefficientTable_spec W (frameCoefficientCatalog (m := m) A)


theorem boundedCoefficientTable_spec {W p : ℕ} (hp : Nat.Prime p)
    (coeff : Finset ℚ) (hfloor : coefficientRadixFloor W coeff < p) :
    ∀ x ∈ coeff,
      (encodeCoefficientTable p hp coeff
        (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).1)
        (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).2) x = none ↔ x = 0) ∧
      ∀ j, Token x ((encodeCoefficientTable p hp coeff
        (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).1)
        (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).2) x).stamp j) := by
  exact encodeCoefficientTable_spec hp coeff
    (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).1)
    (fun q hq => (coefficientRadixFloor_bounds coeff hfloor q hq).2)

end Interchange
end NearSquareRoot
end Computability
end OAI
#print axioms OAI.Computability.NearSquareRoot.Interchange.encodeRational
#print axioms OAI.Computability.NearSquareRoot.Interchange.encodeRational_token
#print axioms OAI.Computability.NearSquareRoot.Interchange.boundedCoefficientTable_spec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

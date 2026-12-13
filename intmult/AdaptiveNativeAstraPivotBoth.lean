/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRank

/-! Whole two-bank exchange as a conjugate of a list of individual
cross-field slot swaps. All spectator positions remain in place. -/
namespace AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1500000
variable {U R : Type} [DecidableEq U] [CommRing R]

abbrev Twin (U R : Type) := (U → R) × (U → R)

def swapAt (a : U) (x : Twin U R) : Twin U R :=
  (Function.update x.1 a (x.2 a),Function.update x.2 a (x.1 a))

inductive Both : (Twin U R → Twin U R) → ℕ → Prop
  | idle : Both id 0
  | left {f k} (h : Bank f k) : Both (Prod.map f id) k
  | right {f k} (h : Bank f k) : Both (Prod.map id f) k
  | across (a : U) : Both (swapAt a) 1
  | thenDo {g f k l} (a : Both g k) (b : Both f l) : Both (f ∘ g) (k+l)
  | weaken {f k l} (b : Both f k) (h : k ≤ l) : Both f l

namespace Both

theorem twice {f : (U → R) → (U → R)} {n : ℕ} (h : Bank f n) :
    Both (Prod.map f f) (n+n) := (left h).thenDo (right h)

open scoped Classical

def partialSwap (P : U → Prop) (x : Twin U R) : Twin U R :=
  (fun a => if P a then x.2 a else x.1 a,fun a => if P a then x.1 a else x.2 a)

private theorem doSet (s : Finset U) : Both (R := R) (partialSwap (· ∈ s)) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show partialSwap (R := R) (· ∈ (∅ : Finset U)) = id by ext <;> simp [partialSwap]]
    exact idle
  | @insert a s ha ih =>
    have he : partialSwap (R := R) (· ∈ insert a s) = swapAt a ∘ partialSwap (· ∈ s) := by
      apply funext; intro x; apply Prod.ext <;> funext b <;> by_cases e : b = a <;>
        simp [partialSwap,swapAt,e,ha]
    rw [he,Finset.card_insert_of_notMem ha]; exact ih.thenDo (across a)

variable [Fintype U]

theorem mask (P : U → Prop) : Both (R := R) (partialSwap P) (Fintype.card U) := by
  have he : (fun a => a ∈ Finset.univ.filter P) = P := by funext a; simp
  have hm := doSet (R := R) (Finset.univ.filter P)
  rw [he] at hm
  exact hm.weaken (Finset.card_le_univ _)
end Both
end
#print axioms Both.mask
#print axioms Both.twice
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

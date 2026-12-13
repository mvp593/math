/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBranch

/-! # Generic four-way stroke dispatch

`Pass.dispatch` (in `AdaptiveNativeStrokeBranch`, namespace
`AdaptiveTape.NativeAstraChart.Pass`) is a *two-way* dispatch: it combines
branch passes indexed by `I` and `J`, with arbitrary payload types `X, Y`,
a common incoming bank type `A` and a common outgoing type `B`, into a pass
indexed by `I ⊕ J` whose payload type is `X ⊕ Y`.

Here `Pass.dispatch` is applied **three times** in balanced grouping
`(1,2)` and `(3,4)`, then combined, to get a four-way dispatch
(`dispatch_four`) whose payload type is the nested balanced sum
`(X ⊕ Y) ⊕ (Z ⊕ T)` (avoiding a deep/right-nested sum typeclass chain).
All parameters (index types, payload types, bank/code/next functions,
budgets and the four branch passes) are arbitrary variables; no concrete
`m, p` or other parameter is hardcoded.

`dispatch_four_cover` then transports that single combined command to an
arbitrary index type `I`: four branch passes indexed by `J₁ … J₄` are given
through arbitrary maps `eₖ : Jₖ → I` (e.g. injections, or `Subtype.val` for
subtype-indexed branches, see `dispatch_four_subtype`), the branch payloads
agree with a global `code : I → (X ⊕ Y) ⊕ (Z ⊕ T)` and the common incoming
bank `bank : I → A` / outgoing bank `next : I → A` along each `eₖ`, and
every `i : I` lies in at least one of the four ranges of the `eₖ`
(a disjunction of four range-existence statements).  The conclusion is
`Pass E (fun i => (code i, bank i)) next`.  Injectivity of the `eₖ` is not
needed for the transport (only range cover and the code/bank/budget
compatibilities along each `eₖ` are used); that is recorded here rather
than hidden.

No downstream imports: only `AdaptiveNativeStrokeBranch` (hence
`AdaptiveNativeAstraChartPass`) is imported. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFour
open NativeSite.AstraMint
open AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication.Code
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {I X Y : Type} [Codec X] [Codec Y]
  {E E' : I → ℕ} {x x' : I → X} {y y' : I → Y}

/-- Transport a `Pass` along pointwise equalities of budget, input and
output families (same command, same constant). -/
theorem pass_congr (h : Pass E x y)
    (hE : ∀ i, E' i = E i) (hx : ∀ i, x' i = x i) (hy : ∀ i, y' i = y i) :
    Pass E' x' y' := by
  obtain ⟨c, C, hc⟩ := h
  refine ⟨c, C, fun i env r base hd => ?_⟩
  have hfit := hc i env r base hd
  simpa [hE i, hx i, hy i] using hfit

variable {J₁ J₂ J₃ J₄ Z T A : Type} [Codec Z] [Codec T] [Codec A]
  {E₁ : J₁ → ℕ} {E₂ : J₂ → ℕ} {E₃ : J₃ → ℕ} {E₄ : J₄ → ℕ}
  {x₁ : J₁ → X} {x₂ : J₂ → Y} {x₃ : J₃ → Z} {x₄ : J₄ → T}
  {b₁ : J₁ → A} {b₂ : J₂ → A} {b₃ : J₃ → A} {b₄ : J₄ → A}
  {u₁ : J₁ → A} {u₂ : J₂ → A} {u₃ : J₃ → A} {u₄ : J₄ → A}

/-- **Balanced four-way dispatch.**  From four branch passes with arbitrary
payload types `X, Y, Z, T`, a common incoming bank type `A` and a common
outgoing bank type `A`, obtain a pass indexed by
`(J₁ ⊕ J₂) ⊕ (J₃ ⊕ J₄)` with payload type `(X ⊕ Y) ⊕ (Z ⊕ T)`.
This is `Pass.dispatch` applied three times: `(1,2)`, `(3,4)`, then the
two pair results. -/
theorem dispatch_four
    (h₁ : Pass E₁ (fun j => (x₁ j, b₁ j)) u₁)
    (h₂ : Pass E₂ (fun j => (x₂ j, b₂ j)) u₂)
    (h₃ : Pass E₃ (fun j => (x₃ j, b₃ j)) u₃)
    (h₄ : Pass E₄ (fun j => (x₄ j, b₄ j)) u₄) :
    Pass (Sum.elim (Sum.elim E₁ E₂) (Sum.elim E₃ E₄))
      (fun s => (Sum.elim
          (Sum.elim (fun j => Sum.inl (Sum.inl (x₁ j)))
            (fun j => Sum.inl (Sum.inr (x₂ j))))
          (Sum.elim (fun j => Sum.inr (Sum.inl (x₃ j)))
            (fun j => Sum.inr (Sum.inr (x₄ j)))) s,
        Sum.elim (Sum.elim b₁ b₂) (Sum.elim b₃ b₄) s))
      (Sum.elim (Sum.elim u₁ u₂) (Sum.elim u₃ u₄)) := by
  refine pass_congr (Pass.dispatch (Pass.dispatch h₁ h₂) (Pass.dispatch h₃ h₄))
    (fun s => rfl) (fun s => ?_) (fun s => rfl)
  cases s with
  | inl s => cases s with
    | inl _ => rfl
    | inr _ => rfl
  | inr s => cases s with
    | inl _ => rfl
    | inr _ => rfl

variable {E₀ : I → ℕ} {code : I → (X ⊕ Y) ⊕ (Z ⊕ T)}
  {bank next : I → A}
  {e₁ : J₁ → I} {e₂ : J₂ → I} {e₃ : J₃ → I} {e₄ : J₄ → I}

/-- **Four-way dispatch transported to an arbitrary index `I`.**
Given four branch passes indexed via arbitrary maps `eₖ : Jₖ → I`
(injections in particular; injectivity itself is unused), branch
payloads agreeing with the global `code` along each `eₖ`, common incoming
bank `bank` and outgoing bank `next`, and cover of `I` by the disjunction
of the four ranges of the `eₖ`, conclude
`Pass E₀ (fun i => (code i, bank i)) next`.

Proof: the balanced four-way `dispatch_four` gives one command for the
sum index `(J₁ ⊕ J₂) ⊕ (J₃ ⊕ J₄)`; for each `i : I` the cover supplies a
sum-index witness in one of the four ranges, along which the budget,
`(code, bank)` input and `next` output of the combined pass reduce to
the required values at `i`. -/
theorem dispatch_four_cover
    (_he₁ : Function.Injective e₁) (_he₂ : Function.Injective e₂)
    (_he₃ : Function.Injective e₃) (_he₄ : Function.Injective e₄)
    (hcode₁ : ∀ j, code (e₁ j) = Sum.inl (Sum.inl (x₁ j)))
    (hcode₂ : ∀ j, code (e₂ j) = Sum.inl (Sum.inr (x₂ j)))
    (hcode₃ : ∀ j, code (e₃ j) = Sum.inr (Sum.inl (x₃ j)))
    (hcode₄ : ∀ j, code (e₄ j) = Sum.inr (Sum.inr (x₄ j)))
    (hcover : ∀ i, (∃ j, e₁ j = i) ∨ (∃ j, e₂ j = i) ∨
      (∃ j, e₃ j = i) ∨ (∃ j, e₄ j = i))
    (h₁ : Pass (E₀ ∘ e₁) (fun j => (x₁ j, bank (e₁ j))) (fun j => next (e₁ j)))
    (h₂ : Pass (E₀ ∘ e₂) (fun j => (x₂ j, bank (e₂ j))) (fun j => next (e₂ j)))
    (h₃ : Pass (E₀ ∘ e₃) (fun j => (x₃ j, bank (e₃ j))) (fun j => next (e₃ j)))
    (h₄ : Pass (E₀ ∘ e₄) (fun j => (x₄ j, bank (e₄ j))) (fun j => next (e₄ j))) :
    Pass E₀ (fun i => (code i, bank i)) next := by
  obtain ⟨c, C, hc⟩ :=
    dispatch_four (E₁ := E₀ ∘ e₁) (E₂ := E₀ ∘ e₂) (E₃ := E₀ ∘ e₃) (E₄ := E₀ ∘ e₄)
      (b₁ := fun j => bank (e₁ j)) (b₂ := fun j => bank (e₂ j))
      (b₃ := fun j => bank (e₃ j)) (b₄ := fun j => bank (e₄ j))
      (u₁ := fun j => next (e₁ j)) (u₂ := fun j => next (e₂ j))
      (u₃ := fun j => next (e₃ j)) (u₄ := fun j => next (e₄ j)) h₁ h₂ h₃ h₄
  refine ⟨c, C, fun i env r base hd => ?_⟩
  rcases hcover i with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    simpa [hcode₁ j] using hc (Sum.inl (Sum.inl j)) env r base hd
  · subst hj
    simpa [hcode₂ j] using hc (Sum.inl (Sum.inr j)) env r base hd
  · subst hj
    simpa [hcode₃ j] using hc (Sum.inr (Sum.inl j)) env r base hd
  · subst hj
    simpa [hcode₄ j] using hc (Sum.inr (Sum.inr j)) env r base hd

/-- Subtype-indexed form of `dispatch_four_cover`: the four branches are
indexed by subtypes `{i // Pₖ i}` (via `Subtype.val`), and `I` is covered
by the disjunction `P₁ i ∨ P₂ i ∨ P₃ i ∨ P₄ i`. -/
theorem dispatch_four_subtype {P₁ P₂ P₃ P₄ : I → Prop}
    {y₁ : {i // P₁ i} → X} {y₂ : {i // P₂ i} → Y}
    {y₃ : {i // P₃ i} → Z} {y₄ : {i // P₄ i} → T}
    (hcode₁ : ∀ j, code j.1 = Sum.inl (Sum.inl (y₁ j)))
    (hcode₂ : ∀ j, code j.1 = Sum.inl (Sum.inr (y₂ j)))
    (hcode₃ : ∀ j, code j.1 = Sum.inr (Sum.inl (y₃ j)))
    (hcode₄ : ∀ j, code j.1 = Sum.inr (Sum.inr (y₄ j)))
    (hcover : ∀ i, P₁ i ∨ P₂ i ∨ P₃ i ∨ P₄ i)
    (h₁ : Pass (fun j : {i // P₁ i} => E₀ j.1)
      (fun j => (y₁ j, bank j.1)) (fun j => next j.1))
    (h₂ : Pass (fun j : {i // P₂ i} => E₀ j.1)
      (fun j => (y₂ j, bank j.1)) (fun j => next j.1))
    (h₃ : Pass (fun j : {i // P₃ i} => E₀ j.1)
      (fun j => (y₃ j, bank j.1)) (fun j => next j.1))
    (h₄ : Pass (fun j : {i // P₄ i} => E₀ j.1)
      (fun j => (y₄ j, bank j.1)) (fun j => next j.1)) :
    Pass E₀ (fun i => (code i, bank i)) next := by
  refine dispatch_four_cover (e₁ := fun j : {i // P₁ i} => j.1)
    (e₂ := fun j : {i // P₂ i} => j.1) (e₃ := fun j : {i // P₃ i} => j.1)
    (e₄ := fun j : {i // P₄ i} => j.1)
    Subtype.val_injective Subtype.val_injective
    Subtype.val_injective Subtype.val_injective
    hcode₁ hcode₂ hcode₃ hcode₄ ?_ h₁ h₂ h₃ h₄
  intro i
  rcases hcover i with h | h | h | h
  · exact Or.inl ⟨⟨i, h⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨i, h⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i, h⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨i, h⟩, rfl⟩))

#print axioms pass_congr
#print axioms dispatch_four
#print axioms dispatch_four_cover
#print axioms dispatch_four_subtype

end
end AdaptiveTape.NativeSite.AstraMint.StrokeFour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

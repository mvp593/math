/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartBatch
import AdaptiveNativeFieldScan

set_option autoImplicit false

/-!
# Generic iterative tile loop

A uniform one-step `BoundedTask` on legal, good inputs is iterated over a
list of small factors.  The invariant `Good` is preserved by `step` at legal
factors, and `price i` bounds both clocks of one step as well as the encoded
sizes of good states and legal factors.  Reusing
`AdaptiveTape.runStages_bounded_separate` (rather than pricing a global total
step function) gives a `BoundedTask` over the subtype of legal factor lists
with good initial state, sending `(fs, x)` to `runStages step fs x`, with
both clocks bounded by `K * (fs.length + 1) ^ 2 * (price i + 1)` for a
uniform `K`.
-/

namespace AdaptiveTape.NativeTileLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- Legality of every factor plus preservation of `Good` yields validity of
every stage. -/
private theorem validStages_tileLoop {I F X : Type*}
    (Good : I → X → Prop) (legal : I → F → Prop) (step : F × X → X)
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x)))
    (i : I) (fs : List F) (x : X)
    (hleg : ∀ f ∈ fs, legal i f) (hgood : Good i x) :
    ValidStages (fun f x => legal i f ∧ Good i x) (fun f x => step (f, x)) fs x := by
  revert hleg hgood
  induction fs generalizing x with
  | nil => intro _ _; trivial
  | cons f fs ih =>
    intro hleg hgood
    have hf : legal i f := hleg f (by simp)
    have htail : ∀ g ∈ fs, legal i g := fun g hg => hleg g (List.mem_cons_of_mem f hg)
    refine ⟨⟨hf, hgood⟩, ?_⟩
    exact ih _ htail (hpres i f x hf hgood)

/-- With `price i` bounding good-state sizes, every stage fits the common
stage budget `price i` (each step costs `price i ≤ price i + size f + 1`). -/
private theorem stageBudget_tileLoop {I F X : Type*} [Codec F] [Codec X]
    (price : I → ℕ) (Good : I → X → Prop) (legal : I → F → Prop) (step : F × X → X)
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x)))
    (hsizeX : ∀ i x, Good i x → size x ≤ price i)
    (i : I) (fs : List F) (x : X)
    (hleg : ∀ f ∈ fs, legal i f) (hgood : Good i x) :
    StageBudget (fun _ _ => price i) (price i) (fun f x => step (f, x)) fs x := by
  revert hleg hgood
  induction fs generalizing x with
  | nil => intro _ hg; exact hsizeX i x hg
  | cons f fs ih =>
    intro hleg hgood
    have hf : legal i f := hleg f (by simp)
    have htail : ∀ g ∈ fs, legal i g := fun g hg => hleg g (List.mem_cons_of_mem f hg)
    refine ⟨hsizeX i x hgood, by
      change price i ≤ price i + size f + 1; omega, ?_⟩
    exact ih _ htail (hpres i f x hf hgood)

/-- A legal factor list has encoded size at most
`length * (price i + 1) + 1`. -/
private theorem size_list_le_tileLoop {I F : Type*} [Codec F]
    (price : I → ℕ) (legal : I → F → Prop)
    (hsizeF : ∀ i f, legal i f → size f ≤ price i)
    (i : I) (fs : List F) (hleg : ∀ f ∈ fs, legal i f) :
    size fs ≤ fs.length * (price i + 1) + 1 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hf : size f ≤ price i := hsizeF i f (hleg f (by simp))
    have htail := ih (fun g hg => hleg g (List.mem_cons_of_mem f hg))
    have hexp : (fs.length + 1) * (price i + 1)
        = fs.length * (price i + 1) + (price i + 1) := by ring
    simp only [List.length_cons, size_cons]
    rw [hexp]
    omega

/-- **Generic iterative tile loop.**  Given a uniform one-step
`BoundedTask` with both clocks `price i` over legal good inputs, `Good`
preserved by legal steps, and `price i` bounding `size x` for good `x` and
`size f` for legal `f`, the iteration over a legal factor list is a
`BoundedTask` over the subtype of legal lists with good state, from
`send (fs, x)` to `send (runStages step fs x)`, with time and space both
`K * (fs.length + 1) ^ 2 * (price i + 1)` for a uniform `K`. -/
theorem tileLoop_bounded {I F X : Type*} [Codec F] [Codec X]
    (price : I → ℕ) (Good : I → X → Prop) (legal : I → F → Prop)
    (step : F × X → X)
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x)))
    (hsizeX : ∀ i x, Good i x → size x ≤ price i)
    (hsizeF : ∀ i f, legal i f → size f ≤ price i)
    (one : BoundedTask
      (fun p : {p : I × F × X // legal p.1 p.2.1 ∧ Good p.1 p.2.2} => price p.val.1)
      (fun p : {p : I × F × X // legal p.1 p.2.1 ∧ Good p.1 p.2.2} => price p.val.1)
      (fun p => send p.val.2)
      (fun p => send (step (p.val.2.1, p.val.2.2)))) :
    ∃ K : ℕ, BoundedTask
      (fun p : {p : I × List F × X // (∀ f ∈ p.2.1, legal p.1 f) ∧ Good p.1 p.2.2} =>
        K * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1))
      (fun p : {p : I × List F × X // (∀ f ∈ p.2.1, legal p.1 f) ∧ Good p.1 p.2.2} =>
        K * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1))
      (fun p => send p.val.2)
      (fun p => send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2)) := by
  refine ⟨4, ?_⟩
  let J := {p : I × List F × X // (∀ f ∈ p.2.1, legal p.1 f) ∧ Good p.1 p.2.2}
  have run := (runStages_bounded_separate (fun i f x => legal i f ∧ Good i x)
    (fun f x => step (f, x)) (fun i _ _ => price i) (fun i _ _ => price i) one).on
    (fun p : J => ⟨(p.val.1, price p.val.1, price p.val.1, p.val.2),
      validStages_tileLoop Good legal step hpres p.val.1 p.val.2.1 p.val.2.2
        p.property.1 p.property.2,
      stageBudget_tileLoop price Good legal step hpres hsizeX p.val.1 p.val.2.1 p.val.2.2
        p.property.1 p.property.2,
      stageBudget_tileLoop price Good legal step hpres hsizeX p.val.1 p.val.2.1 p.val.2.2
        p.property.1 p.property.2⟩)
  have aux (p : J) :
      (price p.val.1 + 1) * p.val.2.1.length ≤ (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1) ∧
      size p.val.2.1 ≤ p.val.2.1.length * (price p.val.1 + 1) + 1 ∧
      1 ≤ (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1) := by
    have hsqn : p.val.2.1.length ≤ (p.val.2.1.length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) _)
    have hmul := Nat.mul_le_mul_right (price p.val.1 + 1) hsqn
    refine ⟨(Nat.mul_comm (price p.val.1 + 1) p.val.2.1.length).symm ▸ hmul,
      size_list_le_tileLoop price legal hsizeF p.val.1 p.val.2.1 p.property.1, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  refine run.mono (fun p => ?_) (fun p => ?_)
  · obtain ⟨h1, h2, h3⟩ := aux p
    change (price p.val.1 + 1) * p.val.2.1.length + size p.val.2.1 ≤
      4 * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)
    have hcomm : p.val.2.1.length * (price p.val.1 + 1)
        = (price p.val.1 + 1) * p.val.2.1.length := Nat.mul_comm _ _
    rw [show 4 * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)
        = 4 * ((p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)) by ring]
    omega
  · obtain ⟨h1, h2, h3⟩ := aux p
    change price p.val.1 + size p.val.2.1 ≤
      4 * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)
    have hcomm : p.val.2.1.length * (price p.val.1 + 1)
        = (price p.val.1 + 1) * p.val.2.1.length := Nat.mul_comm _ _
    have hA : p.val.2.1.length * (price p.val.1 + 1) ≤ (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1) := by
      rw [hcomm]; exact h1
    have hPlt : price p.val.1 ≤ (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1) := by
      calc price p.val.1 ≤ price p.val.1 + 1 := by omega
        _ = 1 * (price p.val.1 + 1) := by ring
        _ ≤ (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
    rw [show 4 * (p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)
        = 4 * ((p.val.2.1.length + 1) ^ 2 * (price p.val.1 + 1)) by ring]
    omega

#print axioms tileLoop_bounded

end AdaptiveTape.NativeTileLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

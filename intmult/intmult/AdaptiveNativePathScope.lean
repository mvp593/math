/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativeTileLoop

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section

/-- Legal control paths with a full buffer, over fixed limits `l`. -/
abbrev PathIn := {p : Limits × List Control × Buffer //
  (∀ c ∈ p.2.1, Legal p.1 c) ∧ Full p.1 p.2.2}


/-- **Path scope.** From a one-tick `BoundedTask` on `Request` priced by
`price d`, and the uniform size bounds `200 * price d l` for full buffers
and legal controls (for every `d ≥ 2`), reuse the generic tile loop:
`tick` preserves `Full` (`preserve`), so `runStages tick` over any legal
path is a `BoundedTask` priced uniformly by
`A * (path.length + 1) ^ 2 * price d l` on both clocks. -/
theorem pathScope_bounded_of {d : ℕ} (hd : 2 ≤ d)
    (hstep : BoundedTask (fun q : Request => price d q.val.1)
      (fun q : Request => price d q.val.1)
      (fun q => send q.val.2) (fun q => send (tick q.val.2)))
    (hsizeX : ∀ l x, Full l x → size x ≤ 200 * price d l)
    (hsizeF : ∀ l c, Legal l c → size c ≤ 200 * price d l) :
    ∃ A : ℕ, BoundedTask
      (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
      (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (runStages (fun c x => tick (c, x)) p.val.2.1 p.val.2.2)) := by
  -- One-step task repriced at `200 * price d`, over the tile-loop subtype
  -- `{p : Limits × Control × Buffer // Legal .. ∧ Full ..}` (= `Request`).
  have hone : BoundedTask
      (fun p : {p : Limits × Control × Buffer // Legal p.1 p.2.1 ∧ Full p.1 p.2.2} =>
        200 * price d p.val.1)
      (fun p : {p : Limits × Control × Buffer // Legal p.1 p.2.1 ∧ Full p.1 p.2.2} =>
        200 * price d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (tick (p.val.2.1, p.val.2.2))) :=
    hstep.mono (fun q => Nat.le_mul_of_pos_left _ (by norm_num))
      (fun q => Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨K, hloop⟩ := AdaptiveTape.NativeTileLoop.tileLoop_bounded
    (fun l => 200 * price d l) Full Legal (fun p : Control × Buffer => tick p)
    (fun l c x hc hx => preserve l c x hc hx) hsizeX hsizeF hone
  have key : ∀ p : PathIn,
      K * (p.val.2.1.length + 1) ^ 2 * (200 * price d p.val.1 + 1) ≤
        (201 * K) * (p.val.2.1.length + 1) ^ 2 * price d p.val.1 := by
    intro p
    have hP : 1 ≤ price d p.val.1 := by
      show 0 < price d p.val.1; unfold price; positivity
    have h1 : 200 * price d p.val.1 + 1 ≤ 201 * price d p.val.1 := by omega
    calc K * (p.val.2.1.length + 1) ^ 2 * (200 * price d p.val.1 + 1)
        ≤ K * (p.val.2.1.length + 1) ^ 2 * (201 * price d p.val.1) :=
          Nat.mul_le_mul_left _ h1
      _ = (201 * K) * (p.val.2.1.length + 1) ^ 2 * price d p.val.1 := by ring
  exact ⟨201 * K, hloop.mono key key⟩

/-- Existential-`d` form, as posed: assume `∃ d ≥ 2` with the one-tick
`BoundedTask` at `price d` and the size bounds at every `d ≥ 2`; conclude
`∃ d A, 2 ≤ d ∧ BoundedTask ...` for `runStages tick` on legal paths. -/
theorem pathScope_bounded
    (h : ∃ d : ℕ, 2 ≤ d ∧
      BoundedTask (fun q : Request => price d q.val.1)
        (fun q : Request => price d q.val.1)
        (fun q => send q.val.2) (fun q => send (tick q.val.2)) ∧
      (∀ dd : ℕ, 2 ≤ dd → ∀ l x, Full l x → size x ≤ 200 * price dd l) ∧
      (∀ dd : ℕ, 2 ≤ dd → ∀ l c, Legal l c → size c ≤ 200 * price dd l)) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ A : ℕ, BoundedTask
      (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
      (fun p : PathIn => A * (p.val.2.1.length + 1) ^ 2 * price d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (runStages (fun c x => tick (c, x)) p.val.2.1 p.val.2.2)) := by
  obtain ⟨d, hd, hstep, hsizeX, hsizeF⟩ := h
  obtain ⟨A, hA⟩ := pathScope_bounded_of hd hstep (hsizeX d hd) (hsizeF d hd)
  exact ⟨d, hd, A, hA⟩

#print axioms pathScope_bounded_of
#print axioms pathScope_bounded
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

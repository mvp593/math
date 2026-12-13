/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open NativePairStage NativeDigitTile NativeTileBroadcast NativeTileSizes NativeLiveFieldStep

noncomputable section

/-- Inputs over the legal-list/good-state subtype. -/
abbrev LoopIn := {p : Shape × List Factor × State //
  (∀ f ∈ p.2.1, legal p.1 f) ∧ Good p.1 p.2.2}

/-- `step` preserves `Good` along a whole legal factor list. -/
theorem good_runStages {i : Shape} {fs : List Factor} {x : State}
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x)))
    (hleg : ∀ f ∈ fs, legal i f) (hg : Good i x) :
    Good i (runStages (fun f x => step (f, x)) fs x) := by
  induction fs generalizing x with
  | nil => exact hg
  | cons f fs ih =>
    have hf : legal i f := hleg f (by simp)
    have htail : ∀ g ∈ fs, legal i g :=
      fun g hg => hleg g (List.mem_cons_of_mem f hg)
    exact ih htail (hpres i f x hf hg)

/-- **Uniform loop scope.**  From a one-step `BoundedTask` on `Enabled`
priced by `meter d`, the size bounds `100 * meter d` for good states and
legal factors (for `d ≥ 2`), and preservation of `Good` by `step`, get a
single `BoundedTask` (hence one uniform command) accepting `send (fs, x)`
and returning `send (runStages (fun f x => step (f, x)) fs x).2`: the source spectator
`(...).1` is dropped by a final `Easy.snd`, the destination `.2` is kept,
and both clocks are priced by the same
`A * (fs.length + 1) ^ 2 * meter d i`. -/
theorem loopScope_bounded {d : ℕ} (_hd : 2 ≤ d)
    (hstep : BoundedTask (fun q : Enabled => meter d q.1.1)
      (fun q : Enabled => meter d q.1.1) (fun q => send q.1.2)
      (fun q => send (step q.1.2)))
    (hsizeX : ∀ i x, Good i x → size x ≤ 100 * meter d i)
    (hsizeF : ∀ i f, legal i f → size f ≤ 100 * meter d i)
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x))) :
    ∃ A : ℕ, BoundedTask
      (fun p : LoopIn => A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
      (fun p : LoopIn => A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2).2) := by
  -- One-step task at price `100 * meter d`.
  have hone : BoundedTask
      (fun p : {p : Shape × Factor × State // legal p.1 p.2.1 ∧ Good p.1 p.2.2} =>
        100 * meter d p.val.1)
      (fun p : {p : Shape × Factor × State // legal p.1 p.2.1 ∧ Good p.1 p.2.2} =>
        100 * meter d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (step (p.val.2.1, p.val.2.2))) :=
    hstep.mono (fun q => Nat.le_mul_of_pos_left _ (by norm_num))
      (fun q => Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨K, hloop⟩ := AdaptiveTape.NativeTileLoop.tileLoop_bounded
    (fun i => 100 * meter d i) Good legal step hpres hsizeX hsizeF hone
  -- Final drop of the source spectator: `Easy.snd` on the loop result.
  have hdrop : BoundedTask
      (fun p : LoopIn => size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2))
      (fun p : LoopIn => size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) +
        size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2))
      (fun p => send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2))
      (fun p => send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2).2) :=
    BoundedTask.of_time (Easy.snd.on
      (fun p : LoopIn => runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2))
  have hcomp := hloop.compose hdrop
  refine ⟨101 * K + 200, hcomp.mono (fun p => ?_) (fun p => ?_)⟩
  · -- time: loop price + drop price
    have hm : 1 ≤ meter d p.val.1 := by
      unfold meter; exact Nat.mul_pos (by positivity) (Nat.pow_pos (show 0 < p.val.1.b + p.val.1.k + p.val.1.w + 2 by positivity))
    have hL : 1 ≤ (p.val.2.1.length + 1) ^ 2 :=
      Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hloop' : K * (p.val.2.1.length + 1) ^ 2 * (100 * meter d p.val.1 + 1) ≤
        101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
      have h1 : 100 * meter d p.val.1 + 1 ≤ 101 * meter d p.val.1 := by omega
      have h2 := Nat.mul_le_mul_left
        (K * (p.val.2.1.length + 1) ^ 2) h1
      calc K * (p.val.2.1.length + 1) ^ 2 * (100 * meter d p.val.1 + 1)
          ≤ K * (p.val.2.1.length + 1) ^ 2 * (101 * meter d p.val.1) := h2
        _ = 101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
    have hrun : size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) ≤
        100 * meter d p.val.1 :=
      hsizeX _ _ (good_runStages hpres p.property.1 p.property.2)
    have hdrop' : size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) ≤
        200 * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
      have h3 : (100 : ℕ) * meter d p.val.1 ≤
          200 * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
        have h4 : meter d p.val.1 ≤ (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 := by
          nth_rw 1 [← one_mul (meter d p.val.1)]
          exact Nat.mul_le_mul_right _ hL
        omega
      exact hrun.trans h3
    have hgoal : (101 * K + 200) * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 =
        101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) +
          200 * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
    rw [hgoal]; omega
  · -- space: max of loop space and drop space
    have hm : 1 ≤ meter d p.val.1 := by
      unfold meter; exact Nat.mul_pos (by positivity) (Nat.pow_pos (show 0 < p.val.1.b + p.val.1.k + p.val.1.w + 2 by positivity))
    have hL : 1 ≤ (p.val.2.1.length + 1) ^ 2 :=
      Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hloop' : K * (p.val.2.1.length + 1) ^ 2 * (100 * meter d p.val.1 + 1) ≤
        101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
      have h1 : 100 * meter d p.val.1 + 1 ≤ 101 * meter d p.val.1 := by omega
      have h2 := Nat.mul_le_mul_left
        (K * (p.val.2.1.length + 1) ^ 2) h1
      calc K * (p.val.2.1.length + 1) ^ 2 * (100 * meter d p.val.1 + 1)
          ≤ K * (p.val.2.1.length + 1) ^ 2 * (101 * meter d p.val.1) := h2
        _ = 101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
    have hrun : size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) ≤
        100 * meter d p.val.1 :=
      hsizeX _ _ (good_runStages hpres p.property.1 p.property.2)
    have hdrop' : size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) +
          size (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2) ≤
        200 * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
      have h4 : meter d p.val.1 ≤ (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 := by
        nth_rw 1 [← one_mul (meter d p.val.1)]
        exact Nat.mul_le_mul_right _ hL
      omega
    have hgoal : (101 * K + 200) * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 =
        101 * K * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) +
          200 * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
    rw [hgoal]; omega

/-- Existential-`d` wrapper, as posed: `∃ d ≥ 2` with all inputs at `meter d`
gives `∃ d A, 2 ≤ d ∧ BoundedTask ...` with the price above. -/
theorem loopScope_bounded_ex
    (h : ∃ d : ℕ, 2 ≤ d ∧
      BoundedTask (fun q : Enabled => meter d q.1.1)
        (fun q : Enabled => meter d q.1.1) (fun q => send q.1.2)
        (fun q => send (step q.1.2)) ∧
      (∀ i x, Good i x → size x ≤ 100 * meter d i) ∧
      (∀ i f, legal i f → size f ≤ 100 * meter d i) ∧
      (∀ i f x, legal i f → Good i x → Good i (step (f, x)))) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ A : ℕ, BoundedTask
      (fun p : LoopIn => A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
      (fun p : LoopIn => A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
      (fun p => send p.val.2)
      (fun p => send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2).2) := by
  obtain ⟨d, hd, hstep, hsizeX, hsizeF, hpres⟩ := h
  exact ⟨d, hd, loopScope_bounded hd hstep hsizeX hsizeF hpres⟩

/-- Unpacked uniform command: one `cmd` (already containing the final
`Easy.snd` drop) with `BoundedFits` time `A' * (fs.length+1)^2 * meter d i`
and peak `base + A' * (fs.length+1)^2 * meter d i`, depth likewise. -/
theorem loopScope_boundedFits {d : ℕ} (hd : 2 ≤ d)
    (hstep : BoundedTask (fun q : Enabled => meter d q.1.1)
      (fun q : Enabled => meter d q.1.1) (fun q => send q.1.2)
      (fun q => send (step q.1.2)))
    (hsizeX : ∀ i x, Good i x → size x ≤ 100 * meter d i)
    (hsizeF : ∀ i f, legal i f → size f ≤ 100 * meter d i)
    (hpres : ∀ i f x, legal i f → Good i x → Good i (step (f, x))) :
    ∃ (A : ℕ) (cmd : Cmd), ∀ (p : LoopIn) (env : Env) (r : Deck) (base : ℕ),
      (∀ j, (letters r j).length ≤ base) →
      BoundedFits env cmd (pile 0 (send p.val.2) r)
        (pile 0 (send (runStages (fun f x => step (f, x)) p.val.2.1 p.val.2.2).2) r)
        (A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
        (base + A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1)
        (A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
  obtain ⟨A, c, C, hc⟩ := loopScope_bounded hd hstep hsizeX hsizeF hpres
  refine ⟨C * (A + 1), c, fun p env r base hr => ?_⟩
  have hm : 1 ≤ meter d p.val.1 := by unfold meter; exact Nat.mul_pos (by positivity) (Nat.pow_pos (show 0 < p.val.1.b + p.val.1.k + p.val.1.w + 2 by positivity))
  have hL : 1 ≤ (p.val.2.1.length + 1) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hM : 1 ≤ (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  have hle : C * (A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 + 1) ≤
      C * (A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
    have hM' : (1 : ℕ) ≤ (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 := hM
    have h1 : A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 + 1 ≤
        (A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by
      have e1 : (A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) =
          A * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) +
            (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 := by ring
      have e2 : A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 =
          A * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
      rw [e1, e2]; omega
    have h2 := Nat.mul_le_mul_left C h1
    have e3 : C * (A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) =
        C * ((A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1)) := by ring
    rw [e3]; exact h2
  have hle2 : C * (A * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 + 1) ≤
      C * (A + 1) * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 := by
    have e : C * (A + 1) * (p.val.2.1.length + 1) ^ 2 * meter d p.val.1 =
        C * (A + 1) * ((p.val.2.1.length + 1) ^ 2 * meter d p.val.1) := by ring
    rw [e]; exact hle
  exact (hc p env r base hr).mono hle2 (Nat.add_le_add_left hle2 base) hle2

#print axioms loopScope_bounded
#print axioms loopScope_bounded_ex
#print axioms loopScope_boundedFits

end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

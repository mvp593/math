/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod

noncomputable section

variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Padding path contribution for a fixed branch clock `hh`, initial vector
`yy`, and child stage length `n`: when `q = 0` and `n ≤ hh` it is `yy` scaled
by the coefficient word of `(.coeff 0 1)`, otherwise `0`. -/
private theorem evalPaths_padPath_apply (a : Compiler l) (w : ℕ) (hh : ℕ)
    (yy : Vec p l.n) (n : ℕ) (q : ℕ) :
    evalPaths (tokAct (M := p) a.emit w) yy (padPath n hh q)
      = (if q = 0 ∧ n ≤ hh then wordValZ p (a.coeff 0 1) else 0) • yy := by
  unfold padPath
  by_cases hq : q = 0 ∧ n ≤ hh
  · rw [if_pos hq, if_pos hq]
    simp [evalPaths, evalOps_emit_coeff]
  · rw [if_neg hq, if_neg hq]
    simp [evalPaths]

/-- **Sum-node split for the assembled `action` linear map.** For a sum node
`.sum id b u v`, with outer stage `s < b`, applied to a vector `y` supported
only at the two prescribed clock digits `h false` and `h true` of the sites
of `id` (as in `evalPaths_compiler_sum_split`), and with every coefficient
word reading back as its integer scalar (`wordValZ p (a.coeff q z) = z`),
the action splits as `left + right`.  Each branch first runs its branch
prefix (`[.advance id false]` on the left, `[.phase id, .advance id true]`
on the right); while its source clock is below the child's stage length it
then runs the child action at that clock, reached at/after the stage length
it contributes the prefixed vector itself (the padding identity path, whose
coefficient token `.coeff 0 1` reads back as `1 = termVal x 0`). -/
theorem action_sum_split (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (id b s : ℕ) (u v : Formula) (y : Vec p l.n)
    (hs : s < b) (h : Bool → ℕ) (hh : ∀ r, h r < b)
    (hsupp : ∀ j, y j ≠ 0 → ∀ r,
      j.val / (a.site id r).S % (a.site id r).b = h r)
    (hcoeff : ∀ (q : ℕ) (z : ℤ), wordValZ p (a.coeff q z) = (z : ZMod p)) :
    action a w m x (.sum id b u v) s y
      = (if hL : h false < u.stageLen then
            action a w m x u (h false)
              (evalOps (tokAct (M := p) a.emit w) y [.advance id false])
          else
            evalOps (tokAct (M := p) a.emit w) y [.advance id false])
        + (if hR : h true < v.stageLen then
            action a w m x v (h true)
              (evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true])
          else
            evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true]) := by
  have hcoeff01 : wordValZ p (a.coeff 0 1) = 1 := by
    rw [hcoeff 0 1]; simp
  -- Per-query split: child paths plus padding indicator, each branch.
  have hsplit : ∀ q : ℕ,
      evalPaths (tokAct (M := p) a.emit w) y ((Formula.sum id b u v).paths s q)
        = (evalPaths (tokAct (M := p) a.emit w)
              (evalOps (tokAct (M := p) a.emit w) y [.advance id false])
              (u.paths (h false) q)
            + (if q = 0 ∧ u.stageLen ≤ h false then
                evalOps (tokAct (M := p) a.emit w) y [.advance id false] else 0))
          + (evalPaths (tokAct (M := p) a.emit w)
              (evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true])
              (v.paths (h true) q)
            + (if q = 0 ∧ v.stageLen ≤ h true then
                evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true]
              else 0)) := by
    intro q
    rw [evalPaths_compiler_sum_split (M := p) a w u v y hs h hh hsupp (q := q),
      evalPaths_padPath_apply, evalPaths_padPath_apply, hcoeff01]
    by_cases hqL : q = 0 ∧ u.stageLen ≤ h false <;>
    by_cases hqR : q = 0 ∧ v.stageLen ≤ h true <;>
      simp [hqL, hqR]
  -- One branch, summed over queries: child-action sum plus padding sum.
  have hbranch : ∀ (f : Formula) (hhc : ℕ) (yy : Vec p l.n),
      (∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
          evalPaths (tokAct (M := p) a.emit w) yy (f.paths hhc q))
        + (∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
            (if q = 0 ∧ f.stageLen ≤ hhc then yy else 0))
        = (if _h : hhc < f.stageLen then action a w m x f hhc yy else yy) := by
    intro f hhc yy
    by_cases hlt : hhc < f.stageLen
    · rw [dif_pos hlt]
      have hpad : (∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
            (if q = 0 ∧ f.stageLen ≤ hhc then yy else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg (by omega : ¬ (q = 0 ∧ f.stageLen ≤ hhc))]
        simp
      rw [hpad, add_zero]
      simp [action, evalPathsLinearMap_apply]
    · rw [dif_neg hlt]
      have hge : f.stageLen ≤ hhc := Nat.le_of_not_lt hlt
      have hpaths : (∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
            evalPaths (tokAct (M := p) a.emit w) yy (f.paths hhc q)) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        rw [paths_eq_nil_of_stageLen_le f q hhc hge]
        simp [evalPaths]
      have hpad : (∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
            (if q = 0 ∧ f.stageLen ≤ hhc then yy else 0)) = yy := by
        rw [Finset.sum_eq_single 0]
        · rw [if_pos ⟨rfl, hge⟩]
          simp [Formula.termVal]
        · intro q _ hq0
          rw [if_neg (by simp [hq0] : ¬ (q = 0 ∧ f.stageLen ≤ hhc))]
          simp
        · intro h0
          simp at h0
      rw [hpaths, hpad, zero_add]
  -- Assemble: unfold `action`, split each query summand, distribute, regroup.
  have hL := hbranch u (h false)
    (evalOps (tokAct (M := p) a.emit w) y [.advance id false])
  have hR := hbranch v (h true)
    (evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true])
  have hactsum : action a w m x (.sum id b u v) s y
      = ∑ q ∈ Finset.range (m + 1), Formula.termVal x q •
          evalPaths (tokAct (M := p) a.emit w) y ((Formula.sum id b u v).paths s q) := by
    simp [action, evalPathsLinearMap_apply]
  rw [hactsum]
  rw [Finset.sum_congr rfl (g := fun q => Formula.termVal x q •
      ((evalPaths (tokAct (M := p) a.emit w)
          (evalOps (tokAct (M := p) a.emit w) y [.advance id false])
          (u.paths (h false) q)
        + (if q = 0 ∧ u.stageLen ≤ h false then
            evalOps (tokAct (M := p) a.emit w) y [.advance id false] else 0))
      + (evalPaths (tokAct (M := p) a.emit w)
          (evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true])
          (v.paths (h true) q)
        + (if q = 0 ∧ v.stageLen ≤ h true then
            evalOps (tokAct (M := p) a.emit w) y [.phase id, .advance id true]
          else 0)))) (fun q _ => by rw [hsplit q])]
  simp only [smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Now the four sums are exactly the two branch sums, up to association.
  linear_combination hL + hR

end

end AdaptiveTape.NativeMatch

#print axioms AdaptiveTape.NativeMatch.action_sum_split
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

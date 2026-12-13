/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler
import AdaptiveNativeProgramLinearity

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime] (a : Compiler l) (t : ℕ)

/-- Zero preservation of every compiled token action.  This is
`runOperators_zero` from `AdaptiveNativeProgramLinearity`, unpacked
through `tokAct`: a token compiles (here: by `a.emit`) to a list of
legal controls, and running any list of operators on `0` gives `0`. -/
theorem tokAct_compiler_zero (tk : Tok) :
    tokAct (M := M) a.emit t tk 0 = 0 := by
  simpa [tokAct] using runOperators_zero (M := M) t (a.emit tk)

/-- Pointwise clock-test action of the compiler, discharged directly
by `operator_rangeControl_apply` on the site of `id`/`r`: the mask is
`x j` when the site digit of `j`, `j.val / S % b` for the site's
`suffix S` and `radix b`, lies in `[lo, hi)`, and `0` otherwise. -/
theorem tokAct_compiler_clockTest_apply (id : ℕ) (r : Bool) (lo hi : ℕ)
    (x : Fin l.n → ZMod M) (j : Fin l.n) :
    tokAct (M := M) a.emit t (.clockTest id r lo hi) x j
      = if lo ≤ j.val / (a.site id r).S % (a.site id r).b
          ∧ j.val / (a.site id r).S % (a.site id r).b < hi then x j else 0 := by
  have h := operator_rangeControl_apply (M := M) (l := l)
    (a.site id r).hp (a.site id r).hb (a.site id r).hs
    (a.site id r).count (a.site id r).small (a.site id r).steps
    a.hw lo hi t x j
  simpa [tokAct, Compiler.emit, Compiler.one, Site.mask, runOperators] using h

/-- On an input `x` supported only where the `id`/`r` site digit equals
the prescribed clock value `h r`, the clock test acts as the identity
exactly on `[lo, hi) ∋ h r` and as zero off it. -/
theorem tokAct_compiler_clockTest_of_supported (id : ℕ) (h : Bool → ℕ)
    (x : Fin l.n → ZMod M)
    (hsupp : ∀ j, x j ≠ 0 → ∀ r,
      j.val / (a.site id r).S % (a.site id r).b = h r) (r : Bool) :
    (∀ lo hi : ℕ, lo ≤ h r ∧ h r < hi →
        tokAct (M := M) a.emit t (.clockTest id r lo hi) x = x) ∧
    (∀ lo hi : ℕ, ¬(lo ≤ h r ∧ h r < hi) →
        tokAct (M := M) a.emit t (.clockTest id r lo hi) x = 0) := by
  constructor
  · intro lo hi hc
    funext j
    rw [tokAct_compiler_clockTest_apply a t id r lo hi x j]
    by_cases hxj : x j = 0
    · simp [hxj]
    · have hdig : j.val / (a.site id r).S % (a.site id r).b = h r := hsupp j hxj r
      rw [if_pos (by rw [hdig]; exact hc)]
  · intro lo hi hc
    funext j
    rw [tokAct_compiler_clockTest_apply a t id r lo hi x j]
    by_cases hxj : x j = 0
    · simp [hxj]
    · have hdig : j.val / (a.site id r).S % (a.site id r).b = h r := hsupp j hxj r
      rw [if_neg (by rw [hdig]; exact hc)]; rfl

/-- **Sum-node join for the compiled token action.**  For an arbitrary
frequency vector `x` supported only at the prescribed clock digits
`h r` of both sites of the sum node `id` (i.e. at every `j` with
`x j ≠ 0`, both site digits equal `h false` / `h true` respectively),
with the outer stage `s` and both source clocks below the node length
`B`, evaluating the compiled paths of `Formula.sum id B u v` at `x`
is the sum of the two selected child branches: the left branch
advances the first clock and then runs the child's paths active at
`h false`, followed by its padding path; the right branch first
applies the phase, advances the second clock, and then runs the
child's paths active at `h true`, followed by its padding path. -/
theorem evalPaths_compiler_sum {id B s q : ℕ} (u v : Formula)
    (x : Fin l.n → ZMod M) (hs : s < B) (h : Bool → ℕ)
    (hh : ∀ r, h r < B)
    (hsupp : ∀ j, x j ≠ 0 → ∀ r,
      j.val / (a.site id r).S % (a.site id r).b = h r) :
    evalPaths (tokAct (M := M) a.emit t) x
        ((Formula.sum id B u v).paths s q)
      = evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.advance id false])
            (u.paths (h false) q ++ padPath u.stageLen (h false) q)
        + evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.phase id, .advance id true])
            (v.paths (h true) q ++ padPath v.stageLen (h true) q) := by
  have hz : ∀ tk, tokAct (M := M) a.emit t tk (0 : Fin l.n → ZMod M) = 0 :=
    fun tk => tokAct_compiler_zero a t tk
  exact eval_paths_sum (tokAct (M := M) a.emit t) u v x hs h hh hz
    (fun r => ((tokAct_compiler_clockTest_of_supported a t id h x hsupp r).1))
    (fun r => ((tokAct_compiler_clockTest_of_supported a t id h x hsupp r).2))

/-- The same join with each branch split by `evalPaths_append` into
its selected child paths and its padding path (the padding identity
path is present exactly when `q = 0` and the child's stage length has
been reached at the branch clock). -/
theorem evalPaths_compiler_sum_split {id B s q : ℕ} (u v : Formula)
    (x : Fin l.n → ZMod M) (hs : s < B) (h : Bool → ℕ)
    (hh : ∀ r, h r < B)
    (hsupp : ∀ j, x j ≠ 0 → ∀ r,
      j.val / (a.site id r).S % (a.site id r).b = h r) :
    evalPaths (tokAct (M := M) a.emit t) x
        ((Formula.sum id B u v).paths s q)
      = (evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.advance id false])
            (u.paths (h false) q)
          + evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.advance id false])
            (padPath u.stageLen (h false) q))
        + (evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.phase id, .advance id true])
            (v.paths (h true) q)
          + evalPaths (tokAct (M := M) a.emit t)
            (evalOps (tokAct (M := M) a.emit t) x [.phase id, .advance id true])
            (padPath v.stageLen (h true) q)) := by
  rw [evalPaths_compiler_sum a t u v x hs h hh hsupp,
    evalPaths_append, evalPaths_append]

#print axioms tokAct_compiler_zero
#print axioms tokAct_compiler_clockTest_apply
#print axioms tokAct_compiler_clockTest_of_supported
#print axioms evalPaths_compiler_sum
#print axioms evalPaths_compiler_sum_split

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

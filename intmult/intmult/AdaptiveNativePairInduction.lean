/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI
import AdaptiveNativePairPreserve
import AdaptiveNativePairExact
import BoundedStages

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod
open NativePairStage

noncomputable section

variable {M : ℕ} [Fact M.Prime]

/-- Decode one attached legal factor to a digit pair over `ZMod M` (the
prime `M = value p`, distinct from the prefix count `i.P`): source digit
`h1` and output digit `h2` are the tally lengths (attached in `legal`),
and the scalar is the factor word read over `ZMod M`. -/
def decodeFactor {i : Shape} (hf : {f : Factor // legal i f}) :
    Pair i.b (ZMod M) :=
  (⟨hf.1.2.1.length, hf.2.2.1⟩, ⟨hf.1.2.2.length, hf.2.2.2⟩, wordValZ M hf.1.1)

/-- Decode the attached legal factor list, in list order. -/
def decodedFactors {i : Shape} (fs : List {f : Factor // legal i f}) :
    List (Pair i.b (ZMod M)) :=
  fs.map decodeFactor

omit [Fact M.Prime] in
theorem decodedFactors_nil {i : Shape} :
    decodedFactors (M := M) ([] : List {f : Factor // legal i f}) = [] := rfl

omit [Fact M.Prime] in
theorem decodedFactors_cons {i : Shape} (hf : {f : Factor // legal i f})
    (fs : List {f : Factor // legal i f}) :
    decodedFactors (M := M) (hf :: fs)
      = decodeFactor (M := M) hf :: decodedFactors (M := M) fs := rfl

omit [Fact M.Prime] in
theorem decodedFactors_length {i : Shape} (fs : List {f : Factor // legal i f}) :
    (decodedFactors (M := M) fs).length = fs.length := List.length_map _

/-- One enabled step over `ZMod M`, from `step_eq` and
`Job.exact_update`: `job q` has `p = x.1.1`, `a = f.1`, `dst = x.2`,
`tiles = x.1.2`, so the update reads the immutable tile source. -/
theorem step_dstBank_eq (q : Enabled) (t : ℕ)
    (hval : value q.val.2.2.1.1 = M) (ht : t < q.val.1.k) :
    @dstBank M q.val.1.P q.val.1.b q.val.1.S (step q.val.2).2 t =
      pairedUpdate
        (@srcBank M q.val.1.P q.val.1.b q.val.1.S q.val.2.2.1.2.flatten.flatten t)
        (@dstBank M q.val.1.P q.val.1.b q.val.1.S q.val.2.2.2 t)
        (job q).h1 (job q).h2 (wordValZ M q.val.2.1.1) := by
  have h2 : (step q.val.2).2 = (job q).result :=
    congrArg Prod.snd (step_eq q)
  rw [h2]
  exact (job q).exact_update hval q.2.2.full ht

/-- **Lifting one enabled pair to the whole list.**

Let `fs` be the attached legal factors at shape `i` (in list order), `x0`
a `Good i` state with `value x0.1.1 = M` (`M` prime, separate from the
prefix count `i.P`).  Then after `runStages stepFun` over `fs`, the
destination bank at any `t < i.k` over `ZMod M` is
`runPairs (srcBank of the initial tiles) (dstBank of the initial x0.2)
(decodedFactors fs)`: each step preserves `Good` (`step_preserves`) and
keeps the source pair (`step_fst` / `runStages_source_fst`), so the source
bank is immutable throughout. -/
theorem runStages_dstBank_eq_runPairs {i : Shape}
    (fs : List {f : Factor // legal i f}) (x0 : State)
    (hpval : value x0.1.1 = M)
    (hgood : Good i x0) (t : ℕ) (ht : t < i.k) :
    @dstBank M i.P i.b i.S
        ((runStages stepFun (fs.map Subtype.val) x0).2) t =
      runPairs
        (@srcBank M i.P i.b i.S x0.1.2.flatten.flatten t)
        (@dstBank M i.P i.b i.S x0.2 t)
        (decodedFactors (M := M) fs) := by
  -- Generalised induction: the tile source and modulus word are those of
  -- `x0`, because every step fixes the first component `x.1`.
  have key : ∀ (gs : List {f : Factor // legal i f}) (x : State),
      Good i x → x.1 = x0.1 →
      @dstBank M i.P i.b i.S
          ((runStages stepFun (gs.map Subtype.val) x).2) t =
        runPairs
          (@srcBank M i.P i.b i.S x0.1.2.flatten.flatten t)
          (@dstBank M i.P i.b i.S x.2 t)
          (decodedFactors (M := M) gs) := by
    intro gs
    induction gs with
    | nil =>
        intro x _ _
        rfl
    | cons hf gs ih =>
        intro x hxgood hx1
        -- The first step is enabled at the fixed shape `i`.
        set q : Enabled := ⟨(i, hf.1, x), hf.2, hxgood⟩ with hq
        have hval : value q.val.2.2.1.1 = M := by
          show value x.1.1 = M
          rw [hx1]
          exact hpval
        have hstep := step_dstBank_eq (M := M) q t hval ht
        -- Identify the job digits with the decoded factor, and the
        -- source tiles with the initial ones.
        have hh1 : (job q).h1 = ⟨hf.1.2.1.length, hf.2.2.1⟩ := rfl
        have hh2 : (job q).h2 = ⟨hf.1.2.2.length, hf.2.2.2⟩ := rfl
        have hsrc : q.val.2.2.1.2.flatten.flatten = x0.1.2.flatten.flatten := by
          show x.1.2.flatten.flatten = x0.1.2.flatten.flatten
          rw [hx1]
        rw [hh1, hh2, hsrc] at hstep
        have hgood' : Good i (step (hf.1, x)) :=
          step_preserves i hf.1 x hf.2 hxgood
        have h1' : (step (hf.1, x)).1 = x0.1 := by
          rw [step_fst]; exact hx1
        have hrun : runStages stepFun ((hf :: gs).map Subtype.val) x =
            runStages stepFun (gs.map Subtype.val) (step (hf.1, x)) := rfl
        rw [hrun, ih (step (hf.1, x)) hgood' h1', hstep]
        -- `runPairs` on `decodeFactor hf :: decodedFactors gs` is one
        -- `pairedUpdate` followed by the tail, definitionally.
        rfl
  exact key fs x0 hgood rfl

#print axioms step_dstBank_eq
#print axioms runStages_dstBank_eq_runPairs

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

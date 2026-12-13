/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction
import AdaptiveNativePairInduction

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open NativeTileStock

noncomputable section

namespace Action

variable (a : Action)

/-- The factor list of an action, with each factor annotated by its
legality proof (from `a.valid`). -/
def factors : List {f : Factor // legal a.i f} :=
  a.fs.attach.map fun hf => ⟨hf.1, a.valid hf.1 hf.2⟩

/-- Forgetting the legality annotations recovers the factor list. -/
theorem factors_map_val : a.factors.map Subtype.val = a.fs := by
  unfold factors
  rw [List.map_map]
  have hfun : (Subtype.val ∘ fun hf : {x // x ∈ a.fs} =>
      (⟨hf.1, a.valid hf.1 hf.2⟩ : {f : Factor // legal a.i f}))
      = fun hf => hf.1 := rfl
  rw [hfun]
  exact List.attach_map_subtype_val _

end Action

/-- **Flat-index form of an action's output.** For prime `M = value a.p`
and any word coordinate `t < a.i.k`, the destination bank of `a.out` at
`t` is `runPairs` applied to the source bank of `a.src` at `t`, the zero
destination bank, and the decoded annotated factors of `a`. -/
theorem Action.dstBank_out_eq_runPairs {M : ℕ} [Fact M.Prime] (a : Action)
    (hval : value a.p = M) {t : ℕ} (ht : t < a.i.k) :
    @dstBank M a.i.P a.i.b a.i.S a.out t =
      runPairs
        (@srcBank M a.i.P a.i.b a.i.S a.src t)
        (fun _ _ _ => 0)
        (decodedFactors (M := M) a.factors) := by
  have h := runStages_dstBank_eq_runPairs (M := M) a.factors a.start
    hval a.good t ht
  rw [a.factors_map_val] at h
  have hsrc : a.start.1.2.flatten.flatten = a.src :=
    tileBank_flatten_flatten a.stock
  rw [hsrc] at h
  have hzero :
      @dstBank M a.i.P a.i.b a.i.S a.start.2 t = fun _ _ _ => (0 : ZMod M) :=
    init_dstBank_eq_zero M t
  rw [hzero] at h
  exact h

#print axioms Action.factors_map_val
#print axioms Action.dstBank_out_eq_runPairs

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

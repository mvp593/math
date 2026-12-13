/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {K S M N : Type*} [Field K]
  [AddCommGroup S] [Module K S]
  [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- Index type of the clock-rows tensor basis: two clock coordinates in
`ZMod b` and one basis index from each tensor factor, associated as
`ιS × (ιM × ιN)` to match `S ⊗[K] (M ⊗[K] N)`. -/
abbrev ClockTensorIndex (b : ℕ) (ιS ιM ιN : Type*) : Type _ :=
  Σ _i : ZMod b, Σ _j : ZMod b, ιS × (ιM × ιN)

/-- Explicit basis of `ClockRows b (S ⊗[K] (M ⊗[K] N))` built from given
bases of the three factors: first tensor the bases (product index), then
take the Pi basis twice (sigma index over the two `ZMod b` clocks). -/
def clockTensorBasis {b : ℕ} [NeZero b] {ιS ιM ιN : Type*}
    (bS : Module.Basis ιS K S) (bM : Module.Basis ιM K M) (bN : Module.Basis ιN K N) :
    Module.Basis (ClockTensorIndex b ιS ιM ιN) K (ClockRows b (S ⊗[K] (M ⊗[K] N))) :=
  Pi.basis fun _ : ZMod b =>
    Pi.basis fun _ : ZMod b =>
      bS.tensorProduct (bM.tensorProduct bN)

/-- Dimension formula: `ClockRows b (S ⊗[K] (M ⊗[K] N))` has
`b * b * (dim S) * (dim M) * (dim N)` dimensions over `K`. -/
theorem finrank_clockRows_tensor {b : ℕ} (hb : 0 < b)
    [FiniteDimensional K S] [FiniteDimensional K M] [FiniteDimensional K N] :
    Module.finrank K (ClockRows b (S ⊗[K] (M ⊗[K] N))) =
      b * b * Module.finrank K S * Module.finrank K M * Module.finrank K N := by
  haveI : NeZero b := ⟨Nat.pos_iff_ne_zero.mp hb⟩
  let bS := Module.Free.chooseBasis K S
  let bM := Module.Free.chooseBasis K M
  let bN := Module.Free.chooseBasis K N
  haveI : Finite (Module.Free.ChooseBasisIndex K S) :=
    Module.Finite.finite_basis bS
  haveI : Finite (Module.Free.ChooseBasisIndex K M) :=
    Module.Finite.finite_basis bM
  haveI : Finite (Module.Free.ChooseBasisIndex K N) :=
    Module.Finite.finite_basis bN
  cases nonempty_fintype (Module.Free.ChooseBasisIndex K S)
  cases nonempty_fintype (Module.Free.ChooseBasisIndex K M)
  cases nonempty_fintype (Module.Free.ChooseBasisIndex K N)
  rw [Module.finrank_eq_card_basis (clockTensorBasis (b := b) bS bM bN),
    Module.finrank_eq_card_basis bS, Module.finrank_eq_card_basis bM,
    Module.finrank_eq_card_basis bN]
  simp [ClockTensorIndex, Fintype.card_sigma, Fintype.card_prod, ZMod.card b]
  ring

#print axioms finrank_clockRows_tensor

end
end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

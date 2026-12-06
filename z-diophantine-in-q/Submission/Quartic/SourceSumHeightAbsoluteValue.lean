/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightFinite
import Quartic.SourceSumHeightGlobal
import ZInQKernel.Multiplication.Local.Valuations

namespace Quartic

open ZInQ.Mult NumberField IsDedekindDomain Real WithZero

/-- Mathlib's finite-place logarithmic contribution agrees with the
    additive valuation height exponent used in the local calculation. -/
theorem sourcePosLog_finitePlace_eq {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) =
      Real.log (v.asIdeal.absNorm : ℝ) *
        (sourceFiniteHeightOrder (ordOf (v.valuation K)) x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, sourceFiniteHeightOrder, (ordOf (v.valuation K)).map_zero]
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((v.valuation K).ne_zero_iff.mpr hx),
    sourceFiniteHeightOrder, ordOf_apply _ hx, WithTop.untopD_coe, neg_neg]
  push_cast
  have hb : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [posLog_apply, log_zpow, mul_comm]
  rw [mul_max_of_nonneg _ _ (Real.log_nonneg hb.le), mul_zero]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

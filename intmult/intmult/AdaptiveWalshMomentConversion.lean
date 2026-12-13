/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralConvert
import AdaptiveWalshHermite

/-! The forward check conversion acts on Vandermonde moments, not on a
frequency-dependent selection of raw shift lanes. This keeps the number of
converted lanes independent of the number of active frequencies. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot.KernelPass OAI.LinearAlgebra.FiniteFourier Matrix
open scoped BigOperators

/-- Compress the shift bank to its first `s` moments at each ordinary record
address. Its coefficients do not depend on the frequency sign. -/
def walshMomentBank {A h R : ℕ} (s : ℕ) (ρ : Fin R → ℚ) (x : Bank A h R) : Bank A h s :=
  fun i addr => ∑ j, ρ j ^ i.val * x j addr

/-- Conversion of the ordinary moments supplies exactly the check vectors
`repairCheck ρ s *ᵥ x̂` at every frequency at once. -/
theorem walshMomentBank_convert {A h R : ℕ} (s : ℕ) (ρ : Fin R → ℚ) (x : Bank A h R)
    (i : Fin s) (addr : Addr A h) :
    (walshConversionPlan A s).applyAt h (walshMomentBank s ρ x) i addr =
      (repairCheck ρ s *ᵥ (fun j => walshCheckSample x j addr)) i := by
  simp only [walshConversionPlan_applyAt, walshCheckSample_eq_sum, walshMomentBank,
    Matrix.mulVec, dotProduct, repairCheck, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- Two ordinary banks give the two forward check blocks required by
`binaryHermiteCorrection`. If the first bank is the ordinary predictor
output, its converted values are `p * x̂` at each frequency. -/
theorem walshMomentBanks_hermite {A h R : ℕ} (s : ℕ) (ρ : Fin R → ℚ) (x px : Bank A h R)
    (p : Addr A h → Fin R → ℚ)
    (hp : ∀ addr j, walshCheckSample px j addr = p addr j * walshCheckSample x j addr)
    (addr : Addr A h) :
    ((fun i => (walshConversionPlan A s).applyAt h (walshMomentBank s ρ px) i addr),
      (fun i => (walshConversionPlan A s).applyAt h (walshMomentBank s ρ x) i addr)) =
    (repairCheck ρ s *ᵥ (p addr * (fun j => walshCheckSample x j addr)),
      repairCheck ρ s *ᵥ (fun j => walshCheckSample x j addr)) := by
  apply Prod.ext
  · funext i
    simp only [walshMomentBank_convert]
    congr 1
    funext j
    exact hp addr j
  · funext i
    exact walshMomentBank_convert s ρ x i addr

/-- Expand moment coefficients by the transpose of the check matrix after
inverse conversion. This is the ordinary-space bank whose spectral values
are the lifted coefficients required by the correction identity. -/
def walshMomentLift {A h R s : ℕ} (ρ : Fin R → ℚ) (a : Bank A h s) : Bank A h R :=
  fun j addr => ((repairCheck ρ s)ᵀ *ᵥ (fun i => a i addr)) j

theorem walshMomentLift_inverse {A h R s : ℕ} (ρ : Fin R → ℚ) (a : Bank A h s)
    (j : Fin R) (addr : Addr A h) :
    walshCheckSample (walshMomentLift ρ ((walshConversionPlan A s).applyAt h a)) j addr =
      ((repairCheck ρ s)ᵀ *ᵥ (fun i => a i addr)) j := by
  rw [walshConversionPlan_applyAt]
  have lift (u : Bank A h s) :
      walshCheckSample (walshMomentLift ρ u) j addr =
        ((repairCheck ρ s)ᵀ *ᵥ (fun i => walshCheckSample u i addr)) j := by
    simp only [walshCheckSample_eq_sum, walshMomentLift, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, repairCheck, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  rw [lift, walshCheckSample_involutive]

/-- The complete spectral correction identity with the checks supplied by
conversion of the ordinary moments. The support may vary arbitrarily with
`addr`; it is used only in the frequency-local solve. -/
theorem walshMomentBanks_correct {A h R s : ℕ} (ρ : Fin R → ℚ)
    (hinj : Function.Injective ρ) (x px : Bank A h R)
    (p : Addr A h → Fin R → ℚ) (z : Addr A h → ℚ)
    (hp : ∀ addr j, walshCheckSample px j addr = p addr j * walshCheckSample x j addr)
    (addr : Addr A h) {J : ℕ} (e : Fin J ↪ Fin R) (fit : J ≤ s)
    (hz : z addr ^ 2 = 1) (outside : ∀ j ∉ Set.range e, p addr j = z addr) (j : Fin R) :
    let H := repairCheck ρ s
    let checks :=
      ((fun i => (walshConversionPlan A s).applyAt h (walshMomentBank s ρ px) i addr),
        (fun i => (walshConversionPlan A s).applyAt h (walshMomentBank s ρ x) i addr))
    let t := binaryHermiteCorrection ρ (p addr) (z addr) e fit checks
    (p addr j - (2 : ℚ)⁻¹ * (p addr j ^ 3 - p addr j)) * walshCheckSample x j addr -
      p addr j * (Hᵀ *ᵥ t.1) j + (Hᵀ *ᵥ t.2) j = z addr * walshCheckSample x j addr := by
  dsimp only
  rw [walshMomentBanks_hermite s ρ x px p hp addr]
  exact binaryHermiteCorrection_correct ρ (p addr) hinj (z addr) hz (by norm_num)
    e fit outside (fun i => walshCheckSample x i addr) j

/-- Per label, the two forward and two inverse moment conversions are charged
at the check width, regardless of the sign pattern at each frequency. -/
theorem walshFourMomentConversions_calls (A k : ℕ) :
    (4 * (walshConversionPlan A (walshRepairChecks k)).calls) * walshQueryCount k ^ 3 ≤
      4 * A * walshShiftCount k := by
  rw [walshConversionPlan_calls, walshRepairChecks]
  calc
    _ = (4 * A) * ((walshShiftCount k / walshQueryCount k ^ 3) * walshQueryCount k ^ 3) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end AdaptiveTape

#print axioms AdaptiveTape.walshMomentBank_convert
#print axioms AdaptiveTape.walshMomentBanks_hermite
#print axioms AdaptiveTape.walshMomentLift_inverse
#print axioms AdaptiveTape.walshMomentBanks_correct
#print axioms AdaptiveTape.walshFourMomentConversions_calls
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

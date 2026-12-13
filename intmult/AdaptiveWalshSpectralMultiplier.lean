/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralConvert
import AdaptiveWalshMomentConversion
import AdaptiveWalshTapeRepairPredictors

/-!
# Which source carries `predictor ⊙ x`? An exact answer at the pinned addresses

The check-based repair solver consumes, at one address, the pair of check vectors
`(H *ᵥ (p * x), H *ᵥ x)` where `H = repairCheck ρ s` is the Vandermonde matrix on
the pinned nodes and `p : Fin w → ℚ` is the predictor
`generatedWalshRepairPredictorValue k sign`. The missing data of the lane is the
predictor-weighted family `p * x`.

This file settles *which source* produces it, by identity and at the actual pinned
semantic objects, and separates three routes.

* **§1 — a general address-dependent multiplier.** If the multiplier depended on
  the *address* (`p : Addr A h → ℚ`), then the source is
  `walshAddressScale p X = frequency (fun b x => p x * frequency X b x)`: an
  ordinary bank over the actual addressed rows, realizable by two pinned
  conversions and one multiply per (row, address)
  (`walshAddressScale_calls`), whose converted value at each actual address is
  exactly `p * x̂` (`walshAddressScale_check`). Viewed as a Walsh convolution the
  same source has in general *dense* support: its kernel is the normalized inverse
  transform of the multiplier at the combined address `t + u`
  (`walshMultiplierKernel_eq`). So the dense mathematical inverse of a general
  multiplier is *not* what a tape route needs — the two-conversion route is, and
  the convolution is only its expansion.
* **§2 — the pinned predictor does not depend on the address.**
  `generatedWalshRepairPredictorValue k sign : Fin (walshShiftCount k) → ℚ`
  carries no address argument at all. Hence the correct source is the *row-scaled*
  bank `walshRowScale p X`, and scaling commutes with the pinned conversion
  (`walshCheckSample_rowScale_comm`): a producer may scale before or after, and the
  constant-multiplier case of §1 collapses to plain row scaling
  (`walshAddressScale_constant`).
* **§3 — the exact identity the solver needs.** The pinned conversion of the
  Vandermonde moment bank of the row-scaled bank *is* the pair
  `(H *ᵥ (p * x̂), H *ᵥ x̂)` at every actual address, with **no hypothesis**
  (`walshMomentBank_checks_eq`, then the pinned instantiation
  `walshRepairChecks_source`). So the solver's two check vectors are genuine
  converted data — no `p ⊙ x` bank is assumed anywhere.

Nothing here assumes a conversion result: §1 and §3 are theorems about
`walshCheckSample` (`= frequency = walshConversionPlan.applyAt`), every sum runs
over the actual finite address range `Finset.univ : Finset (Addr A h)`, and the
sign ordering is the pinned one (`pairEntry` on the paired letters at each
component of each axis).
-/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.LinearAlgebra.FiniteFourier
open KernelNormalization Matrix SynchronizedPair
open scoped BigOperators

variable {A h n : ℕ}

/-- Scale the probe rows of a bank by a per-row rational. -/
def walshRowScale (p : Fin n → ℚ) (X : Bank A h n) : Bank A h n :=
  fun b => fun x => p b * X b x

/-! ## 1. A general address-dependent multiplier

The pinned conversion is an involution, so "convert, multiply in the converted
coordinates, convert back" is exactly the source whose converted values are the
multiplied converted values. -/

/-- **The source** for an address-dependent multiplier: convert, multiply, convert
back. It is an ordinary bank over the actual addressed rows. -/
def walshAddressScale (p : Addr A h → ℚ) (X : Bank A h n) : Bank A h n :=
  walshCheckSample (fun b x => p x * walshCheckSample X b x)

/-- **The converted value of the source is the multiplied converted value**, at
every actual address. -/
theorem walshAddressScale_check (p : Addr A h → ℚ) (X : Bank A h n) (b : Fin n)
    (row : Addr A h) :
    walshCheckSample (walshAddressScale p X) b row = p row * walshCheckSample X b row := by
  rw [walshAddressScale, walshCheckSample_involutive]

/-- **The same source as a dense Walsh convolution.** Every ordered pair of
addresses contributes, so this is the dense mathematical inverse of the
multiplier, not a sparse operation. -/
theorem walshAddressScale_convolution (p : Addr A h → ℚ) (X : Bank A h n) (b : Fin n)
    (t : Addr A h) :
    walshAddressScale p X b t
      = ∑ u, (∑ z, walshMatrix A h t z * walshMatrix A h z u * p z) * X b u := by
  have hL : walshAddressScale p X b t
      = ∑ z, ∑ u, walshMatrix A h t z * (p z * (walshMatrix A h z u * X b u)) := by
    rw [walshAddressScale, walshCheckSample_eq_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [walshCheckSample_eq_sum]
    simp only [Finset.mul_sum]
  have hR : (∑ u, (∑ z, walshMatrix A h t z * walshMatrix A h z u * p z) * X b u)
      = ∑ z, ∑ u, walshMatrix A h t z * (p z * (walshMatrix A h z u * X b u)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
  rw [hL, hR]

/-- The convolution kernel of the multiplier form. -/
def walshMultiplierKernel (p : Addr A h → ℚ) (t u : Addr A h) : ℚ :=
  ∑ z, walshMatrix A h t z * walshMatrix A h z u * p z

theorem walshAddressScale_kernel (p : Addr A h → ℚ) (X : Bank A h n) (b : Fin n)
    (t : Addr A h) :
    walshAddressScale p X b t = ∑ u, walshMultiplierKernel p t u * X b u :=
  walshAddressScale_convolution p X b t

/-! ### 1.1 The kernel is the inverse transform of the multiplier

The pinned entry is a normalized sign product (`prod_pairEntry_eq`) and the paired
sign is a character in its first letter, so a product of two entries is a
half-normalized character of the *sum* of the two addressed rows. -/

/-- The `±1` sign of an element of `ZMod 2` is additive: the two-element case
split is the whole content. -/
theorem zmodSign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℚ) else -1)
      = (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have ha : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
  have hb : b = ((b.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val b).symm
  have ha2 := ZMod.val_lt a
  have hb2 := ZMod.val_lt b
  rw [ha, hb]
  interval_cases a.val <;> interval_cases b.val <;> norm_num
  exact h2

/-- The paired sign is a character in its first letter. -/
theorem walshPairSign_add (u u' v : Fin 2 → ZMod 2) :
    walshPairSign (u + u') v = walshPairSign u v * walshPairSign u' v := by
  have hsum : ((u + u') 0 * v 0 + (u + u') 1 * v 1)
      = (u 0 * v 0 + u 1 * v 1) + (u' 0 * v 0 + u' 1 * v 1) := by
    simp only [Pi.add_apply, add_mul]
    ring
  unfold walshPairSign
  rw [hsum]
  exact zmodSign_add _ _

/-- The addressed sign is multiplicative in the first letter. -/
theorem walshAddressSign_add (y y' x : Addr A h) :
    walshAddressSign (y + y') x = walshAddressSign y x * walshAddressSign y' x := by
  unfold walshAddressSign
  have hstep : (∏ t, ∏ c, walshPairSign ((y + y') t c) (x t c))
      = ∏ t, ∏ c, (walshPairSign (y t c) (x t c) * walshPairSign (y' t c) (x t c)) := by
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun c _ => ?_
    rw [Pi.add_apply]
    exact walshPairSign_add (y t c) (y' t c) (x t c)
  rw [hstep]
  simp only [Finset.prod_mul_distrib]

/-- A product of two pinned entries is the half-normalized character of the sum of
the two addressed rows: the exact tensor form of the multiplier kernel. -/
theorem walshMatrix_mul_self_row (y x w : Addr A h) :
    walshMatrix A h y x * walshMatrix A h x w
      = (1 / 2 : ℚ) ^ (A * h) * walshMatrix A h (y + w) x := by
  have hs : walshAddressSign y x * walshAddressSign x w = walshAddressSign (y + w) x := by
    rw [walshAddressSign_comm x w, ← walshAddressSign_add]
  simp only [walshMatrix_eq_prod, prod_pairEntry_eq]
  calc (1 / 2 : ℚ) ^ (A * h) * walshAddressSign y x *
        ((1 / 2 : ℚ) ^ (A * h) * walshAddressSign x w)
      = (1 / 2 : ℚ) ^ (A * h) *
        ((1 / 2 : ℚ) ^ (A * h) * (walshAddressSign y x * walshAddressSign x w)) := by ring
    _ = (1 / 2 : ℚ) ^ (A * h) *
        ((1 / 2 : ℚ) ^ (A * h) * walshAddressSign (y + w) x) := by rw [hs]

/-- **The kernel is the inverse transform of the multiplier at the combined address
`t + u`.**  This is the exact "dense inverse" form: the kernel of the multiplier is
the (normalized) transform of `p` evaluated at `t + u`. -/
theorem walshMultiplierKernel_eq (p : Addr A h → ℚ) (t u : Addr A h) :
    walshMultiplierKernel p t u
      = (1 / 2 : ℚ) ^ (A * h) * ∑ z, walshMatrix A h (t + u) z * p z := by
  unfold walshMultiplierKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [walshMatrix_mul_self_row]
  ring

/-- The transform reading of the kernel: it is the converted value of `p` at the
combined address `t + u`. -/
theorem walshMultiplierKernel_transform (p : Addr A h → ℚ) (t u : Addr A h) :
    walshMultiplierKernel p t u
      = (1 / 2 : ℚ) ^ (A * h) *
        walshCheckSample (fun (_ : Fin 1) => p) (0 : Fin 1) (t + u) := by
  rw [walshMultiplierKernel_eq, walshCheckSample_eq_sum]

/-! ### 1.2 The sharp route and its cost

The two-conversion route needs `2 * R * A` child calls for an `R`-row bank
(`walshConversionPlan_calls`, twice) and one multiply per (row, address); the
convolution route needs every ordered pair of addresses.  Both are polynomial, but
only the first is used by the pinned pipeline. -/

/-- Two pinned conversions of a one-row bank: the child-call cost of §1's route. -/
theorem walshAddressScale_calls :
    (walshConversionPlan A 1).calls + (walshConversionPlan A 1).calls = 2 * (1 * A) := by
  rw [walshConversionPlan_calls]
  ring

/-- The converted value of the source at the pinned plan's own output. -/
theorem walshAddressScale_plan (p : Addr A h → ℚ) (X : Bank A h n) (b : Fin n)
    (row : Addr A h) :
    (walshConversionPlan A n).applyAt h (walshAddressScale p X) b row
      = p row * walshCheckSample X b row := by
  rw [walshConversionPlan_applyAt]
  exact walshAddressScale_check p X b row

/-! ## 2. The pinned predictor is a per-row scalar

`generatedWalshRepairPredictorValue k sign` is a `Fin (walshShiftCount k) → ℚ`
family with no address argument: the predictor lives on the frequency side, so the
source is the row-scaled live bank, not an address-space multiplier. -/

/-- The converted value of the row-scaled bank, componentwise. -/
theorem walshCheckSample_rowScale (p : Fin n → ℚ) (X : Bank A h n) (b : Fin n)
    (row : Addr A h) :
    walshCheckSample (walshRowScale p X) b row = p b * walshCheckSample X b row :=
  walshCheckSample_smul (p b) X b row

/-- **Scaling commutes with the pinned conversion.**  A producer may apply the
predictor before or after `walshConversionPlan`; both give the same check bank. -/
theorem walshCheckSample_rowScale_comm (p : Fin n → ℚ) (X : Bank A h n) :
    walshCheckSample (walshRowScale p X) = walshRowScale p (walshCheckSample X) := by
  funext b row
  exact walshCheckSample_rowScale p X b row

/-- **The address-dependent route of §1 collapses to row scaling for a constant
multiplier**: no convolution is ever needed.  This is the structural reason the
pinned predictor — which has no address argument — has a cheap source. -/
theorem walshAddressScale_constant (c : ℚ) (X : Bank A h n) :
    walshAddressScale (fun _ => c) X = walshRowScale (fun _ => c) X := by
  funext b row
  show walshCheckSample (fun b x => c * walshCheckSample X b x) b row
      = walshRowScale (fun _ => c) X b row
  rw [walshCheckSample_smul c (walshCheckSample X) b row, walshCheckSample_involutive]
  rfl

/-! ## 3. The exact identity the solver needs

Convert the Vandermonde moment bank of the **row-scaled** bank: the result is, at
every actual address, exactly the pair `(H *ᵥ (p * x̂), H *ᵥ x̂)` — the two check
vectors `binaryHermiteCorrection` takes. No hypothesis on `p` or `x`. -/

/-- **The pinned source identity.**  The converted moment bank of the row-scaled
live bank is the solver's pair of check vectors, at every actual address. -/
theorem walshMomentBank_checks_eq {R : ℕ} (s : ℕ) (ρ : Fin R → ℚ) (x : Bank A h R)
    (p : Fin R → ℚ) (addr : Addr A h) :
    ((fun i => (walshConversionPlan A s).applyAt h
        (walshMomentBank s ρ (walshRowScale p x)) i addr),
      (fun i => (walshConversionPlan A s).applyAt h (walshMomentBank s ρ x) i addr)) =
    ((repairCheck ρ s) *ᵥ (p * fun j => walshCheckSample x j addr),
      (repairCheck ρ s) *ᵥ (fun j => walshCheckSample x j addr)) :=
  walshMomentBanks_hermite s ρ x (walshRowScale p x) (fun _ j => p j)
    (fun addr j => walshCheckSample_rowScale p x j addr) addr

/-- The same identity written through `walshCheckSample`, so it composes with the
moment packet rather than with the plan. -/
theorem walshCheckSample_momentBank_checks {R : ℕ} (s : ℕ) (ρ : Fin R → ℚ)
    (x : Bank A h R) (p : Fin R → ℚ) (addr : Addr A h) :
    ((fun i => walshCheckSample (walshMomentBank s ρ (walshRowScale p x)) i addr),
      (fun i => walshCheckSample (walshMomentBank s ρ x) i addr)) =
    ((repairCheck ρ s) *ᵥ (p * fun j => walshCheckSample x j addr),
      (repairCheck ρ s) *ᵥ (fun j => walshCheckSample x j addr)) := by
  have key := walshMomentBank_checks_eq s ρ x p addr
  simp only [walshConversionPlan_applyAt] at key
  exact key

/-- **The pinned instantiation.**  With the repair solver's actual parameters —
nodes `ρ = id`, `s = walshRepairChecks k` moments, predictor
`generatedWalshRepairPredictorValue k sign` on the `walshShiftCount k` repair rows —
the converted moment bank of the predictor-scaled live bank *is* the solver's check
pair.  This is the exact ordinary-space source whose checked spectral moments equal
`predictor ⊙ x`. -/
theorem walshRepairChecks_source {A h : ℕ} (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (x : Fin (walshShiftCount k) → Addr A h → ℚ) (addr : Addr A h) :
    ((fun i => walshCheckSample
        (walshMomentBank (walshRepairChecks k) (fun j : Fin (walshShiftCount k) => (j.val : ℚ))
          (walshRowScale (generatedWalshRepairPredictorValue k sign) x)) i addr),
      (fun i => walshCheckSample
        (walshMomentBank (walshRepairChecks k) (fun j : Fin (walshShiftCount k) => (j.val : ℚ))
          x) i addr)) =
    (repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k) *ᵥ
        (generatedWalshRepairPredictorValue k sign * fun j => walshCheckSample x j addr),
      repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k) *ᵥ
        (fun j => walshCheckSample x j addr)) :=
  walshCheckSample_momentBank_checks (walshRepairChecks k)
    (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) x
    (generatedWalshRepairPredictorValue k sign) addr

/-- The `p ⊙ x` side of the pair: it is exactly the first `checks` component of
`binaryHermiteCorrection_correct`. -/
theorem walshRepairChecks_source_fst {A h k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (x : Fin (walshShiftCount k) → Addr A h → ℚ) (addr : Addr A h) :
    (fun i => walshCheckSample
        (walshMomentBank (walshRepairChecks k) (fun j : Fin (walshShiftCount k) => (j.val : ℚ))
          (walshRowScale (generatedWalshRepairPredictorValue k sign) x)) i addr)
      = (repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k) *ᵥ
        (generatedWalshRepairPredictorValue k sign * fun j => walshCheckSample x j addr)) :=
  congrArg Prod.fst (walshRepairChecks_source k sign x addr)

/-- The plain side of the pair: converting the unscaled moment bank gives
`H *ᵥ x̂` directly, with no scaling step at all. -/
theorem walshRepairChecks_source_snd {A h k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (x : Fin (walshShiftCount k) → Addr A h → ℚ) (addr : Addr A h) :
    (fun i => walshCheckSample
        (walshMomentBank (walshRepairChecks k) (fun j : Fin (walshShiftCount k) => (j.val : ℚ))
          x) i addr)
      = (repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k) *ᵥ
        (fun j => walshCheckSample x j addr)) :=
  congrArg Prod.snd (walshRepairChecks_source k sign x addr)

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedAction
import AdaptiveWalshAstraWeightedMoments
import AdaptiveWalshMomentConversion

/-! The exact target of each reached check row is H times the spectrum of
its *own* input. The incoming PX is already weighted. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private degree from AdaptiveWalshScheduledChecks
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {p : Parent}

def component (part : Bool) (z : ℂ) : ℝ := if part then z.re else z.im

def rational (part : Bool) (x : Record k) : ℚ :=
  if part then ((Grid.aspect x).re : ℚ) / 2 ^ fractionBits k
  else ((Grid.aspect x).im : ℚ) / 2 ^ fractionBits k

theorem rational_cast (part : Bool) (x : Record k) :
    (rational part x : ℝ) = component part (value k x) := by
  cases part <;> simp [rational,component,walshLiveSampleRecord_meaning,walshLiveSampleRecord_meaning_im]

theorem component_sum {ι : Type*} [Fintype ι] (part : Bool) (f : ι → ℂ) :
    component part (∑ i, f i) = ∑ i, component part (f i) := by
  cases part <;> simp [component,Complex.re_sum,Complex.im_sum]

theorem component_real (part : Bool) (s : ℝ) (z : ℂ) :
    component part ((s:ℂ) * z) = s * component part z := by
  cases part <;> simp [component]

theorem component_rat (part : Bool) (s : ℚ) (z : ℂ) :
    component part ((s:ℂ) * z) = (s:ℝ) * component part z := by
  simpa using component_real part (s:ℝ) z

theorem component_error (part : Bool) (y z : ℂ) :
    |component part y - component part z| ≤ ‖y-z‖ := by
  cases part
  · exact Complex.abs_im_le_norm (y-z)
  · exact Complex.abs_re_le_norm (y-z)

def spatial (part : Bool) (x : p.Bank) (a : Place p) :
    Bank (A p.k) (H p.k p.s) (walshShiftCount p.k) :=
  fun b u => rational part (x (slot (p := p) (a.1,u,a.2.2) b))

def spectral (part : Bool) (x : p.Bank) (a : Place p) (b : Shift p.k) : ℚ :=
  walshCheckSample (spatial part x a) b a.2.1

def exactCheck (part : Bool) (x : p.Bank) (a : Place p) (l : Check p.k) : ℚ :=
  (walshConversionPlan (A p.k) (walshRepairChecks p.k)).applyAt (H p.k p.s)
    (walshMomentBank (walshRepairChecks p.k) (fun b => (b.val : ℚ)) (spatial part x a)) l a.2.1

theorem exactCheck_eq (part : Bool) (x : p.Bank) (a : Place p) :
    exactCheck part x a = repairCheck (fun b : Shift p.k => (b.val:ℚ)) (walshRepairChecks p.k) *ᵥ
      spectral part x a := by
  funext l
  exact walshMomentBank_convert _ _ _ _ _

/-- Undo the degree compensation on the exact pre-conversion row. -/
theorem formed_target (part : Bool) (x : p.Bank) (a : Place p) (l : Check p.k) :
    (2:ℝ)^walshScaledScale p.k l.val * component part (idealFormed x (checkSlot a l)) =
      ((walshMomentBank (walshRepairChecks p.k) (fun b => (b.val:ℚ))
        (spatial part x a) l a.2.1 : ℚ) : ℝ) := by
  change _ * component part (store p (exactRow x) (checkSlot a l)) = _
  rw [store_at,exactRow,component_real,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
    component_sum,walshMomentBank,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h := component_rat part ((b.val:ℚ)^l.val) (value p.k (x (slot a b)))
  rw [gather,physical_slot,Rat.cast_mul,spatial,rational_cast]
  push_cast at h ⊢
  exact h

/-- The *same* ordinal is now spectral. The full exact product, rather
than a comparison to a different rounded order, supplies this target. -/
theorem serial_target (prog : p.Plans) (src : CoreSource)
    (hc : ∀ v ∈ p.serialChecks src, ChildAction p prog v)
    (part : Bool) (x : p.Bank) (a : Place p) (l : Check p.k) :
    (2:ℝ)^walshScaledScale p.k l.val * component part
      (op (p.serialVisitSegment prog src) (idealFormed x) (checkSlot a l)) =
        (exactCheck part x a l : ℝ) := by
  have hh := congrFun (serial_action prog src hc (idealFormed x) a.1.1 a.2.2 (a.1.2,l)) a.2.1
  change op (p.serialVisitSegment prog src) (idealFormed x) (checkSlot a l) = _ at hh
  rw [hh, Matrix.mulVec, dotProduct,component_sum, Finset.mul_sum,exactCheck,
    walshConversionPlan_applyAt,walshCheckSample_eq_sum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [spectrum_coeff,component_rat,Rat.cast_mul,mul_left_comm]
  exact congrArg (fun z : ℝ => (Plan.walshMatrix (A p.k) (H p.k p.s) a.2.1 u:ℝ) * z)
    (formed_target part x (a.1,u,a.2.2) l)

/-- Compensation at the reached solver sample, with no second rounding. -/
theorem sample_cast (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (part : Bool)
    (y : p.Bank) (a : Place p) (l : Check p.k) :
    (hermiteFractionValue (sample part y a l) : ℝ) =
      (2:ℝ)^walshScaledScale p.k l.val * component part (recordArray y (checkSlot a l)) := by
  have h := (scale_cap hlog l).2.2
  cases part
  · exact walshCompensatedSampleRecord_im h _
  · exact walshCompensatedSampleRecord_re h _

#print axioms exactCheck_eq
#print axioms formed_target
#print axioms serial_target
#print axioms sample_cast
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

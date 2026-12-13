/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedTarget
import AdaptiveWalshSolveDyadic
import AdaptiveWalshFitPredictorWidth

/-! Accuracy of the actual generated forward sweeps and serial visits at
every selected role and every frequency. The children supply an exact action
and a schedule, not a numerically correct oracle. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
noncomputable section
set_option maxHeartbeats 1000000

structure Geometry (p : Parent) (w B d : ℕ) : Prop where
  cutoff : 4076863488 ≤ Nat.clog 2 (2+p.k)
  width : p.s.w = componentBits p.k
  vol : extent p ≤ 2^(2*p.k)
  budget : Budget p.k w B (d+1)
  count : W p.k ^ 25 ≤ B

structure Children {p : Parent} (prog : p.Plans) (src : CoreSource) (w B d : ℕ) : Prop where
  certified : ∀ v ∈ p.serialChecks src, Certified (prog v) w B d
  act : ∀ v ∈ p.serialChecks src, ChildAction p prog v

variable {p : Parent} {w B d : ℕ} {prog gPx gX : p.Plans} {src : CoreSource}

def Small (x : p.Bank) := ∀ i, ‖value p.k (x i)‖ ≤ (2:ℝ)^(16*p.k)

def checked (prog : p.Programs) (src : CoreSource) (x : p.Bank) := converted prog src (formed x)

theorem geometry_length (h : Geometry p w B d) (src : CoreSource) :
    (p.serialChecks src).length ≤ B :=
  (p.serial_length_le src).trans ((trace_bound p).trans h.count)

theorem propagate {n : ℕ} (s : WalshTrajectorySegment n)
    (h : ‖op s‖ ≤ 1) (x y z : EuclideanSpace ℂ (Fin n)) {e f : ℝ}
    (hy : ‖y - op s x‖ ≤ e) (hz : ‖x - z‖ ≤ f) : ‖y - op s z‖ ≤ f + e := by
  have hi : ‖op s (x-z)‖ ≤ f :=
    ((op s).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans hz)
  have h' := (norm_add_le (op s (x-z)) (y - op s x)).trans (add_le_add hi hy)
  rw [map_sub, show op s x - op s z + (y - op s x) = y - op s z by abel] at h'
  exact h'

set_option maxHeartbeats 450000 in
/-- Expanded full-bank error, before any component is selected. -/
theorem checked_error (h : Geometry p w B d) (c : Children prog src w B d)
    (x : p.Bank) (hx : Small x) :
    ‖recordArray (checked (p.actions prog) src x) - op (p.serialVisitSegment prog src) (idealFormed x)‖ ≤
      Real.sqrt (extent p)*foldCharge p.k + eps p.k := by
  have hm := formed_norm_error h.cutoff h.vol x hx
  have hc := certified_visits (p := p) (prog := prog) (geometry_length h src) c.certified
  have hh := visits_output (p := p) (prog := prog) (geometry_length h src) c.certified h.budget h.vol (formed x) hm.1
  unfold checked converted Parent.serialVisitSegment
  have hw := propagate (chain (p.visitSegments prog (p.serialChecks src))) hc.contract
    (recordArray (formed x)) (recordArray ((p.serialChecks src).foldl (p.advance (p.actions prog)) (formed x)))
    (idealFormed x) (e := eps p.k) (f := Real.sqrt (extent p) * foldCharge p.k) hh.2.1 hm.2
  unfold chain at hw
  exact hw

/-- The actual production `walshPacketCheckEntry` read equals `sample`
(`packet_sample`). Its error is measured against unscaled, exact H-checks. -/
theorem check_accuracy (h : Geometry p w B d) (c : Children prog src w B d)
    (x : p.Bank) (hx : Small x) (part : Bool) (a : Place p) (l : Check p.k) :
    |(hermiteFractionValue (sample part (checked (p.actions prog) src x) a l) : ℝ) -
      (exactCheck part x a l : ℝ)| ≤ (3/4) * walshPinnedTarget p.k := by
  rw [sample_cast h.cutoff,← serial_target prog src c.act part x a l,← mul_sub,
    abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^walshScaledScale p.k l.val)]
  let z := recordArray (checked (p.actions prog) src x) - op (p.serialVisitSegment prog src) (idealFormed x)
  have hv : ‖z (checkSlot a l)‖ ≤ Real.sqrt (extent p)*foldCharge p.k + eps p.k :=
    (PiLp.norm_apply_le z _).trans (checked_error h c x hx)
  apply (mul_le_mul_of_nonneg_left ((component_error part _ _).trans hv) (by positivity)).trans
  have cap := scale_cap h.cutoff l
  have hb : (1:ℝ)*2^(walshScaledScale p.k l.val+2) ≤ 2^p.k := by
    rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) cap.2.1
  simpa only [one_mul,foldCharge,eps] using perDegree_sum_le_three_quarters h.budget.positive cap.1 (sqrt_le h.vol) hb

theorem check_dyadic (h : Geometry p w B d) (c : Children prog src w B d)
    (x : p.Bank) (hx : Small x) (part : Bool) (a : Place p) (l : Check p.k) :
    |hermiteFractionValue (sample part (checked (p.actions prog) src x) a l) - exactCheck part x a l| ≤
      1 / (2:ℚ)^(67*p.k) := by
  have h1 : (3/4:ℝ)*walshPinnedTarget p.k ≤ walshPinnedTarget p.k :=
    mul_le_of_le_one_left (by unfold walshPinnedTarget; positivity) (by norm_num)
  have he := (check_accuracy h c x hx part a l).trans h1
  unfold walshPinnedTarget at he
  rw [← Rat.cast_sub,← Rat.cast_abs] at he
  have hq : ((1 / (2:ℚ)^(67*p.k) : ℚ) : ℝ) = 1 / (2:ℝ)^(67*p.k) := by push_cast; rfl
  rw [← hq] at he
  exact_mod_cast he

def output (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2)
    (gPx gX : p.Programs) (px x : p.Bank) (a : Place p) :=
  solve part sign (checked gPx .checkPX px) (checked gX .checkX x) a

def actual (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2)
    (gPx gX : p.Programs) (px x : p.Bank) (a : Place p) :=
  correction sign (hermiteFractionValue ∘ sample part (checked gPx .checkPX px) a,
    hermiteFractionValue ∘ sample part (checked gX .checkX x) a)

def ideal (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2)
    (px x : p.Bank) (a : Place p) :=
  correction sign (exactCheck part px a,exactCheck part x a)

/-- Both outputs on either real or imaginary component, from the *same*
serial conversions for PX and X. No spectral-multiplier hypothesis is
needed to prove stability about these two incoming rounded banks. -/
theorem solve_accuracy (h : Geometry p w B d) (cp : Children gPx .checkPX w B d)
    (cx : Children gX .checkX w B d) (px x : p.Bank) (hp : Small px) (hx : Small x)
    (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2) (a : Place p) :
    let out := output part sign (p.actions gPx) (p.actions gX) px x a
    let y := actual part sign (p.actions gPx) (p.actions gX) px x a
    let z := ideal part sign px x a
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn y.1, List.ofFn y.2) ∧
      ∀ i, |y.1 i - z.1 i| ≤ 1 / (2:ℚ)^(58*p.k) ∧ |y.2 i - z.2 i| ≤ 1 / (2:ℚ)^(58*p.k) := by
  intro out y z
  have hw := walshPredictorBits_le_of_clog p.k ((show 256 ≤ 4076863488 by norm_num).trans h.cutoff)
  obtain ⟨h₁,h₂,he⟩ := solve_correct h.width part sign
    (checked (p.actions gPx) .checkPX px) (checked (p.actions gX) .checkX x) a
  exact ⟨h₁,h₂,he,generatedWalshCorrection_dyadic p.k sign hw h.cutoff
    (hermiteFractionValue ∘ sample part (checked (p.actions gPx) .checkPX px) a)
    (hermiteFractionValue ∘ sample part (checked (p.actions gX) .checkX x) a)
    (exactCheck part px a) (exactCheck part x a)
    (check_dyadic h cp px hp part a) (check_dyadic h cx x hx part a)⟩

#print axioms checked_error
#print axioms check_accuracy
#print axioms check_dyadic
#print axioms solve_accuracy
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeEstimate

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 1024

theorem part_le {k : ℕ} (i : Bool) (x : Record k) (y : ℂ) (q : ℚ)
    (e : (q : ℝ) = if i then y.im else y.re) :
    ‖(component i x : ℂ) - (q : ℂ)‖ ≤ ‖value k x - y‖ := by
  rw [← Rat.cast_sub,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,
    Rat.cast_sub,scheduledComponent_value,e]
  cases i
  · exact Complex.abs_re_le_norm (value k x - y)
  · exact Complex.abs_im_le_norm (value k x - y)

theorem mac_part {k : ℕ} (i : Bool) (q : ℚ) (x a : Record k)
    (h : ‖(q : ℂ) * value k x + value k a‖ ≤ (2:ℝ)^(24*k)) :
    ‖(component i (walshGrainMulAdd (exactFraction q) x a) : ℂ) -
      ((q * component i x + component i a : ℚ) : ℂ)‖ ≤ 1 / (2:ℝ)^(70*k) := by
  refine (part_le (k := k) i _ _ _ ?_).trans (scheduledPredictor_macDefect q x a (walshFixedPoint_headroom _ h))
  rw [Rat.cast_add,Rat.cast_mul,scheduledComponent_value,scheduledComponent_value,
    ← Complex.ofReal_ratCast]
  cases i <;> simp

variable {P : Parent} (v : View P) (s : Panel P)

def unitError (P : Parent) := Real.sqrt (Fintype.card (Addr (A P.k) (H P.k P.s))) * (1 / (2:ℝ)^(70*P.k))

def atView (x : Panel P) (z : Addr (A P.k) (H P.k P.s)) := x v.g v.t v.w v.b z

def Fits (n : ℕ) (a : Panel P) := ∀ z,
  ‖(numeratorCoeff P.k n : ℂ) * value P.k (atView v s z) + value P.k (atView v a z)‖ ≤ (2:ℝ)^(24*P.k)

def injected (n : ℕ) (a : Panel P) : Sheet P := fun w b z =>
  numeratorCoeff P.k n * extract v s w b z + extract v a w b z

theorem inject_gap (n : ℕ) (a : Panel P) (h : Fits v s n a) :
    gap v (injectR s n a) (injected v s n a) ≤ unitError P := by
  unfold gap unitError
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  exact sum_norm_sq_le_of_bound _ _ (by positivity) fun z =>
    mac_part v.part _ (atView v s z) (atView v a z) (h z)

theorem seed_gap (h : Fits v s (walshWindowDegree P.k) 0) :
    gap v (seedR s) (seedQ v s) ≤ unitError P := by
  have e : injected v s (walshWindowDegree P.k) 0 = seedQ v s := by
    funext w b z
    have hz : component (k := P.k) v.part 0 = 0 := by
      simp [component,Grid.aspect,Grid.lift]
    simp only [injected,seedQ,extract,Pi.zero_apply,hz,add_zero]
  rw [← e]; exact inject_gap v s _ _ h

variable (c : Calls P) (src : CoreSource)

theorem one_step (x : Panel P) (n : ℕ) (h : Fits v s n (sweep c src x n)) :
    gap v (stepR c src s x n) (stepQ (extract v s) (extract v x) n) ≤
      unitError P + gap v (sweep c src x n) (pencilQ (extract v x)) := by
  let y := sweep c src x n
  have e : vec (injected v s n y) v.w v.b - vec (stepQ (extract v s) (extract v x) n) v.w v.b =
      vec (extract v y) v.w v.b - vec (pencilQ (extract v x)) v.w v.b := by
    ext1 i
    simp only [vec,PiLp.sub_apply,up,injected,stepQ,Rat.cast_add]
    abel
  unfold gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vec (injected v s n y) v.w v.b) _).trans
    (add_le_add (inject_gap v s n y h) ?_)
  rw [e]

#print axioms seed_gap
#print axioms one_step
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

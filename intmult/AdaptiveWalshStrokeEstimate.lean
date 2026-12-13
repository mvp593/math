/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDefect
import AdaptiveWalshHornerWordBridge

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private numeratorCoeff predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private final_scale_bound from AdaptiveWalshRoundedHornerPrecision
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 1024
variable {P : Parent} (c : Calls P) (src : CoreSource) (s : Panel P)

def rad (k : ℕ) (δ E : ℝ) :=
  scheduledHornerBudget (walshQueryCount k) δ (scheduledDescending (walshWindowDegree k)) E

def Fenced (v : View P) (δ E : ℝ) :=
  Defects v c src s (seedR s) (scheduledDescending (walshWindowDegree P.k)) δ ∧
  gap v (seedR s) (seedQ v s) ≤ E

def numAt (v : View P) (z : Addr (A P.k) (H P.k P.s)) :=
  numeratorQ (extract v s) (numeratorCoeff P.k) (walshWindowDegree P.k) v.w v.b z

theorem num_error (v : View P) (z : Addr (A P.k) (H P.k P.s)) {δ E : ℝ}
    (e : Fenced c src s v δ E) :
    ‖(extract v (numeratorR c src s) v.w v.b z : ℂ) - (numAt s v z : ℂ)‖ ≤ rad P.k δ E := by
  have h := numerator_gap v c src s δ E e.1 e.2
  unfold gap at h
  exact (PiLp.norm_apply_le _ z).trans h

theorem phase_le (k : ℕ) (b : Fin (walshShiftCount k)) : ‖(predictorScale k b : ℂ)‖ ≤ 1 := by
  unfold predictorScale
  rw [Rat.cast_div,norm_div,Rat.cast_pow,norm_pow]
  simp only [Rat.cast_neg,Rat.cast_one,norm_neg,norm_one,one_pow,Rat.cast_natCast,Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos (walshWindowDegree k)) (by positivity)

theorem phase_error {k : ℕ} (b : Fin (walshShiftCount k)) (x : Record k)
    (hx : ‖value k x‖ ≤ (2:ℝ)^(24*k)) :
    ‖value k (walshGrainMulAdd (exactFraction (predictorScale k b)) x 0) -
      (predictorScale k b : ℂ) * value k x‖ ≤ 1 / (2:ℝ)^(70*k) := by
  have hz : value k (0 : Record k) = 0 := by
    unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
    simp
  have fit : ‖(predictorScale k b : ℂ) * value k x + value k (0 : Record k)‖ ≤ (2:ℝ)^(24*k) := by
    rw [hz,add_zero,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le k b)).trans hx
  simpa only [hz,add_zero] using scheduledPredictor_macDefect (predictorScale k b) x 0
    (walshFixedPoint_headroom _ fit)

variable (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Fin (walshShiftCount P.k))
    (z : Addr (A P.k) (H P.k P.s))

def idealAt (part : Bool) := walshFilmPredictor (extract ⟨g,t,part,w,b⟩ s) w b z

theorem predictor_error (x : P.Bank) {δ E : ℝ}
    (e : ∀ i, Fenced c src (read x) ⟨g,t,i,w,b⟩ δ E)
    (hx : ‖value P.k (numeratorR c src (read x) g t w b z)‖ ≤ (2:ℝ)^(24*P.k)) :
    ‖value P.k (read (predict c src x (ops P)) g t w b z) -
      ((idealAt (read x) g t w b z false : ℂ) + Complex.I * (idealAt (read x) g t w b z true : ℂ))‖ ≤
        1 / (2:ℝ)^(70*P.k) + (rad P.k δ E + rad P.k δ E) := by
  let v (i : Bool) : View P := ⟨g,t,i,w,b⟩
  let u := numeratorR c src (read x) g t w b z
  have ideal (i : Bool) : idealAt (read x) g t w b z i = predictorScale P.k b * numAt (read x) (v i) z := by
    unfold idealAt; rw [← predictor_exact]; rfl
  rw [predictor_reached,ideal,ideal,Rat.cast_mul,Rat.cast_mul,← mul_assoc Complex.I,
    mul_comm Complex.I (predictorScale P.k b : ℂ),mul_assoc,← mul_add]
  apply final_scale_bound (phase_error b u hx) _ (phase_le _ _)
  rw [value_eq_components,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add (num_error c src (read x) (v false) z (e false)) ?_)
  rw [norm_mul,Complex.norm_I,one_mul]
  exact num_error c src (read x) (v true) z (e true)

#print axioms predictor_error
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

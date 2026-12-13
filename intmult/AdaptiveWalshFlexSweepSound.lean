/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTurnFold

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film AstraWeighted Recenter
open private numeratorCoeff predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private final_scale_bound from AdaptiveWalshRoundedHornerPrecision
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 460000
variable {P : Parent} {o : Ops P} {ε : ℝ}

theorem scaled (x y : P.Bank) (fit : Quiet y (limit P.k))
    (h : ∀ v, gap v (read y) (numeratorQ (extract v (read x)) (numeratorCoeff P.k) (walshWindowDegree P.k)) ≤
      rad P.k (unitError P + errorPer P ε) (unitError P))
    (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Fin (walshShiftCount P.k))
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖value P.k (read (Phase.scale P y) g t w b z) -
      ((idealAt (read x) g t w b z false : ℂ) + Complex.I * (idealAt (read x) g t w b z true : ℂ))‖ ≤
      radius P (errorPer P ε) := by
  let v (i : Bool) : View P := ⟨g,t,i,w,b⟩
  let u := read y g t w b z
  have reached : read (Phase.scale P y) g t w b z =
      walshGrainMulAdd (exactFraction (predictorScale P.k b)) u 0 := by
    simp only [Film.read,Phase.scale,stripe_slot]; rfl
  have ideal (i : Bool) : idealAt (read x) g t w b z i = predictorScale P.k b * numAt (read x) (v i) z := by
    unfold idealAt; rw [← predictor_exact]; rfl
  have err (i : Bool) : ‖(component i u : ℂ) - (numAt (read x) (v i) z : ℂ)‖ ≤
      rad P.k (unitError P + errorPer P ε) (unitError P) :=
    (PiLp.norm_apply_le _ z).trans (h (v i))
  rw [reached,ideal,ideal,Rat.cast_mul,Rat.cast_mul,← mul_assoc Complex.I,
    mul_comm Complex.I (predictorScale P.k b : ℂ),mul_assoc,← mul_add,radius,two_mul]
  apply final_scale_bound (phase_error b u (fit (v false) w b z)) _ (phase_le _ _)
  rw [value_eq_components,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add (err false) ?_)
  rw [norm_mul,Complex.norm_I,one_mul]; exact err true

theorem SweepLaw.sound (law : SweepLaw o) : Sound o := by
  intro S C D ε F f enc c src x B hx fit pending
  obtain ⟨ok,bound,h⟩ := numerator_bound law f enc c src x (hx.strong fit) pending
  let y := resultBank o c src x
  have small : Quiet y (limit P.k) := fun v w b z => (Strong.small v _ bound w b z).trans f.finish
  refine ⟨ok,?_⟩
  intro a part b z
  have e := scaled x y small h a.1.1 a.2.2 a.1.2 b z
  rw [← read_part,← cast_gap]
  have sel (u : P.Bank) : spatial part u a b z = WalshGeneratedPhysical.component (!part)
      (read u a.1.1 a.2.2 a.1.2 b z) := by cases part <;> rfl
  rw [sel]
  refine (part_le _ _ _ _ ?_).trans e
  cases part <;> simp

#print axioms SweepLaw.sound
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

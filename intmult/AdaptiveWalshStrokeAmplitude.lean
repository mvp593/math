/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeReply
import AdaptiveWalshStrokePrefix
import AdaptiveWalshStrokeAlong

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open scoped Classical
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (prog : P.Programs) (src : CoreSource)

theorem part_norm {k : ℕ} (b : Bool) (x : Record k) : ‖(component b x : ℂ)‖ ≤ ‖value k x‖ := by
  simpa only [Rat.cast_zero,sub_zero] using part_le b x 0 0 (by simp)

theorem joint_norm {k : ℕ} (x : Record k) {R : ℝ} (h : ∀ b, ‖(component b x : ℂ)‖ ≤ R) :
    ‖value k x‖ ≤ 2*R := by
  rw [value_eq_components,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (h false) ?_)
  rw [norm_mul,Complex.norm_I,one_mul]; exact h true

theorem slice_norm (x : ChartBank P) {U : ℝ} (hu : 0 ≤ U)
    (h : ∀ z, ‖value P.k (x (v.g,z,v.t))‖ ≤ U) : ‖lineVec (slice v x)‖ ≤ lineCost P U := by
  unfold lineCost
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  exact sum_norm_sq_le_of_bound _ _ hu fun z => (part_norm v.part _).trans (h z)

def amplitude (P : Parent) (U L ε : ℝ) := 2 * (L * ε + lineCost P U)

theorem advance_range (r : Lane P.k) (l : List (Fin (A P.k))) (x : ChartBank P)
    {U L ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hl : (l.length : ℝ) ≤ L)
    (h : Replies prog x src r l ε) (hx : ∀ z, ‖value P.k (x (v.g,z,v.t))‖ ≤ U)
    (z : AstraWeighted.Address P) :
    ‖value P.k (advance prog src l r x (v.g,z,v.t))‖ ≤ amplitude P U L ε := by
  apply joint_norm
  intro b
  let u := {v with part := b}
  have e := chain_error u prog src r x l (chain_of_replies u prog x src r l h) 0
  have hz : lineVec (0 : Line P.k (H P.k P.s)) = 0 := by ext1; simp [lineVec,up]
  have zero : spineQ l (0 : Line P.k (H P.k P.s)) = 0 := by simp [spineQ]
  rw [zero,hz,sub_zero,sub_zero] at e
  exact (PiLp.norm_apply_le _ z).trans (e.trans (add_le_add
    (mul_le_mul_of_nonneg_right hl he) (slice_norm u x hu hx)))

variable (opsAt : WalshFilmLabel P.k → List (SourceOp (A P.k))) (d : ∀ w, Split (opsAt w))
    (x : Panel P)

def EachReply (ε : ℝ) := ∀ w b,
  Replies prog (lane (beforeR opsAt d x) w b) src (w,b) (sourceAxes (opsAt w)) ε

theorem along_range {U L ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε)
    (hl : ∀ w, ((sourceAxes (opsAt w)).length : ℝ) ≤ L)
    (h : EachReply prog src opsAt d x ε) (hx : SmallRows (x v.g v.t) U) :
    EachChain v prog src opsAt d x ε L ∧
    SmallRows (along prog src opsAt d x v.g v.t) (amplitude P U L ε) := by
  refine ⟨fun w b => ⟨chain_of_replies v prog _ src _ _ (h w b),hl w⟩,?_⟩
  intro w b z
  rw [along,act_norm]
  refine advance_range v prog src _ _ _ hu he (hl w) (h w b) ?_ _
  intro i
  rw [lane,beforeR,act_norm]
  exact hx w b _

#print axioms along_range
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

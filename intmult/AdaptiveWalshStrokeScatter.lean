/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSum

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private queries_eq queryWeight from AdaptiveWalshSharedPencil
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024

theorem mac_shift {k : ℕ} (j : Bool) (q : ℚ) (x a : Record k) (y : ℚ)
    (h : ‖(q : ℂ) * value k x + value k a‖ ≤ (2:ℝ)^(24*k)) :
    ‖(component j (walshGrainMulAdd (exactFraction q) x a) : ℂ) -
      ((component j a + q * y : ℚ) : ℂ)‖ ≤ 1 / (2:ℝ)^(70*k) +
      ‖(q : ℂ)‖ * ‖(component j x : ℂ) - (y : ℂ)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (mac_part j q x a h) ?_)
  rw [add_comm (component j a),Rat.cast_add,Rat.cast_add,add_sub_add_right_eq_sub,
    Rat.cast_mul,Rat.cast_mul,← mul_sub,norm_mul]

variable {P : Parent} (v : View P)

def lineCost (P : Parent) (ε : ℝ) := Real.sqrt (Fintype.card (Addr (A P.k) (H P.k P.s))) * ε

theorem gap_of_point (y : Panel P) (a : Sheet P) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ z, ‖(component v.part (atView v y z) : ℂ) - (a v.w v.b z : ℂ)‖ ≤ ε) :
    gap v y a ≤ lineCost P ε := by
  unfold gap lineCost
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  exact sum_norm_sq_le_of_bound _ _ he h

variable (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ) (i : Index P.k) (q : Query P.k)

def commonR :=
  let u : Panel P := fun g t => collect (rowAt i) q.1 q.2 (x g t)
  let y := advance (c (n,.prepare i.val q.1.val q.2)) src (sourceAxes (commonOpsAt P.k))
    (scratchLabel P.k,q.2) (lane u (scratchLabel P.k) q.2)
  (common_split P.k).wings.left.chart.act (fun z => y (v.g,z,v.t))

def commonIdeal := useQ (common_split P.k).wings (sumQ (rowAt i) q.1 (extract v x) q.2)

def factor {k : ℕ} (i : Index k) (q : Query k) :=
  queryWeight k q.2 (q.1.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inl (rowAt i)))

def ScatterFits (a : Panel P) := ∀ z,
  ‖(factor i q : ℂ) * value P.k (commonR v c src x n i q (endpoint q.1 v.w true z)) +
    value P.k (atView v a z)‖ ≤ (2:ℝ)^(24*P.k)

theorem visit_gap (a : Panel P) {ε : ℝ} (he : 0 ≤ ε) (fit : ScatterFits v c src x n i q a)
    (err : ∀ z, ‖(component v.part (commonR v c src x n i q z) : ℂ) - (commonIdeal v x i q z : ℂ)‖ ≤ ε) :
    gap v (visits c src x n i a q) (extract v a + entryQ (extract v x) i q) ≤
      lineCost P (1 / (2:ℝ)^(70*P.k) + ‖(factor i q : ℂ)‖ * ε) := by
  apply gap_of_point _ _ _ (by positivity)
  intro z
  have eq : atView v (visits c src x n i a q) z =
      if v.w ∈ chargedEndpoint (rowAt i) ∧ v.b = q.2 then
        walshGrainMulAdd (Lookup.chargedWord (rowAt i) (q.1.cast (queries_eq P.k)) q.2)
          (commonR v c src x n i q (endpoint q.1 v.w true z)) (atView v a z) else atView v a z := rfl
  rw [eq]
  simp only [Pi.add_apply,entryQ,queryQ]
  by_cases b : v.b = q.2
  · by_cases w : v.w ∈ chargedEndpoint (rowAt i)
    · rw [ite_eq_left ⟨w,b⟩,ite_eq_left b.symm,ite_eq_left w,Lookup.scatter]
      change ‖_ - ((component v.part (atView v a z) + _ * _ : ℚ) : ℂ)‖ ≤ _
      rw [b]
      exact (mac_shift v.part (factor i q) _ _ (commonIdeal v x i q (endpoint q.1 v.w true z)) (fit z)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (err _) (norm_nonneg _)))
    · simp [w,extract,atView,b] <;> positivity
  · simp [b,Ne.symm b,extract,atView] <;> positivity

#print axioms visit_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

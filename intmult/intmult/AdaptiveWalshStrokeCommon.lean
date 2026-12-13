/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeChain

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024

theorem signed_gap {k a h : ℕ} (s : Signed a) (j : Bool) (x : Addr a h → Record k)
    (y : Addr a h → ℚ) (z : Addr a h) :
    ‖(component j (s.act x z) : ℂ) - ((s.act y z : ℚ) : ℂ)‖ =
      ‖(component j (x (s.pull z)) : ℂ) - (y (s.pull z) : ℂ)‖ := by
  unfold Signed.act
  split
  · rfl
  · rw [neg_component,Rat.cast_neg,Rat.cast_neg,neg_sub_neg,norm_sub_rev]

variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)
    (i : Index P.k) (q : Query P.k)

def commonAxes (k : ℕ) := sourceAxes (commonOpsAt k)

def CommonChain (ε : ℝ) := Chain v (c (n,.prepare i.val q.1.val q.2)) src (scratchLabel P.k,q.2)
  (lane (collected x i q) (scratchLabel P.k) q.2) (commonAxes P.k) ε

theorem common_gap {ε : ℝ} (hf : GatherFits v x i q) (h : CommonChain v c src x n i q ε)
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖(component v.part (commonR v c src x n i q z) : ℂ) - (commonIdeal v x i q z : ℂ)‖ ≤
      (commonAxes P.k).length * ε := by
  let u := lane (collected x i q) (scratchLabel P.k) q.2
  have init : slice v u = (common_split P.k).wings.right.chart.act (sumQ (rowAt i) q.1 (extract v x) q.2) :=
    gather_eq v x i q hf
  unfold commonR commonIdeal useQ
  rw [signed_gap,← init]
  exact chain_point v _ _ _ u _ h _

def chargedCost (P : Parent) (B ε : ℝ) :=
  lineCost P (1 / (2:ℝ)^(70*P.k) + B * ((commonAxes P.k).length * ε))

theorem charged_gap (a : Panel P) {ε B : ℝ} (he : 0 ≤ ε)
    (hf : GatherFits v x i q) (h : CommonChain v c src x n i q ε)
    (fit : ScatterFits v c src x n i q a) (hb : ‖(factor i q : ℂ)‖ ≤ B) :
    gap v (visits c src x n i a q) (extract v a + entryQ (extract v x) i q) ≤ chargedCost P B ε := by
  refine (visit_gap v c src x n i q a (mul_nonneg (Nat.cast_nonneg _) he) fit
    (common_gap v c src x n i q hf h)).trans ?_
  unfold chargedCost lineCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))
    (Real.sqrt_nonneg _)

#print axioms charged_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

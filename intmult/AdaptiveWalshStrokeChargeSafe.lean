/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFreeSafe

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private queries_eq from AdaptiveWalshSharedPencil
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)
    (i : Index P.k) (q : Query P.k)

def sumPeak (k : ℕ) (U : ℝ) := (Gather.labels k).length * U

def commonPeak (P : Parent) (U ε : ℝ) := amplitude P (sumPeak P.k U) (32 * W P.k) ε

def visitPeak (P : Parent) (U ε : ℝ) := massBound P.k * commonPeak P U ε + 1

def CommonReplies (ε : ℝ) := Replies (c (n,.prepare i.val q.1.val q.2))
  (lane (collected x i q) (scratchLabel P.k) q.2) src (scratchLabel P.k,q.2) (commonAxes P.k) ε

theorem gather_range {U : ℝ} (hu : 0 ≤ U) (hx : Small v x U) (cap : sumPeak P.k U ≤ limit P.k) :
    GatherFits v x i q ∧ ∀ z, ‖value P.k ((collected x i q) v.g v.t (scratchLabel P.k) q.2 z)‖ ≤ sumPeak P.k U := by
  have step (z : AstraWeighted.Address P) :
      Grid.focus (componentBits P.k) ((operands v x i q z).map Grid.aspect).sum ∧
      ‖value P.k (operands v x i q z).sum‖ ≤ sumPeak P.k U := by
    have len : (operands v x i q z).length ≤ (Gather.labels P.k).length := by
      rw [operands,List.length_map,Gather.destinations]; exact List.length_filter_le ..
    have b : (operands v x i q z).length * U ≤ sumPeak P.k U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) hu
    have h := sum_range (operands v x i q z) U (by
      intro u h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact hx w q.2 _) (b.trans cap)
    exact ⟨h.1,h.2.trans b⟩
  refine ⟨fun z => (step z).1,?_⟩
  intro z
  simp only [collected,collect,and_self,ite_true,act_norm]
  exact (step _).2

theorem common_range {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (cap : sumPeak P.k U ≤ limit P.k) (rep : CommonReplies c src x n i q ε) :
    GatherFits v x i q ∧ CommonChain v c src x n i q ε ∧
    ∀ z, ‖value P.k (commonR v c src x n i q z)‖ ≤ commonPeak P U ε := by
  obtain ⟨g,u⟩ := gather_range v x i q hu hx cap
  refine ⟨g,chain_of_replies v _ _ _ _ _ rep,?_⟩
  have l : ((commonAxes P.k).length : ℝ) ≤ 32 * W P.k := by exact_mod_cast common_length P.k
  intro z
  rw [commonR,act_norm]
  exact advance_range v _ _ _ _ _ (by unfold sumPeak; positivity) he l rep u _

def VisitOK (a : Panel P) (ε : ℝ) := GatherFits v x i q ∧ CommonChain v c src x n i q ε ∧
  ScatterFits v c src x n i q a ∧ ‖(factor i q : ℂ)‖ ≤ massBound P.k

theorem visit_range {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (cap : sumPeak P.k U ≤ limit P.k) (rep : CommonReplies c src x n i q ε)
    (a : Panel P) (Y : ℝ) (ha : Small v a Y) (fit : Y + visitPeak P U ε ≤ limit P.k) :
    VisitOK v c src x n i q a ε ∧ Small v (visits c src x n i a q) (Y + visitPeak P U ε) := by
  obtain ⟨g,h,b⟩ := common_range v c src x n i q hu he hx cap rep
  have hem : massBound P.k * commonPeak P U ε + Y ≤ limit P.k := by
    unfold visitPeak at fit; linarith only [fit]
  have m w s z := mac_range _ _ _ (factor_le i q) (b (endpoint q.1 w true z)) (ha w s z) hem
  refine ⟨⟨g,h,fun z => (m v.w v.b z).1,factor_le i q⟩,?_⟩
  intro w s z
  change ‖value P.k (if w ∈ chargedEndpoint (rowAt i) ∧ s = q.2 then
    walshGrainMulAdd (Lookup.chargedWord (rowAt i) (q.1.cast (queries_eq P.k)) q.2)
      (commonR v c src x n i q (endpoint q.1 w true z)) (a v.g v.t w s z) else a v.g v.t w s z)‖ ≤ _
  split
  · rw [Lookup.scatter]
    exact (m w s z).2.trans (by unfold visitPeak; linarith)
  · exact (ha w s z).trans (le_add_of_nonneg_right (by
      unfold visitPeak commonPeak amplitude lineCost sumPeak massBound; positivity))

#print axioms visit_range
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeChartJobs
import AdaptiveWalshStrokePeaks

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 450000
variable {P : Parent} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) {ε : ℝ}

theorem common_of_fire (i : Index P.k) (q : Query P.k)
    (h : FireOK c src (n,.prepare i.val q.1.val q.2) ((ops P).gather i.val q.1.val q.2 x) ε) :
    CommonReplies c src (read x) n i q ε := by
  let w := scratchLabel P.k
  have eq : selectedChart P ((ops P).gather i.val q.1.val q.2 x) w q.2 =
      lane (collected (read x) i q) w q.2 := by
    funext ⟨g,z,t⟩
    exact congrFun (congrFun (congrFun (gather_slot i.val i.isLt q.1 q.2 x g t) w) q.2) z
  unfold CommonReplies
  rw [← eq]
  exact charged_jobs src _ c n i.val q.1.val q.2 h

theorem free_of_fire (f : Rect P.k)
    (h : FireOK c src (n,.source f) ((ops P).front f x) ε)
    (j : FireOK c src (n,.deliver f) ((ops P).middle f (fire c src (n,.source f) ((ops P).front f x))) ε) :
    FreeReplies c src (read x) n f ε := by
  let y := (ops P).front f x
  have eq (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) : selectedChart P y w s =
      lane (beforeR (srcOps f) (source_split f) (read x)) w s := by
    funext ⟨g,z,t⟩
    change read y g t w s z = _
    unfold y; simp only [ops,read_write]; rfl
  constructor
  · intro w s
    rw [← eq]; exact source_jobs src _ c n f h w s
  · let u := fire c src (n,.source f) y
    have fireEq : read u = run c src (n,.source f) (generatedSourceAxes f) (beforeR (srcOps f) (source_split f) (read x)) := by
      funext g t w s z
      have hs := source_fire src w s c y n f
      rw [eq] at hs; exact congrFun hs (g,z,t)
    intro w s
    have eq' : selectedChart P ((ops P).middle f u) w s =
        lane (beforeR (dstOps f) (target_split f) (mixed src (read x) c n f)) w s := by
      funext ⟨g,z,t⟩
      change read ((ops P).middle f u) g t w s z = _
      simp only [ops,read_write,fireEq]; rfl
    rw [← eq']; exact target_jobs src _ c n f j w s

#print axioms common_of_fire
#print axioms free_of_fire
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

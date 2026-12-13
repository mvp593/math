/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankFire

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ) (f : Rect P.k)

def deliveredInput := (ops P).middle f (fire c src (n,.source f) ((ops P).front f x))

theorem middle_chart (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) :
    selectedChart P (deliveredInput c src x n f) w s =
      lane (beforeR (dstOps f) (target_split f) (mixed src (read x) c n f)) w s := by
  let y := (ops P).front f x
  let u := fire c src (n,.source f) y
  have fireEq : read u = run c src (n,.source f) (generatedSourceAxes f) (beforeR (srcOps f) (source_split f) (read x)) := by
    funext g t v b z
    have hs := source_fire src v b c y n f
    rw [show selectedChart P y v b = _ from front_chart x f v b] at hs
    exact congrFun hs (g,z,t)
  funext ⟨g,z,t⟩
  change read ((ops P).middle f u) g t w s z = _
  simp only [ops,read_write,fireEq]; rfl

theorem clear_deliver (a : Enclosed P U D ε) (hx : Quiet x U)
    (source : Job.Close ε (firing c src (n,.source f) ((ops P).front f x)))
    (h : Pending D ε (firing c src (n,.deliver f) (deliveredInput c src x n f))) :
    Cleared D ε (firing c src (n,.deliver f) (deliveredInput c src x n f)) := by
  have lt (w : WalshFilmLabel P.k) : ((generatedTargetAxes f w).length : ℝ) ≤ axisBound P.k := by
    unfold axisBound; exact_mod_cast dst_length f w
  have ls (w : WalshFilmLabel P.k) : ((sourceAxes (srcOps f w)).length : ℝ) ≤ axisBound P.k := by
    unfold axisBound; exact_mod_cast src_length f w
  have r : EachReply (c (n,.source f)) src (srcOps f) (source_split f) (read x) ε := by
    intro w s
    rw [← front_chart]; exact source_jobs src _ c n f source w s
  simp only [firing,Tape.visits,req,List.map_flatMap,List.map_map,Function.comp_def,tag] at h ⊢
  refine clear_chart (c (n,.deliver f)) src (deliveredInput c src x n f) (generatedTargetAxes f)
    (scheduledFreeRoles P.k) (Finset.nodup_toList _) (peaks_nonneg P a.hu a.he).1 a.he lt a.deliver ?_ h
  rintro ⟨w,s⟩ _ ⟨g,z,t⟩
  let v : View P := ⟨g,t,false,w,s⟩
  have b := (along_range v _ src _ _ (read x) a.hu a.he ls r (hx v)).2
  have hu := a.hu
  have he := a.he
  have hs : 0 ≤ amplitude P U (axisBound P.k) ε := by unfold amplitude lineCost axisBound; positivity
  have m := (mix_range f _ hs b a.caps.middle).2
  rw [middle_chart,lane,beforeR,act_norm]
  exact m w s _

#print axioms clear_deliver
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

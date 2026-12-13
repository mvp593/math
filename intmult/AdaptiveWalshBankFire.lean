/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankChart
import AdaptiveWalshStrokeFireReplies

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 370000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ)

def firing (b : Block P.k) (y : P.Bank) := P.jobs (c b) (Tape.visits src (scheduledFreeRoles P.k) b) y

structure Enclosed (P : Parent) (U D ε : ℝ) : Prop where
  hu : 0 ≤ U
  he : 0 ≤ ε
  caps : Caps P U ε
  common : commonPeak P U ε ≤ D
  source : amplitude P U (axisBound P.k) ε ≤ D
  deliver : freePeak P U ε ≤ D

def Quiet (x : P.Bank) (U : ℝ) := ∀ v : View P, Small v (read x) U

theorem clear_common (i : Index P.k) (q : Query P.k) (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Pending D ε (firing c src (n,.prepare i.val q.1.val q.2) ((ops P).gather i.val q.1.val q.2 x))) :
    Cleared D ε (firing c src (n,.prepare i.val q.1.val q.2) ((ops P).gather i.val q.1.val q.2 x)) := by
  let w := scratchLabel P.k
  have hu := a.hu
  have l : ((commonAxes P.k).length : ℝ) ≤ 32 * W P.k := by exact_mod_cast common_length P.k
  have b : ∀ t, ‖value P.k (selectedChart P ((ops P).gather i.val q.1.val q.2 x) w q.2 t)‖ ≤ sumPeak P.k U := by
    rintro ⟨g,z,t⟩
    let v : View P := ⟨g,t,false,w,q.2⟩
    have eq := congrFun (congrFun (congrFun (gather_slot i.val i.isLt q.1 q.2 x g t) w) q.2) z
    exact (congrArg (fun y => ‖value P.k y‖) eq).le.trans
      ((gather_range v (read x) i q hu (hx v) a.caps.gather).2 z)
  simp only [firing,Tape.visits,req,chargedCommonRequests,List.map_map,Function.comp_def,tag] at h ⊢
  exact clear_block (c (n,.prepare i.val q.1.val q.2)) src (w,q.2) _ (commonAxes P.k)
    (by unfold sumPeak; positivity) a.he l a.common b h

variable (f : Rect P.k)

theorem front_chart (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) :
    selectedChart P ((ops P).front f x) w s = lane (beforeR (srcOps f) (source_split f) (read x)) w s := by
  funext ⟨g,z,t⟩
  change read ((ops P).front f x) g t w s z = _
  simp only [ops,read_write]; rfl

theorem clear_source (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Pending D ε (firing c src (n,.source f) ((ops P).front f x))) :
    Cleared D ε (firing c src (n,.source f) ((ops P).front f x)) := by
  have l (w : WalshFilmLabel P.k) : ((generatedSourceAxes f w).length : ℝ) ≤ axisBound P.k := by
    unfold axisBound; exact_mod_cast src_length f w
  simp only [firing,Tape.visits,req,List.map_flatMap,generatedSourceRequests,List.map_map,Function.comp_def,tag] at h ⊢
  refine clear_chart (c (n,.source f)) src ((ops P).front f x) (generatedSourceAxes f)
    (scheduledFreeRoles P.k) (Finset.nodup_toList _) a.hu a.he l a.source ?_ h
  rintro ⟨w,s⟩ _ ⟨g,z,t⟩
  rw [front_chart,lane,beforeR,act_norm]
  exact hx ⟨g,t,false,w,s⟩ w s _

#print axioms clear_common
#print axioms clear_source
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

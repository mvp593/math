/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankBlock
import AdaptiveWalshVisitCheckProjection

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitAxisProjection VisitCheckProjection
open AstraPredict AstraPredict.Pencil.Film
open private jobs_append from AdaptiveWalshAstraPredictOrder
open private miss from AdaptiveWalshStrokeProjection
open private serial_nodup degree_injective from AdaptiveWalshVisitCheckProjection
open private degree from AdaptiveWalshScheduledChecks
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {D ε U L : ℝ} (prog : p.Programs) (src : CoreSource) (x : p.Bank)

theorem clear_chart (axes : WalshFilmLabel p.k → List (Fin (A p.k))) (rs : List (Lane p.k))
    (nd : rs.Nodup) (hu : 0 ≤ U) (he : 0 ≤ ε) (hl : ∀ w, ((axes w).length:ℝ) ≤ L)
    (cap : amplitude p U L ε ≤ D)
    (hx : ∀ r ∈ rs, ∀ c, ‖value p.k (selectedChart p x r.1 r.2 c)‖ ≤ U)
    (h : Pending D ε (p.jobs prog (rs.flatMap (fun r => block (P := p) src (axes r.1) r)) x)) :
    Cleared D ε (p.jobs prog (rs.flatMap (fun r => block (P := p) src (axes r.1) r)) x) := by
  induction rs generalizing x with
  | nil => simp [Cleared,Parent.jobs]
  | cons r rs ih =>
    rw [List.flatMap_cons,jobs_append] at h ⊢
    obtain ⟨hr,nd⟩ := List.nodup_cons.mp nd
    refine (clear_block prog src r x _ hu he (hl _) cap (hx r List.mem_cons_self) h.split.1).append
      (ih _ nd ?_ h.split.2)
    intro t ht c
    rw [miss prog src axes t.1 t.2 r (by intro e; exact hr (e ▸ ht))]
    exact hx t (List.mem_cons_of_mem _ ht) c

theorem clear_serial (hu : 0 ≤ U) (he : 0 ≤ ε) (cap : amplitude p U (A p.k) ε ≤ D)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ U) (h : Pending D ε (p.jobs prog (p.serialChecks src) x)) :
    Cleared D ε (p.jobs prog (p.serialChecks src) x) := by
  let f : CheckLane p.k → Lane p.k := fun a => (a.1,degree a.2)
  have inj : Function.Injective f := fun a b e =>
    Prod.ext (Prod.mk.inj e).1 (degree_injective (Prod.mk.inj e).2)
  have eq : p.serialChecks src = ((serial p.k).map f).flatMap
      (fun r => block (P := p) src (List.finRange (A p.k)) r) := by
    rw [List.flatMap_map]; rfl
  rw [eq] at h ⊢
  exact clear_chart prog src x (fun _ => List.finRange (A p.k)) _ ((serial_nodup p.k).map inj)
    hu he (by simp) cap (fun _ _ _ => hx _) h

#print axioms clear_serial
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedAxis

/-! Repeated physical visits, in the actual order of the serial conversion.
Reversal is used in the algebraic matrix product only. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.NearSquareRoot PhysicalWalshNode KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitCheckProjection Matrix
open private degree axes_order_independent from AdaptiveWalshScheduledChecks
open private complexPlan_seq from AdaptiveWalshFreeSourceFactor
open private serial_nodup mem_serial from AdaptiveWalshVisitCheckProjection
open private oneRow_identity from OAI.Computability.NearSquareRoot.KernelPassAxes
noncomputable section
set_option maxHeartbeats 1200000

variable {p : Parent} (prog : p.Plans) (src : CoreSource)

def spectrum (p : Parent) := complexPlan (H p.k p.s) (fullConversion (List.finRange (A p.k)))

theorem spectrum_coeff (z u : Address p) :
    spectrum p z u = (Plan.walshMatrix (A p.k) (H p.k p.s) z u : ℂ) := by
  unfold spectrum complexPlan
  rw [fullConversion_correct]
  simp [oneRow,target,walshMatrix_eq_prod]

private theorem axes_on_aux (r : CheckLane p.k) (g : Fin (groups (W p.k) p.s))
    (t : Fin p.s.suff) (x : Vector p) (is : List (Fin (A p.k)))
    (hc : ∀ i ∈ is, ChildAction p prog (visit p src r i)) :
    slice ((is.reverse.map (visit p src r)).foldl (step prog) x) g t r =
      complexPlan (H p.k p.s) (fullConversion is) *ᵥ slice x g t r := by
  induction is with
  | nil =>
    have hi : complexPlan (H p.k p.s) (identity (A := A p.k)) = 1 := by
      unfold complexPlan
      rw [oneRow_identity]
      ext z u; by_cases h : z = u <;> simp [Matrix.one_apply,h]
    change slice x g t r = complexPlan _ identity *ᵥ slice x g t r
    rw [hi,Matrix.one_mulVec]
  | cons i is ih =>
    rw [List.reverse_cons,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,step_on prog _ g t src r i (hc i List.mem_cons_self),
      ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)),Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ slice x g t r)
      (complexPlan_seq _ (.child i) (fullConversion is)).symm

private theorem axes_on (r : CheckLane p.k) (g : Fin (groups (W p.k) p.s))
    (t : Fin p.s.suff) (x : Vector p)
    (hc : ∀ i, ChildAction p prog (visit p src r i)) :
    slice ((p.axes src (role r.1 (degree r.2))).foldl (step prog) x) g t r =
      spectrum p *ᵥ slice x g t r := by
  have h := axes_on_aux prog src r g t x (List.finRange (A p.k)).reverse (fun i _ => hc i)
  rw [List.reverse_reverse,axes_order_independent] at h
  exact h

private theorem axes_off {q r : CheckLane p.k} (g : Fin (groups (W p.k) p.s))
    (t : Fin p.s.suff) (hne : r ≠ q) (x : Vector p) :
    slice ((p.axes src (role q.1 (degree q.2))).foldl (step prog) x) g t r = slice x g t r := by
  change slice (((List.finRange (A p.k)).map (visit p src q)).foldl (step prog) x) g t r = _
  generalize List.finRange (A p.k) = is
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    exact step_off prog x g t src i hne

private theorem serial_aux (rs : List (CheckLane p.k)) (hn : rs.Nodup)
    (r : CheckLane p.k) (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (x : Vector p)
    (hc : ∀ i, ChildAction p prog (visit p src r i)) :
    slice ((rs.flatMap (fun q => p.axes src (role q.1 (degree q.2)))).foldl (step prog) x) g t r =
      if r ∈ rs then spectrum p *ᵥ slice x g t r else slice x g t r := by
  classical
  induction rs generalizing x with
  | nil => simp
  | cons q rs ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.foldl_append,ih ht]
    by_cases he : r = q
    · subst q
      rw [ite_eq_right hnot,ite_eq_left List.mem_cons_self,axes_on prog src r g t x hc]
    · rw [axes_off prog src g t he]
      simp only [List.mem_cons,he,false_or]

/-- All selected addresses of the *very same* plan on which we prove the
no-wrap and rounded error estimate. No equivalence of two differently
rounded recursions is assumed. -/
theorem serial_action (hc : ∀ v ∈ p.serialChecks src, ChildAction p prog v)
    (x : Vector p) (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (r : CheckLane p.k) :
    slice (op (p.serialVisitSegment prog src) x) g t r = spectrum p *ᵥ slice x g t r := by
  have hh (i : Fin (A p.k)) : ChildAction p prog (visit p src r i) := by
    apply hc
    exact List.mem_flatMap.mpr ⟨r,mem_serial r,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  have hv := serial_aux prog src (serial p.k) (serial_nodup p.k) r g t x hh
  rw [ite_eq_left (mem_serial r)] at hv
  have he : op (p.serialVisitSegment prog src) x = (p.serialChecks src).foldl (step prog) x := by
    refine (PlanRealizesProd.exactInterval_concatSegments_apply _ x).trans ?_
    rw [Parent.visitSegments,List.foldl_map]
    rfl
  rw [he]; exact hv

#print axioms spectrum_coeff
#print axioms serial_action
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

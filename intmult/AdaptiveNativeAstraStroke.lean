/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartAddressed
import AdaptiveNativeAstraMintRibbon
import AdaptiveNativeAstraMintBeat

/-! A single command across arbitrary plate families, with a possibly
noninjective packet projection.  Both the job data and all move choices
can vary at every occurrence of a packet. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec Layout
open NativeSite.AstraMint
open private fund from AdaptiveNativeAstraChartPlates
open private push from AdaptiveNativeAstraChartBare
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {I : Type}

structure Visits (D : Radices cutoff parameter) (i : I → WidePacket cutoff) where
  rows : (u : I) → List (Job (D.job (i u)))
  bound : ∀ u, (rows u).length ≤ 2 * N D (i u)

namespace Visits
variable {D : Radices cutoff parameter} {i : I → WidePacket cutoff} (p : Visits D i)

abbrev cost (i : I → WidePacket cutoff) (parameter : ℕ) (u : I) := Entry.scale parameter (i u) 100000
abbrev input (u : I) := (p.rows u).map emit
abbrev raw (u : I) := (p.input u).map bare
abbrev output (u : I) := (p.rows u).map (run (job_slack D (i u)))
abbrev calls (u : I) := Batch.calls (job_slack D (i u)) ((p.rows u).flatMap (demands (job_slack D (i u))))
abbrev steps (u : I) := ((p.rows u).flatMap Job.plan).length

def exec : FrameStage I (fun u => send (p.input u)) (fun u => send (p.output u)) where
  cmd := (pathMap (cutoff := cutoff) (parameter := parameter)).cmd
  calls u := (stage (job_slack D (i u))).calls (p.rows u)
  work u := (stage (job_slack D (i u))).work (p.rows u)
  cells u := (stage (job_slack D (i u))).cells (p.rows u)
  stack u := (stage (job_slack D (i u))).stack (p.rows u)
  run u := (stage (job_slack D (i u))).run (p.rows u)

theorem compiled : Ribbon (cost i parameter) p.input p.output p.calls := by
  have h : NativeAstraChart.Fits (cost i parameter)
      (fun u => p.exec.localCost u + size (p.input u) + size (p.output u)) := by
    obtain ⟨K,h⟩ := price_all (cutoff := cutoff) (parameter := parameter)
    refine ⟨K*37, fun u => (h _ (job_slack D (i u)) (p.rows u)).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    have h₁ := (Nat.mul_le_mul_right _ (p.bound u)).trans (fund D (i u))
    unfold cost; omega
  exact ⟨h.mono (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    h.mono (fun _ => Nat.le_add_left _ _),p.exec,fun _ => actual _ _,
    h.mono (fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩

theorem replicate_price (u : I) : (p.steps u+1)*size (compact (D.job (i u))) ≤
    2880*cost i parameter u := by
  have hs : p.steps u ≤ (p.rows u).length * a (D.job (i u)) := by
    unfold steps; generalize p.rows u = l
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul l.length,Nat.add_comm (_*_)]
      exact Nat.add_le_add d.small ih
  have hc := (compact_paid (job_slack D (i u))).trans (Nat.mul_le_mul_left _ (paid _))
  have hn : p.steps u+1 ≤ 2*N D (i u)*(a (D.job (i u))+1) := by
    have hh := hs.trans (Nat.mul_le_mul_right _ (p.bound u))
    have hp := positive D (i u); rw [Nat.mul_add _ _ 1,Nat.mul_one]; omega
  refine (Nat.mul_le_mul hn hc).trans ?_
  have eq (x y z : ℕ) : x*y*(80*z) = 80*(x*(y*z)) := by ac_rfl
  rw [eq]; exact (Nat.mul_le_mul_left _ (fund D (i u))).trans (le_of_eq (Nat.mul_assoc 80 36 _).symm)

private theorem build {e : I → ℕ} {m : I → Radices.Meta} {x : I → List Bare}
    {y : I → List wire} {n : I → ℕ} {z : I → Compact}
    (hx : NativeAstraChart.Fits e (fun u => size (x u)))
    (hn : ∀ u, (slotsOf (x u)).length = n u)
    (hz : Pass e m z) (hp : NativeAstraChart.Fits e (fun u => (n u+1)*size (z u)))
    (he : ∀ u, attachAll (List.replicate (n u) (z u),x u) = y u) :
    Pass e (fun u => (m u,x u)) y := by
  let a := fun u => (m u,x u)
  have h : NativeAstraChart.Fits e (fun u => size (a u)) :=
    (hz.counts.1.add hx).succ.mono (fun u => (size_prod _).le)
  have hu : Pass e a x := Pass.easy h _ Easy.snd
  have ht : Pass e a m := Pass.easy h _ Easy.fst
  have hs : Pass e a (fun u => tally (n u)) :=
    ((hu.post slotsOf slots_easy).post ruler (by fun_prop)).eq
      (fun u => by rw [← recover_tally (ruler _),Code.ruler_length,hn])
  exact (((duplicate hs (ht.trans hz) hp).pair hu).post attachAll attachAll_easy).eq he

theorem addressed : Ribbon (cost i parameter) (fun u => (D.context (i u),p.raw u)) p.output p.calls := by
  have hs : ∀ u, (slotsOf (p.raw u)).length = p.steps u := by
    intro u; simp only [raw,input,push,List.length_map,steps]
  have hz : Pass (cost i parameter) (fun u => D.context (i u)) (fun u => compact (D.job (i u))) :=
    BoundedTask.on (Setup.compact_pass D) i
  have hp : NativeAstraChart.Fits (cost i parameter) (fun u => (p.steps u+1)*size (compact (D.job (i u)))) :=
    ⟨2880,fun u => (p.replicate_price u).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact p.compiled.load (build (Pass.easy p.compiled.start _ bare_easy.mapping).counts.2 hs hz hp
    (fun u => attachAll_eq (p.rows u)))

theorem ribbon (e : ℕ) : Ribbon (fun u => ReadyMint.budget parameter e (i u))
    (fun u => (D.context (i u),p.raw u)) p.output p.calls :=
  p.addressed.reprice ((NativeAstraChart.Fits.budget _).mono (fun u => ReadyMint.grow e (i u)))

#print axioms compiled
#print axioms addressed
#print axioms ribbon
end Visits
end
end AdaptiveTape.NativeAstraChart.Slab.Walk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

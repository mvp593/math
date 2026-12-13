/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictRoute

/-! A predictor pass exposed as a plain bank API: input consists of wire
and one bank; output consists of one bank. Empty spectator setup and
release are real commands. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter AdaptiveWalshVisitSpace Tape
open private paid from AdaptiveWalshAstraPredictOpen
noncomputable section
set_option maxHeartbeats 1200000

abbrev Row := List Dusk.Pair
abbrev Input := Header.Wire × Row

def request (p : Parent) (x : p.Bank) : Input := (Mint.wire p,p.words x)
def empty (p : Parent) (x : p.Bank) : State p := (x,Tree.atom false)

def image (p : Parent) (d : Driver p) (src : CoreSource) (x : p.Bank) : p.Bank :=
  (result p d src (empty p x)).1

def jobs (p : Parent) (d : Driver p) (src : CoreSource) (x : p.Bank) :=
  reachedJobs p d src (empty p x)

theorem jobs_ordered (p : Parent) (d : Driver p) (src : CoreSource) (x : p.Bank) :
    (jobs p d src x).map Job.p = (p.predictorVisits src).map p.site := orderedJobs _ _ _ _

variable {I : Type} {P : I → Parent}

theorem wire_light (P : I → Parent) : Light P (fun i => Mint.wire (P i)) := by
  obtain ⟨j,C,h⟩ := Mint.wire_dom
  refine ⟨1,?_⟩
  filter_upwards [paid C j] with k fund i g
  rw [one_mul]
  exact (h (⟨P i,g.width,g.high⟩,.input)).trans (fund _ g.eq g.low)

theorem row_light (P : I → Parent) (x : (i : I) → (P i).Bank) : Light P (fun i => (P i).words (x i)) :=
  ⟨1,Eventually.of_forall fun _ i _ => (P i).words_le _ |>.trans (one_mul _).symm.le⟩

theorem request_light (P : I → Parent) (x : (i : I) → (P i).Bank) :
    Light P (fun i => request (P i) (x i)) := (wire_light P).pair (row_light P x)

def ReadyAt (p : Parent) (op : Cmd) (L : ℕ) (d : Driver p) (src : CoreSource) (x : p.Bank) : Prop :=
  Locals p d src op L (empty p x)

private def attach (a : Input) : Header.Wire × Row × Tree := (a.1,a.2,.atom false)

private theorem attach_easy : Easy attach := by
  exact Easy.fst.pair (Easy.snd.pair (Easy.const (Tree.atom false)))

private def out (p : Parent) (s : State p) : Row × Tree := (p.words s.1,s.2)
private theorem out_count (p : Parent) (s : State p) : size (out p s) = (packed p s).count := rfl
private theorem out_send (p : Parent) (s : State p) : send (out p s) = packed p s := rfl

private theorem payload (P : I → Parent) (op : Cmd) (L : ℕ) (d : (i : I) → Driver (P i))
    (src : CoreSource) (x : (i : I) → (P i).Bank)
    (ok : ∀ i, ReadyAt (P i) op L (d i) src (x i)) :
    Pipe P (fun i => attach (request (P i) (x i)))
      (fun i => out (P i) (result (P i) (d i) src (empty (P i) (x i))))
      (fun i => jobs (P i) (d i) src (x i)) := by
  obtain ⟨cmd,B,h⟩ := execute op L
  refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k run i g
  rw [out_send,jobs]
  intro body env time S child r b hr
  rw [Tape.jobs_length]
  exact run (P i) g.eq g.width g.low g.high (d i) src (empty (P i) (x i)) (ok i) body env time S child r b hr

theorem predictor (P : I → Parent) (op : Cmd) (L : ℕ) (d : (i : I) → Driver (P i))
    (src : CoreSource) (x : (i : I) → (P i).Bank)
    (ok : ∀ i, ReadyAt (P i) op L (d i) src (x i)) :
    Pipe P (fun i => request (P i) (x i))
      (fun i => (P i).words (image (P i) (d i) src (x i)))
      (fun i => jobs (P i) (d i) src (x i)) := by
  have hh : Light P (fun i => out (P i) (result (P i) (d i) src (empty (P i) (x i)))) := by
    refine ⟨L,Eventually.of_forall ?_⟩
    intro k i _
    rw [out_count]
    exact (Locals.endpoints (ok i)).2
  have t := payload P op L d src x ok
  have u := (t.before (Pipe.easy (request_light P x) attach_easy)).after (Pipe.easy hh Easy.fst)
  simp only [out] at u
  unfold image
  exact u

#print axioms payload
#print axioms predictor
#print axioms jobs_ordered
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

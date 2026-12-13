/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictInstall
import AdaptiveWalshAstraPredictSpend
import AdaptiveWalshAstraPredictPath

/-! Substitute actual sparse scalar markers in the bank-to-bank predictor
and retain exactly the open-pipe costs and the original job families. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route.Scalar
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Filter Tape
open private attach attach_easy out out_count out_send from AdaptiveWalshAstraPredictPredictor
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

def Needs (p : Parent) (op : Cmd) (L : ℕ) (d : Driver p) (src : CoreSource) (x : p.Bank) :=
  Horner.Required p d src op L (empty p x)

variable {I : Type} (P : I → Parent)

theorem predictorTo (op : Cmd) (L : ℕ) (d : (i : I) → Driver (P i)) (src : CoreSource)
    (x y : (i : I) → (P i).Bank) (ok : ∀ i, Needs (P i) op L (d i) src (x i))
    (e : ∀ i, image (P i) (d i) src (x i) = y i) :
    Pipe P (fun i => request (P i) (x i)) (fun i => (P i).words (y i))
      (fun i => jobs (P i) (d i) src (x i)) := by
  obtain ⟨u,U,installed⟩ := Horner.install op L
  obtain ⟨cmd,B,h⟩ := Credit.execute u U
  let ends i := result (P i) (d i) src (empty (P i) (x i))
  have payload : Pipe P (fun i => attach (request (P i) (x i)))
      (fun i => out (P i) (ends i)) (fun i => jobs (P i) (d i) src (x i)) := by
    refine ⟨cmd,B,?_⟩
    filter_upwards [installed,h] with k inst run i g
    rw [out_send,jobs]
    intro body env time S child r b hr
    rw [Tape.jobs_length]
    exact run (P i) g.eq g.width g.low g.high (d i) src _ (inst _ g _ _ _ (ok i)) body env time S child r b hr
  have light : Light P (fun i => out (P i) (ends i)) := by
    refine ⟨U,?_⟩
    filter_upwards [installed] with k inst i g
    rw [out_count]
    exact (Credit.Locals.endpoints (inst _ g _ _ _ (ok i))).2
  have z := (payload.before (Pipe.easy (request_light P x) attach_easy)).after (Pipe.easy light Easy.fst)
  have f (i : I) : (out (P i) (ends i)).1 = (P i).words (y i) := congrArg (P i).words (e i)
  simp only [f] at z
  exact z

structure Arithmetic {p : Parent} (a : Path p) (op : Cmd) (L : ℕ) : Prop where
  one : Needs p op L a.first .input a.x
  two : Needs p op L a.second .px a.px
  three : Needs p op L a.third .ppx a.ppx
  four : Needs p op L a.fourth .z a.z

#print axioms predictorTo
end
end AdaptiveTape.SharedExecution.AstraPredict.Route.Scalar
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

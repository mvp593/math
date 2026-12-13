/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictWrap

/-! Shape-independent chronological numerator recurrence. Only reached
rectangle sweeps are assumed; they receive the actual preceding rounded
Horner result, never a family of independent source or total banks. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Forecast
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Route
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable (p : Parent) (d : Driver p) (src : CoreSource) (op : Cmd) (L : ℕ) (saved : p.Bank)

inductive Numerator : List ℕ → p.Bank → p.Bank → Prop
  | nil (x : p.Bank) : Numerator [] x x
  | cons {n ds x total out} : Rectangles p d src op L saved n x total →
      Numerator ds (inject p n saved total) out → Numerator (n :: ds) x out

def Predicts (y : p.Bank) := ∃ out, Numerator p d src op L saved
  (scheduledDescending (walshWindowDegree p.k)) (seed p saved) out ∧ Phase.scale p out = y

variable (hw : p.s.w = componentBits p.k) (high : count (A p.k) p.s ≤ 2^(2*p.k))
include hw high

theorem sweep {n : ℕ} {x total : p.Bank} (hn : n ≤ walshWindowDegree p.k)
    (r : Rectangles p d src op L saved n x total) :
    Run p (wrap p saved d) src op L (Tape.pass p.k n) (single p saved x) (single p saved (inject p n saved total)) := by
  let f : Horner.Frame := ⟨⟨p,hw,high,n,hn⟩,x,saved,total⟩
  have head : Run p (wrap p saved d) src op L [(n,.pencil)] (single p saved x) (double p saved x (init p x)) :=
    Run.singleton rfl rfl (.scalar .beginPass f)
  have last : Run p (wrap p saved d) src op L [(n,.horner)] (double p saved x total)
      (single p saved (inject p n saved total)) := Run.singleton rfl rfl (.scalar .inject f)
  rw [pass_split]
  exact (head.add (rectangles p d src op L saved r)).add last

theorem inductionRun {ns : List ℕ} {x y : p.Bank} (r : Numerator p d src op L saved ns x y)
    (bound : ∀ n ∈ ns, n ≤ walshWindowDegree p.k) :
    Run p (wrap p saved d) src op L (ns.flatMap (Tape.pass p.k)) (single p saved x) (single p saved y) := by
  induction r with
  | nil => exact Run.nil
  | cons h _ ih =>
    rw [List.flatMap_cons]
    exact (sweep p d src op L saved hw high (bound _ List.mem_cons_self) h).add
      (ih (fun n hn => bound n (List.mem_cons_of_mem _ hn)))

theorem run {y : p.Bank} (r : Predicts p d src op L saved y) :
    Run p (wrap p saved d) src op L (Tape.plan p.k) (empty p saved) (empty p y) := by
  obtain ⟨out,h,rfl⟩ := r
  have first : Run p (wrap p saved d) src op L [(walshWindowDegree p.k,.start)]
      (empty p saved) (single p saved (seed p saved)) :=
    Run.singleton rfl rfl (.scalar .seed ⟨⟨p,hw,high,_,le_rfl⟩,saved,saved,saved⟩)
  have last : Run p (wrap p saved d) src op L [(0,.finish)]
      (single p saved out) (empty p (Phase.scale p out)) :=
    Run.singleton rfl rfl (.final ⟨p,hw,high,out,saved⟩)
  have mid := inductionRun p d src op L saved hw high h (fun n hn => by
    rw [scheduledDescending_eq,List.mem_reverse,List.mem_range] at hn; exact hn.le)
  exact (first.add mid).add last

theorem realize {y : p.Bank} (r : Predicts p d src op L saved y) :
    Phase.Remaining p (wrap p saved d) src op L (empty p saved) ∧
    image p (wrap p saved d) src saved = y := by
  have z := run p d src op L saved hw high r
  exact ⟨z.applied,congrArg Prod.fst z.out⟩

#print axioms run
#print axioms realize
end
end AdaptiveTape.SharedExecution.AstraPredict.Forecast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

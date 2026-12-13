/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictEnrich
import AdaptiveWalshAstraPredictForecast

/-! No choice of reached Horner rows. For each record bank, evaluate the
actual descriptor sweeps including the child updates, then use their live
output as the next total. The only value invariant on the fallback is that
it restores its pair of parked banks at the end of the current sweep. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Lookup
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Forecast
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable (p : Parent) (d : Driver p) (src : CoreSource) (saved : p.Bank)

def start (x : p.Bank) := Forecast.double p saved x (Forecast.init p x)

def sweep (x : p.Bank) (n : ℕ) := (Forecast.body p.k n).foldl (Tape.next p (Forecast.wrap p saved d) src) (start p saved x)

def advance (x : p.Bank) (n : ℕ) := Forecast.inject p n saved (sweep p d src saved x n).1

def evaluate := Phase.scale p ((scheduledDescending (walshWindowDegree p.k)).foldl
  (advance p d src saved) (Forecast.seed p saved))

def occurs : List ℕ → p.Bank → List (ℕ × p.Bank)
  | [],_ => []
  | n :: ns,x => (n,x) :: occurs ns (advance p d src saved x n)

def stages := occurs p d src saved (scheduledDescending (walshWindowDegree p.k)) (Forecast.seed p saved)

def markers (x : p.Bank) (n : ℕ) := turns p (Forecast.wrap p saved d) src (Forecast.body p.k n) (start p saved x)

structure Legal (op : Cmd) (L : ℕ) : Prop where
  parked : ∀ w ∈ stages p d src saved,
    (sweep p d src saved w.2 w.1).2 = send (p.words w.2,p.words saved)
  ordinary : ∀ w ∈ stages p d src saved, ∀ u ∈ markers p d src saved w.2 w.1,
    Enriched op L p u.1 (packed p u.2) (packed p (d.work u.1 u.2))

private theorem restore {x z : p.Bank} (state : State p) (h : state.2 = send (p.words z,p.words x)) :
    state = Forecast.double p x z state.1 := Prod.ext rfl h

private theorem in_plan {n : ℕ} (hn : n ∈ scheduledDescending (walshWindowDegree p.k))
    {b : Block p.k} (hb : b ∈ Forecast.body p.k n) : b ∈ plan p.k := by
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨n,hn,?_⟩
  rw [pass_split]
  exact List.mem_append_left _ (List.mem_append_right _ hb)

/-- One uniform command and one rate constant for every driver, source,
parent and reached bank. The exposed local inputs are the original mark,
selected descriptor, signed scatter weight, free weight and sign table. -/
theorem interpreter (op : Cmd) (L : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ p : Parent, Good p p.k → ∀ (d : Driver p) (src : CoreSource) (x : p.Bank),
      Legal p d src x op L → Predicts p d src cmd K x (evaluate p d src x) := by
  obtain ⟨cmd,K,applyOp⟩ := compile op L
  refine ⟨cmd,K,?_⟩
  intro p g d src x law
  have recur (ns : List ℕ) (z : p.Bank)
      (hn : ∀ n ∈ ns, n ∈ scheduledDescending (walshWindowDegree p.k))
      (hs : ∀ w ∈ occurs p d src x ns z, w ∈ stages p d src x) :
      Numerator p d src cmd K x ns z (ns.foldl (advance p d src x) z) := by
    induction ns generalizing z with
    | nil => exact .nil z
    | cons n ns ih =>
      have mem := hs (n,z) (by rw [occurs]; exact List.mem_cons_self)
      have recut : Rectangles p d src cmd K x n z (sweep p d src x z n).1 := by
        have restored := restore p (x := x) (z := z) (sweep p d src x z n) (law.parked (n,z) mem)
        refine ⟨restored,?_⟩
        intro u hu
        have h := List.mem_map_of_mem (f := Prod.fst) hu
        rw [project] at h
        exact applyOp p g _ (in_plan p (hn _ List.mem_cons_self) h) _ _ (law.ordinary (n,z) mem u hu)
      exact .cons recut (ih (advance p d src x z n) (fun n hn' => hn _ (List.mem_cons_of_mem _ hn'))
        (fun w hw => hs _ (List.mem_cons_of_mem _ hw)))
  exact ⟨_,recur (scheduledDescending (walshWindowDegree p.k)) (Forecast.seed p x) (fun _ h => h) (fun _ h => h),rfl⟩

#print axioms interpreter
end
end AdaptiveTape.SharedExecution.AstraPredict.Lookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

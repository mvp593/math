/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictBind
import AdaptiveWalshAstraPredictCircuit

/-! At every reached marker the local command now receives the actual
address vectors in addition to the signed coefficients and packet. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Routes
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Forecast
open Lookup
open private restore in_plan from AdaptiveWalshAstraPredictDeterministic
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable (p : Parent) (d : Driver p) (src : CoreSource) (saved : p.Bank)

structure Legal (op : Cmd) (L : ℕ) : Prop where
  parked : ∀ w ∈ stages p d src saved,
    (sweep p d src saved w.2 w.1).2 = send (p.words w.2,p.words saved)
  ordinary : ∀ w ∈ stages p d src saved, ∀ u ∈ markers p d src saved w.2 w.1,
    Local op L p u.1 (packed p u.2) (packed p (d.work u.1 u.2))

theorem interpreter (op : Cmd) (L : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ p : Parent, Good p p.k → ∀ (d : Driver p) (src : CoreSource) (x : p.Bank),
      Legal p d src x op L → Predicts p d src cmd K x (evaluate p d src x) := by
  obtain ⟨cmd,K,applyOp⟩ := Routes.bind op L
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

structure Valid {p : Parent} (c : Circuit p) (x : p.Bank) (op : Cmd) (L : ℕ) : Prop where
  one : Legal p c.first .input x op L
  two : Legal p c.second .px (c.px x) op L
  three : Legal p c.third .ppx (c.ppx x) op L
  four : Legal p c.fourth .z c.z op L

#print axioms interpreter
end
end AdaptiveTape.SharedExecution.AstraPredict.Routes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

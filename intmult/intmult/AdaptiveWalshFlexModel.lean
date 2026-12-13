/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPath

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route AstraWeighted Recenter
open private pass_split from AdaptiveWalshAstraPredictWrap
open private foldEq from AdaptiveWalshStrokePlay
noncomputable section
set_option maxHeartbeats 420000
variable {P : Parent} (o : Ops P) (c : Calls P) (src : CoreSource) (saved : P.Bank)

private theorem many {α : Type} (x : P.Bank) (l : List α) (blocks : α → List (Block P.k))
    (f : P.Bank → α → P.Bank)
    (h : ∀ j z, (blocks j).foldl (step o c src saved) (base saved x z) = base saved x (f z j))
    (a : P.Bank) : (l.flatMap blocks).foldl (step o c src saved) (base saved x a) =
      base saved x (l.foldl f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons,List.foldl_append,h,List.foldl_cons,ih]

theorem sweep (x : P.Bank) (n : ℕ) (a : P.Bank) :
    (Forecast.body P.k n).foldl (step o c src saved) (base saved x a) =
      base saved x (total o c src x n a) := by
  let row := fun z i => (scheduledChargedEntries P.k).foldl (chargedOne o c src x n i) z
  have inner (i : ℕ) := many o c src saved x (scheduledChargedEntries P.k)
    (common n i) (chargedOne o c src x n i) (by
      intro j t; simp only [common,List.foldl_cons,List.foldl_nil,prepare,Pencil.collect,chargedOne])
  have outer := many o c src saved x (List.range (chargedRectCount P.k)) (chargedAt P.k n) row inner a
  rw [Forecast.body,Tape.charged,List.foldl_append,outer]
  exact many o c src saved x (freeList P.k) (sides n) (freeOne o c src x n) (by
    intro j t; simp only [sides,List.foldl_cons,List.foldl_nil,source,deliver,commit,freeOne]) _

theorem eval : Lookup.evaluate P (driver o c) src saved = predict c src saved o :=
  congrArg (Phase.scale P) (foldEq (Lookup.advance P (driver o c) src saved)
    (update c src saved o) (scheduledDescending (walshWindowDegree P.k)) (Forecast.seed P saved)
    (fun n _ x => congrArg (Forecast.inject P n saved)
      (congrArg Prod.fst (sweep o c src saved x n (Forecast.init P x)))))

theorem prefix_run (l : List ℕ) (x : P.Bank) :
    (l.flatMap (pass P.k)).foldl (step o c src saved) (Forecast.single P saved x) =
      Forecast.single P saved (l.foldl (update c src saved o) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons,List.foldl_append,pass_split,List.foldl_append,List.foldl_append]
    change (l.flatMap (pass P.k)).foldl (step o c src saved)
      (step o c src saved ((Forecast.body P.k n).foldl (step o c src saved)
        (base saved x (Forecast.init P x))) (n,.horner)) = _
    rw [sweep]
    exact ih (update c src saved o x n)

theorem output : image P (Forecast.wrap P saved (driver o c)) src saved =
    Lookup.evaluate P (driver o c) src saved := by
  rw [eval,Pencil.predict]
  let l := scheduledDescending (walshWindowDegree P.k)
  have eq : image P (Forecast.wrap P saved (driver o c)) src saved =
      Phase.scale P (((l.flatMap (pass P.k)).foldl (step o c src saved)
        (Forecast.single P saved (Forecast.seed P saved))).1) := by
    unfold image Tape.result
    rw [Tape.plan,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons,List.foldl_nil]
    have last (s : State P) : (step o c src saved s (0,.finish)).1 = Phase.scale P s.1 := rfl
    exact last _
  rw [eq,prefix_run]
  simp only [Forecast.single,l]

#print axioms output
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

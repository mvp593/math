/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeJobsSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
open private pass_split from AdaptiveWalshAstraPredictWrap
open private foldEq from AdaptiveWalshStrokePlay
noncomputable section
set_option maxHeartbeats 390000
variable {P : Parent} (c : Calls P) (src : CoreSource) (saved : P.Bank)

theorem body_out (x : P.Bank) (n : ℕ) (a : P.Bank) :
    (Forecast.body P.k n).foldl (walk c src saved) (base saved x a) =
      base saved x (total (ops P) c src x n a) := by
  let row := fun z i => (scheduledChargedEntries P.k).foldl (chargedOne (ops P) c src x n i) z
  have inner (i : ℕ) (z : P.Bank) := (batch c src saved x (ε := 0) (scheduledChargedEntries P.k)
    (common n i) (chargedOne (ops P) c src x n i) (by
      intro j t; simp only [common,List.foldl_cons,List.foldl_nil,walk,prepare,Pencil.collect,chargedOne]) z).1
  have outer := (batch c src saved x (ε := 0) (List.range (chargedRectCount P.k)) (chargedAt P.k n)
    row inner a).1
  rw [Forecast.body,Tape.charged,List.foldl_append,outer]
  exact (batch c src saved x (ε := 0) (freeList P.k) (sides n)
    (freeOne (ops P) c src x n) (by
      intro j t; simp only [sides,List.foldl_cons,List.foldl_nil,walk,source,deliver,commit,freeOne])
    ((List.range (chargedRectCount P.k)).foldl row a)).1

theorem eval_actual : Lookup.evaluate P (driver (ops P) c) src saved = predict c src saved (ops P) :=
  congrArg (Phase.scale P) (foldEq (Lookup.advance P (driver (ops P) c) src saved)
    (update c src saved (ops P)) (scheduledDescending (walshWindowDegree P.k)) (Forecast.seed P saved)
    (fun n _ x => congrArg (Forecast.inject P n saved)
      (congrArg Prod.fst (body_out c src saved x n (Forecast.init P x)))))

theorem prefix_actual (l : List ℕ) (x : P.Bank) :
    (l.flatMap (pass P.k)).foldl (walk c src saved) (Forecast.single P saved x) =
      Forecast.single P saved (l.foldl (update c src saved (ops P)) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons,List.foldl_append,pass_split,List.foldl_append,List.foldl_append]
    change (l.flatMap (pass P.k)).foldl (walk c src saved)
      (walk c src saved ((Forecast.body P.k n).foldl (walk c src saved)
        (base saved x (Forecast.init P x))) (n,.horner)) = _
    rw [body_out]
    exact ih (update c src saved (ops P) x n)

#print axioms eval_actual
#print axioms prefix_actual
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

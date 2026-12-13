/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRescale
import AdaptiveWalshAstraWeightedPipe

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open VisitSplice WalshGeneratedPhysical AstraPredict Route
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 1024

def raiseTwo (a : Prepared) : Prepared :=
  (((a.1.1.1,a.1.1.2.map upWord),(a.1.2.1,a.1.2.2.map upWord)),a.2)

def lowerTwo (a : Post) : Post := ((a.1.1.map downWord,a.1.2.map downWord),a.2)

theorem raise_easy : Easy raiseTwo := by
  have e := up_easy
  unfold raiseTwo; fun_prop

theorem lower_easy : Easy lowerTwo := by
  have e := down_easy
  unfold lowerTwo; fun_prop

variable {p : Parent}

def raised (x : p.Bank) : p.Bank := boost ∘ x

def lowered (x : p.Bank) : p.Bank := trim ∘ x

theorem raised_words (x : p.Bank) : (p.words x).map upWord = p.words (raised x) := by
  simp only [Parent.words,List.map_ofFn,Function.comp_def,raised,up_mark]

theorem lowered_words (x : p.Bank) : (p.words x).map downWord = p.words (lowered x) := by
  simp only [Parent.words,List.map_ofFn,Function.comp_def,lowered,down_mark]

theorem raise_pack (x y : p.Bank) : raiseTwo (packTwo x y) = packTwo (raised x) (raised y) := by
  simp only [raiseTwo,packTwo,duo,single,raised_words]

theorem lower_post (x y : p.Bank) : lowerTwo (post x y) = post (lowered x) (lowered y) := by
  simp only [lowerTwo,post,lowered_words]

variable {I : Type} (P : I → Parent) (u v : (i : I) → (P i).Bank)

theorem enter : Pipe P (fun i => packTwo (u i) (v i))
    (fun i => packTwo (raised (u i)) (raised (v i))) (fun _ => []) := by
  have h : Light P (fun i => packTwo (u i) (v i)) :=
    ((request_light P u).pair (request_light P v)).pair (wire_light P)
  simpa only [raise_pack] using Pipe.easy h raise_easy

theorem leave : Pipe P (fun i => post (u i) (v i))
    (fun i => post (lowered (u i)) (lowered (v i))) (fun _ => []) := by
  have h : Light P (fun i => post (u i) (v i)) :=
    ((row_light P u).pair (row_light P v)).pair (wire_light P)
  simpa only [lower_post] using Pipe.easy h lower_easy

theorem cross (g h : (i : I) → (P i).Programs) : Pipe P (fun i => packTwo (u i) (v i))
    (fun i => post (lowered (converted (g i) .inverseZ (raised (u i))))
      (lowered (converted (h i) .inverseFZ (raised (v i)))))
    (fun i => serialJobs .inverseZ .inverseFZ (g i) (h i) (raised (u i)) (raised (v i))) :=
  ((dual_pipe P .inverseZ .inverseFZ g h (fun i => raised (u i)) (fun i => raised (v i))).before
    (enter P u v)).after (leave P _ _)

#print axioms cross
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

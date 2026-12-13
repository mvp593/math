/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankTape

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ)

theorem clear_sweep (a : Enclosed P U D ε) (hx : Quiet x U) (y : P.Bank) :
    Clear D ε (history c src saved (Forecast.body P.k n) (base saved x y)) := by
  let row := fun z i => (scheduledChargedEntries P.k).foldl (chargedOne (ops P) c src x n i) z
  have go (i : ℕ) (q : Query P.k) (t : P.Bank) :
      (common n i q).foldl (walk c src saved) (base saved x t) =
        base saved x (chargedOne (ops P) c src x n i t q) := by
    simp only [common,List.foldl_cons,List.foldl_nil,walk,prepare,Pencil.collect,chargedOne]
  have run (i : ℕ) (z : P.Bank) := (batch c src saved x (ε := ε) (scheduledChargedEntries P.k)
    (common n i) (chargedOne (ops P) c src x n i) (go i) z).1
  have outer := (batch c src saved x (ε := ε) (List.range (chargedRectCount P.k))
    (chargedAt P.k n) row run y).1
  rw [Forecast.body,Tape.charged,history_append,outer]
  apply Clear.append
  · refine clear_batch c src saved x _ _ row run ?_ y
    intro i hi z
    exact clear_batch c src saved x _ _ _ (go i)
      (fun q _ => clear_entry c src saved x n a hx ⟨i,List.mem_range.mp hi⟩ q) z
  · refine clear_batch c src saved x _ _ (freeOne (ops P) c src x n) ?_
      (fun f _ => clear_sides c src saved x n a hx f) _
    intro j t
    simp only [sides,List.foldl_cons,List.foldl_nil,walk,source,deliver,commit,freeOne]

theorem clear_pass (a : Enclosed P U D ε) (hx : Quiet x U) :
    Clear D ε (history c src saved (pass P.k n) (Forecast.single P saved x)) := by
  rw [pass_split,history_append,history_skip c src saved _ _ rfl,List.append_nil,
    history_append,history_skip c src saved _ _ rfl,List.nil_append]
  exact clear_sweep c src saved x n a hx (Forecast.init P x)

#print axioms clear_pass
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

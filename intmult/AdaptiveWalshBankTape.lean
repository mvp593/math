/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankDeliver
import AdaptiveWalshStrokeJobsSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private turns_append from AdaptiveWalshAstraPredictReady
noncomputable section
set_option maxHeartbeats 370000
variable {P : Parent} {U D ε : ℝ} (c : Calls P) (src : CoreSource) (saved x : P.Bank)

def history (bs : List (Block P.k)) (s : State P) :=
  (turns P (script c saved) src bs s).flatMap (calls P (script c saved) src (scheduledFreeRoles P.k))

theorem history_append (l r : List (Block P.k)) (s : State P) :
    history c src saved (l ++ r) s = history c src saved l s ++
      history c src saved r (l.foldl (walk c src saved) s) := by
  unfold history; rw [turns_append,List.flatMap_append]; rfl

theorem history_cons (b : Block P.k) (l : List (Block P.k)) (s : State P) :
    history c src saved (b :: l) s = firing c src b ((script c saved).work b s).1 ++
      history c src saved l (walk c src saved s b) := by
  unfold history; rw [turns,List.flatMap_cons]; rfl

theorem history_nil (s : State P) : history c src saved [] s = [] := rfl

theorem history_skip (b : Block P.k) (s : State P)
    (h : Tape.visits src (scheduledFreeRoles P.k) b = []) : history c src saved [b] s = [] := by
  rw [history_cons,history_nil,List.append_nil,firing,h,Parent.jobs]

theorem history_paid {bs : List (Block P.k)} {s : State P}
    (g : Cleared D ε (history c src saved bs s)) : Paid c src saved bs s ε := by
  intro u hu j hj
  exact g.close j (List.mem_flatMap.mpr ⟨u,hu,hj⟩)

def Clear (D ε : ℝ) (qs : List Job) := Pending D ε qs → Cleared D ε qs

theorem Clear.append {l r : List Job} (a : Clear D ε l) (b : Clear D ε r) : Clear D ε (l ++ r) :=
  fun h => (a h.split.1).append (b h.split.2)

theorem clear_batch {α : Type} (l : List α) (blocks : α → List (Block P.k))
    (carry : P.Bank → α → P.Bank) (go : ∀ j a,
      (blocks j).foldl (walk c src saved) (base saved x a) = base saved x (carry a j))
    (good : ∀ j ∈ l, ∀ a, Clear D ε (history c src saved (blocks j) (base saved x a)))
    (a : P.Bank) : Clear D ε (history c src saved (l.flatMap blocks) (base saved x a)) := by
  induction l generalizing a with
  | nil => simp [Clear,Cleared,history_nil]
  | cons j l ih =>
    rw [List.flatMap_cons,history_append,go]
    exact (good j List.mem_cons_self a).append (ih (fun i hi => good i (List.mem_cons_of_mem _ hi)) _)

variable (n : ℕ) (a : Enclosed P U D ε) (hx : Quiet x U)
include a hx

theorem clear_entry (i : Index P.k) (q : Query P.k) (y : P.Bank) :
    Clear D ε (history c src saved (common n i.val q) (base saved x y)) := by
  rw [common,history_cons,history_skip c src saved _ _ rfl,List.append_nil]
  simp only [script,Forecast.wrap,driver,work,base,read_back]
  exact clear_common c src x n i q a hx

theorem clear_sides (f : Rect P.k) (y : P.Bank) :
    Clear D ε (history c src saved (sides n f) (base saved x y)) := by
  rw [sides,history_cons,history_cons,history_skip c src saved _ _ rfl,List.append_nil,
    walk,Pencil.source]
  simp only [script,Forecast.wrap,driver,work,exposed,base,read_back]
  intro h
  have b := clear_source c src x n f a hx h.split.1
  exact b.append (clear_deliver c src x n f a hx b.close h.split.2)

#print axioms clear_batch
#print axioms clear_entry
#print axioms clear_sides
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

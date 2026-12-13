/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFireReplies

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private turns_append from AdaptiveWalshAstraPredictReady
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ) {ε : ℝ}

abbrev script := Forecast.wrap P saved (driver (ops P) c)

abbrev walk := step (ops P) c src saved

def Paid (bs : List (Block P.k)) (s : State P) (ε : ℝ) :=
  ∀ u ∈ turns P (script c saved) src bs s, Job.Close ε (calls P (script c saved) src (scheduledFreeRoles P.k) u)

variable {c src saved}

theorem Paid.split {l r : List (Block P.k)} {s : State P} (h : Paid c src saved (l ++ r) s ε) :
    Paid c src saved l s ε ∧ Paid c src saved r (l.foldl (walk c src saved) s) ε := by
  unfold Paid at *
  rw [turns_append] at h
  exact ⟨fun u hu => h u (List.mem_append_left _ hu),fun u hu => h u (List.mem_append_right _ hu)⟩

theorem Paid.first {b : Block P.k} {l : List (Block P.k)} {s : State P}
    (h : Paid c src saved (b :: l) s ε) :
    FireOK c src b (((script c saved).work b s).1) ε := h (b,s) List.mem_cons_self

theorem Paid.rest {b : Block P.k} {l : List (Block P.k)} {s : State P}
    (h : Paid c src saved (b :: l) s ε) : Paid c src saved l (walk c src saved s b) ε :=
  fun u hu => h u (List.mem_cons_of_mem _ hu)

variable (c src saved)

theorem batch {α : Type} (l : List α) (blocks : α → List (Block P.k))
    (carry : P.Bank → α → P.Bank) (go : ∀ j a,
      (blocks j).foldl (walk c src saved) (base saved x a) = base saved x (carry a j)) (a : P.Bank) :
    (l.flatMap blocks).foldl (walk c src saved) (base saved x a) = base saved x (l.foldl carry a) ∧
    ∀ i ∈ l, Paid c src saved (l.flatMap blocks) (base saved x a) ε →
      ∃ z, Paid c src saved (blocks i) (base saved x z) ε := by
  induction l generalizing a with
  | nil => exact ⟨rfl,by simp⟩
  | cons j l ih =>
    rw [List.flatMap_cons,List.foldl_append,go,List.foldl_cons]
    refine ⟨(ih _).1,?_⟩
    intro i hi h
    obtain ⟨one,two⟩ := h.split
    rw [go] at two
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨_,one⟩
    · exact (ih _).2 i hi two

theorem sweep_paid (a : P.Bank) (h : Paid c src saved (Forecast.body P.k n) (base saved x a) ε) :
    SweepReplies c src (read x) n ε := by
  let row := fun z i => (scheduledChargedEntries P.k).foldl (chargedOne (ops P) c src x n i) z
  have inner (i : ℕ) (z : P.Bank) := batch c src saved x (ε := ε) (scheduledChargedEntries P.k)
    (common n i) (chargedOne (ops P) c src x n i) (by
      intro j t; simp only [common,List.foldl_cons,List.foldl_nil,walk,prepare,Pencil.collect,chargedOne]) z
  have outer := batch c src saved x (ε := ε) (List.range (chargedRectCount P.k)) (chargedAt P.k n)
    row (fun i z => (inner i z).1) a
  obtain ⟨left,right⟩ := h.split
  unfold Tape.charged at right
  rw [outer.1] at right
  constructor
  · intro i q hq
    obtain ⟨z,hz⟩ := outer.2 i.val (List.mem_range.mpr i.isLt) left
    obtain ⟨t,ht⟩ := (inner i.val z).2 q hq hz
    apply common_of_fire
    simpa only [script,Forecast.wrap,driver,work,base,read_back] using ht.first
  · intro f hf
    have freeBatch := batch c src saved x (ε := ε) (freeList P.k) (sides n)
      (freeOne (ops P) c src x n) (by
        intro j t; simp only [sides,List.foldl_cons,List.foldl_nil,walk,source,deliver,commit,freeOne])
      ((List.range (chargedRectCount P.k)).foldl row a)
    obtain ⟨t,ht⟩ := freeBatch.2 f hf right
    apply free_of_fire
    · simpa only [script,Forecast.wrap,driver,work,base,read_back] using ht.first
    · have next := ht.rest
      rw [walk,source] at next
      exact next.first

#print axioms sweep_paid
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

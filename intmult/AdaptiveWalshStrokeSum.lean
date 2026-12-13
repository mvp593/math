/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeLedger

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)

def chargeR (a : Panel P) (i : Index P.k) := addCharged c src x n a i.val

def halfway := (List.finRange (chargedRectCount P.k)).foldl (chargeR c src x n) (startR x)

def visits (i : Index P.k) (a : Panel P) (q : Query P.k) := charged c src n x a i.val i.isLt q

def Entries (ε : ℝ) := ∀ l i r, List.finRange (chargedRectCount P.k) = l ++ i :: r →
  Ledger v (scheduledChargedEntries P.k) (visits c src x n i) (entryQ (extract v x) i)
    (l.foldl (chargeR c src x n) (startR x)) ε

theorem charge_ledger {ε : ℝ} (h : Entries v c src x n ε) :
    Ledger v (List.finRange (chargedRectCount P.k)) (chargeR c src x n)
      (fun i => chargedQ (extract v x) (rowAt i)) (startR x) ((scheduledChargedEntries P.k).length * ε) := by
  intro l i r e
  let y := l.foldl (chargeR c src x n) (startR x)
  have b := ledger_gap v _ _ _ y (extract v y) (h l i r e)
  rw [charged_fold,show gap v y (extract v y) = 0 by simp [gap],zero_add] at b
  dsimp only
  rw [chargeR,addCharged,dite_eq_left i.isLt]
  exact b

def sweepCost (k : ℕ) (ε η : ℝ) :=
  (chargedRectCount k : ℝ) * ((scheduledChargedEntries k).length * ε) + (freeList k).length * η

theorem sweep_gap {ε η : ℝ} (s : StartFits v x) (a : Entries v c src x n ε)
    (f : Ledger v (freeList P.k) (free c src n x) (freeQ (extract v x)) (halfway c src x n) η) :
    gap v (sweep c src x n) (pencilQ (extract v x)) ≤ unitError P + sweepCost P.k ε η := by
  have bound := ledger_gap v _ _ _ _ (startQ (extract v x)) (charge_ledger v c src x n a)
  rw [List.length_finRange] at bound
  have e : sweep c src x n = (freeList P.k).foldl (free c src n x) (halfway c src x n) := by
    have u : (List.finRange (chargedRectCount P.k)).map Fin.val = List.range (chargedRectCount P.k) := by simp
    unfold sweep halfway
    dsimp only
    rw [← u,List.foldl_map]
    rfl
  rw [e,pencilQ,← list_eq,List.foldl_map,sweepCost,← add_assoc]
  refine (ledger_gap v _ _ _ _ _ f).trans (add_le_add ?_ le_rfl)
  exact bound.trans (add_le_add (start_gap v x s) le_rfl)

#print axioms sweep_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

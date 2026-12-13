/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeReached
import AdaptiveWalshStrokePlay

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitPlacement Tape AstraWeighted
open private halfCount numeratorCoeff predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 1024
variable {P : Parent} (c : Calls P) (src : CoreSource)

theorem transport {α : Type} (l : List α) (f : P.Bank → α → P.Bank)
    (g : Panel P → α → Panel P) (x : P.Bank)
    (h : ∀ i ∈ l, ∀ a, read (f a i) = g (read a) i) :
    read (l.foldl f x) = l.foldl g (read x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),h i List.mem_cons_self]

def addCharged (x : Panel P) (n : ℕ) (a : Panel P) (i : ℕ) : Panel P :=
  if hi : i < chargedRectCount P.k then
    (scheduledChargedEntries P.k).foldl (fun y q => charged c src n x y i hi q) a
  else a

def sweep (x : Panel P) (n : ℕ) : Panel P :=
  let a : Panel P := fun g t w b z => walshGrainMulAdd (exactFraction (halfCount P.k)) (x g t w b z) 0
  let y := (List.range (chargedRectCount P.k)).foldl (addCharged c src x n) a
  (freeList P.k).foldl (free c src n x) y

theorem sweep_reached (x : P.Bank) (n : ℕ) :
    read (total (ops P) c src x n (Forecast.init P x)) = sweep c src (read x) n := by
  unfold total sweep
  dsimp only
  rw [transport _ _ (free c src n (read x)) _ (fun f _ a => free_reached c src n x a f)]
  rw [transport _ _ (addCharged c src (read x) n) _]
  · rfl
  intro i hi a
  have h := List.mem_range.mp hi
  rw [addCharged,dite_eq_left h]
  exact transport _ _ _ _ fun q _ y => charged_reached c src n x y i h q

def injectR (x : Panel P) (n : ℕ) (y : Panel P) : Panel P := fun g t w b z =>
  walshGrainMulAdd (exactFraction (numeratorCoeff P.k n)) (x g t w b z) (y g t w b z)

def numeratorR (x : Panel P) : Panel P :=
  (scheduledDescending (walshWindowDegree P.k)).foldl
    (fun y n => injectR x n (sweep c src y n)) (injectR x (walshWindowDegree P.k) 0)

def predictorR (x : Panel P) : Panel P := fun g t w b z =>
  walshGrainMulAdd (exactFraction (predictorScale P.k b)) (numeratorR c src x g t w b z) 0

theorem stripe_slot (a : Place P) (b : Shift P.k) : Phase.stripe P (AstraWeighted.slot a b) = b := by
  obtain ⟨i,hi,e⟩ := bankChart_slot P.hl P.hd a.1.1 a.2.2 a.1.2 b a.2.1
  apply Fin.ext
  simp only [Phase.stripe,AstraWeighted.slot,e,hi,Nat.mul_add_mod']
  rw [Nat.mod_eq_of_lt (role a.1.2 b).isLt,role_val,Nat.mul_add_mod',Nat.mod_eq_of_lt b.isLt]

theorem predictor_reached (x : P.Bank) :
    read (predict c src x (ops P)) = predictorR c src (read x) := by
  have e : read ((scheduledDescending (walshWindowDegree P.k)).foldl
      (update c src x (ops P)) (Forecast.seed P x)) = numeratorR c src (read x) := by
    unfold numeratorR
    refine transport _ _ (fun y n => injectR (read x) n (sweep c src y n)) _ ?_
    intro n _ a
    rw [← sweep_reached]; rfl
  funext g t w b z
  unfold predictorR
  rw [← e]
  simp only [predict,read,Phase.scale,stripe_slot]

#print axioms predictor_reached
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

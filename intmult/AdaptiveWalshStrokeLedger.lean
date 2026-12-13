/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePass

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private halfCount from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) {α : Type}

def Ledger (l : List α) (f : Panel P → α → Panel P) (d : α → Sheet P) (x : Panel P) (ε : ℝ) :=
  ∀ a i b, l = a ++ i :: b →
    let y := a.foldl f x
    gap v (f y i) (extract v y + d i) ≤ ε

theorem add_gap (x y : Panel P) (a d : Sheet P) :
    gap v y (a + d) ≤ gap v x a + gap v y (extract v x + d) := by
  have e : vec (extract v x + d) v.w v.b - vec (a + d) v.w v.b =
      vec (extract v x) v.w v.b - vec a v.w v.b := by
    ext1 i
    simp only [vec,PiLp.sub_apply,up,Pi.add_apply,Rat.cast_add,add_sub_add_right_eq_sub]
  rw [add_comm (gap v x a)]
  unfold gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vec (extract v x + d) v.w v.b) _).trans ?_
  rw [e]

theorem ledger_gap (l : List α) (f : Panel P → α → Panel P) (d : α → Sheet P)
    (x : Panel P) (a : Sheet P) {ε : ℝ} (h : Ledger v l f d x ε) :
    gap v (l.foldl f x) (l.foldl (fun y i => y + d i) a) ≤ gap v x a + l.length * ε := by
  induction l generalizing x a with
  | nil => simp
  | cons i l ih =>
    have tail : Ledger v l f d (f x i) ε := fun p j r e => h (i :: p) j r (by rw [e]; rfl)
    refine (ih _ (a + d i) tail).trans ?_
    have hi := (add_gap v x (f x i) a (d i)).trans (add_le_add le_rfl (h [] i l rfl))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * ε) ε,← add_assoc]
    exact add_le_add hi le_rfl

variable (x : Panel P)

def startR : Panel P := fun g t w b z =>
  walshGrainMulAdd (exactFraction (halfCount P.k)) (x g t w b z) 0

def startQ (y : Sheet P) : Sheet P := fun w b z => halfCount P.k * y w b z

def StartFits := ∀ z, ‖(halfCount P.k : ℂ) * value P.k (atView v x z) + value P.k 0‖ ≤ (2:ℝ)^(24*P.k)

theorem start_gap (h : StartFits v x) : gap v (startR x) (startQ (extract v x)) ≤ unitError P := by
  unfold gap unitError
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  apply sum_norm_sq_le_of_bound _ _ (by positivity)
  intro z
  have hz : component (k := P.k) v.part 0 = 0 := by simp [component,Grid.aspect,Grid.lift]
  have e := mac_part v.part _ (atView v x z) 0 (h z)
  rw [hz,add_zero] at e
  exact e

abbrev Index (k : ℕ) := Fin (chargedRectCount k)
def rowAt {k : ℕ} (i : Index k) : Lookup.ChargedRow k := (chargedList k).get i

theorem list_eq (k : ℕ) : (List.finRange (chargedRectCount k)).map rowAt = chargedList k := by
  change (List.finRange (chargedList k).length).map (chargedList k).get = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

def entryQ (y : Sheet P) (i : Index P.k) (q : Query P.k) : Sheet P := fun w b z =>
  if q.2 = b then queryQ (rowAt i) q.1 y w b z else 0

theorem charged_fold (y a : Sheet P) (i : Index P.k) :
    (scheduledChargedEntries P.k).foldl (fun s q => s + entryQ y i q) a = a + chargedQ y (rowAt i) := by
  funext w b z
  unfold chargedQ
  generalize scheduledChargedEntries P.k = l
  suffices ∀ (t : Sheet P) (c : ℚ), (l.foldl (fun s q => s + entryQ y i q) t) w b z + c =
      t w b z + l.foldl (fun s q => s + entryQ y i q w b z) c by
    simpa only [add_zero,Pi.add_apply,entryQ] using this a 0
  induction l with
  | nil => intros; rfl
  | cons q l ih =>
    intro t c
    rw [List.foldl_cons,List.foldl_cons]
    have e := ih (t + entryQ y i q) (c + entryQ y i q w b z)
    simp only [Pi.add_apply] at e
    linarith only [e]

#print axioms ledger_gap
#print axioms charged_fold
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

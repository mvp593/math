/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeConstants

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 570000
set_option synthInstance.maxSize 1024
variable {k : ℕ}

def limit (k : ℕ) := (2:ℝ)^(24*k)

theorem focus_of_norm (a : Grid.Cell) (h : ‖Grid.toC a / (2:ℂ)^fractionBits k‖ ≤ limit k) :
    Grid.focus (componentBits k) a := by
  apply Grid.short _ (Grid.into a)
  have m := walshFixedPoint_headroom _ h
  rw [norm_div,norm_pow,Complex.norm_ofNat,div_mul_cancel₀ _ (by positivity)] at m
  linarith

theorem value_zero (k : ℕ) : value k 0 = 0 := by
  simp [FixedPoint.value,Grid.meaning,Grid.aspect,Grid.lift,Grid.toC]

theorem value_neg (x : Record k) : value k (-x) = -value k x := by
  rw [value_eq_components,value_eq_components,neg_component,neg_component,Rat.cast_neg,Rat.cast_neg]
  ring

theorem act_norm {a h : ℕ} (s : Signed a) (x : Addr a h → Record k) (z : Addr a h) :
    ‖value k (s.act x z)‖ = ‖value k (x (s.pull z))‖ := by
  unfold Signed.act; split <;> simp [value_neg]

theorem sum_range (l : List (Record k)) (U : ℝ) (hx : ∀ x ∈ l, ‖value k x‖ ≤ U)
    (safe : l.length * U ≤ limit k) :
    Grid.focus (componentBits k) (l.map Grid.aspect).sum ∧ ‖value k l.sum‖ ≤ l.length * U := by
  have e : Grid.toC (l.map Grid.aspect).sum / (2:ℂ)^fractionBits k = (l.map (value k)).sum := by
    clear hx safe
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,map_add,add_div,ih,List.map_cons,List.sum_cons]; rfl
  have b : ‖(l.map (value k)).sum‖ ≤ l.length * U := by
    clear safe e
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * U)]
      exact (norm_add_le _ _).trans (add_le_add (hx a List.mem_cons_self)
        (ih fun x h => hx x (List.mem_cons_of_mem _ h)))
  have hf := focus_of_norm (k := k) (l.map Grid.aspect).sum (by rw [e]; exact b.trans safe)
  have recov := Grid.recovers _ hf
  rw [map_list_sum,List.map_map,show (Grid.wrapMap (componentBits k)) ∘ Grid.aspect = id from
    funext Grid.back,List.map_id] at recov
  refine ⟨hf,?_⟩
  unfold FixedPoint.value Grid.meaning
  rw [recov,e]; exact b

theorem add_range (x a : Record k) {X Y : ℝ} (hx : ‖value k x‖ ≤ X) (ha : ‖value k a‖ ≤ Y)
    (safe : X + Y ≤ limit k) :
    Grid.focus (componentBits k) (Grid.aspect x + Grid.aspect a) ∧ ‖value k (x+a)‖ ≤ X+Y := by
  have b : ‖Grid.toC (Grid.aspect x + Grid.aspect a) / (2:ℂ)^fractionBits k‖ ≤ X+Y := by
    rw [map_add,add_div]; exact (norm_add_le _ _).trans (add_le_add hx ha)
  have hf := focus_of_norm _ (b.trans safe)
  have e := Grid.recovers _ hf
  rw [map_add,Grid.back,Grid.back] at e
  exact ⟨hf,by unfold FixedPoint.value Grid.meaning; rw [e]; exact b⟩

theorem mac_range (q : ℚ) (x a : Record k) {B X Y : ℝ} (hq : ‖(q : ℂ)‖ ≤ B)
    (hx : ‖value k x‖ ≤ X) (ha : ‖value k a‖ ≤ Y) (safe : B * X + Y ≤ limit k) :
    ‖(q : ℂ) * value k x + value k a‖ ≤ limit k ∧
    ‖value k (walshGrainMulAdd (exactFraction q) x a)‖ ≤ B * X + Y + 1 := by
  have b : ‖(q : ℂ) * value k x + value k a‖ ≤ B*X+Y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ha)
    rw [norm_mul]; exact mul_le_mul hq hx (norm_nonneg _) ((norm_nonneg _).trans hq)
  have e := scheduledPredictor_macDefect q x a (walshFixedPoint_headroom _ (b.trans safe))
  refine ⟨b.trans safe,?_⟩
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (e.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))) b)

#print axioms sum_range
#print axioms add_range
#print axioms mac_range
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

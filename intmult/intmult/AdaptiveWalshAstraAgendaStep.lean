/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedHistory

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {k σ m : ℕ} {g : Script k σ} {ok : Node → Prop}

def crop (m : ℕ) (y : ℕ → ℂ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun i => y i.val)

def ideal (k σ : ℕ) (x : Stream k) (n : ℕ) : ℕ → ℂ :=
  ((agenda k σ).take n).foldl (fun z s => FlatWalshNode.idealRow (A k) s z)
    (fun i => value k (Pieces.zeroAfter (2^k) x i))

theorem ideal_step (x : Stream k) (j : Pos k σ) :
    ideal k σ x (j.val+1) = FlatWalshNode.idealRow (A k) (item j) (ideal k σ x j.val) := by
  unfold ideal
  rw [← List.take_append_getElem (l := agenda k σ) (i := j.val) j.isLt, List.foldl_append]
  rfl

def Fine (k m n : ℕ) (x : Stream k) (y : ℕ → ℂ) : Prop :=
  ‖recordArray (window m x)‖ ≤ (2:ℝ)^(13*k) + n * eps k ∧
  ‖recordArray (window m x) - crop m y‖ ≤ n * eps k

theorem tiny {n : ℕ} (hn : n ≤ 2^k) : (n:ℝ) * eps k ≤ 1/(2:ℝ)^(67*k) := by
  calc
    _ ≤ (2:ℝ)^k * eps k := mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (by unfold eps; positivity)
    _ = _ := by
      unfold eps
      rw [show 68*k = k+67*k by omega,pow_add]
      field_simp

theorem Fine.bound {x : Stream k} {y : ℕ → ℂ} {n : ℕ} (f : Fine k m n x y)
    (hk : 1 ≤ k) (hn : n ≤ 2^k) : ‖recordArray (window m x)‖ ≤ (2:ℝ)^(14*k) := by
  have h : 1/(2:ℝ)^(67*k) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  calc
    _ ≤ (2:ℝ)^(13*k) + 1 := f.1.trans (add_le_add le_rfl ((tiny hn).trans h))
    _ ≤ (2:ℝ)^(13*k+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 13*k)]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem Works.advance (h : g.Works ok) (x : Stream k) (j : Pos k σ)
    (vol : M j ≤ 2^(2*k)) (hk : 1 ≤ k) (hn : j.val ≤ 2^k)
    (f : Fine k (M j) j.val (g.state x j.val) (ideal k σ x j.val)) :
    Fine k (M j) (j.val+1) (g.state x (j.val+1)) (ideal k σ x (j.val+1)) := by
  have hs : ‖recordArray (g.before x j)‖ ≤ (2:ℝ)^(14*k) := f.bound hk hn
  obtain ⟨w,B,d,hb,hc⟩ := h.cert j _ hs
  have out := certified_output hc hb vol (g.before x j)
    (hs.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  let y := ideal k σ x j.val
  let T := op (g.seg j (g.before x j))
  have e : crop (M j) (ideal k σ x (j.val+1)) = T (crop (M j) y) := by
    rw [ideal_step]
    ext i
    exact (h.act j _ hs (crop (M j) y) y (fun _ => rfl) i).symm
  unfold Fine
  rw [step,e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  constructor
  · rw [← add_assoc]; exact out.2.2.trans (add_le_add f.1 le_rfl)
  · let a := recordArray (g.before x j)
    have hl : ‖T a - T (crop (M j) y)‖ ≤ (j.val:ℝ) * eps k := by
      rw [← map_sub]
      exact ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hc.contract)).trans f.2
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (T a) _).trans (add_le_add out.2.1 hl)

theorem Fine.project {l n : ℕ} {x : Stream k} {y : ℕ → ℂ} (f : Fine k m n x y)
    (hl : l ≤ m) : Fine k l n x y := by
  let e : Fin l ↪ Fin m := ⟨fun i => ⟨i.val,i.isLt.trans_le hl⟩,fun i j h =>
    Fin.ext (congrArg (fun t : Fin m => t.val) h)⟩
  exact ⟨(norm_comp_embedding_le e (recordArray (window m x))).trans f.1,
    (norm_comp_embedding_le e (recordArray (window m x) - crop m y)).trans f.2⟩

#print axioms Fine.project
#print axioms Works.advance
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

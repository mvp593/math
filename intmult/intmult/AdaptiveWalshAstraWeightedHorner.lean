/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedStep

/-! Every prefix of the actual reverse-Horner lift and the final 9k
restore, with their independent rounded MACs. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 450000

variable {k b : ℕ} {ι : Type}

def exactGo (b : ℕ) (y : ι → ℂ) (ls : List ι) := ls.foldr (fun i x => (b:ℂ)*x+y i) 0

def go (q : HermiteFraction) (f : ι → Record k) (ls : List ι) :=
  ls.reverse.foldl (fun a i => walshGrainMulAdd q a (f i)) 0

theorem shrink {t r s : ℕ} (h : t+r=s) : (2:ℝ)^t * spike s = spike r := by
  subst s; unfold spike; rw [pow_add]; field_simp

theorem grow (b n : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (b:ℝ)*(((b:ℝ)+1)^n*e)+e ≤ ((b:ℝ)+1)^(n+1)*e := by
  have h : 1 ≤ ((b:ℝ)+1)^n := one_le_pow₀ (by simp)
  rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_right h he]

theorem value_zero (k : ℕ) : FixedPoint.value k (0 : FixedPoint.Record k) = 0 := by
  unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
  simp

theorem round (hk : 4 ≤ k) {q : HermiteFraction}
    (valid : hermiteFractionValid q) (cast : hermiteFractionValue q = b)
    (f : ι → Record k) (y : ι → ℂ) (hy : ∀ i, ‖y i‖ ≤ (2:ℝ)^(12*k+2))
    (hf : ∀ i, ‖value k (f i) - y i‖ ≤ spike (67*k))
    (ls : List ι) (hls : ((b:ℝ)+1)^ls.length ≤ 2^k) :
    ‖exactGo b y ls‖ ≤ ((b:ℝ)+1)^ls.length*2^(12*k+2) ∧
    ‖value k (go q f ls) - exactGo b y ls‖ ≤ ((b:ℝ)+1)^ls.length*spike (66*k) := by
  induction ls with
  | nil => simp only [exactGo,go,List.reverse_nil,List.foldl_nil,List.foldr_nil,value_zero,
      sub_self,norm_zero]; unfold spike; constructor <;> positivity
  | cons i ls ih =>
    rw [List.length_cons] at hls ⊢
    obtain ⟨h₁,h₂⟩ := ih ((pow_le_pow_right₀ (by simp) (Nat.le_succ _)).trans hls)
    let E := spike (66*k)
    let L := ((b:ℝ)+1)^ls.length
    have e : (b:ℝ)*(L*E)+spike (67*k)+spike (70*k) ≤ ((b:ℝ)+1)^(ls.length+1)*E := by
      rw [add_assoc]
      exact (add_le_add_right (spike_pair (r := 66*k) (by omega) (by omega)) _).trans
        (grow _ _ _ (by unfold E spike; positivity))
    have tiny : (b:ℝ)*(L*E)+spike (67*k) ≤ 1 := by
      apply (le_add_of_nonneg_right (show 0 ≤ spike (70*k) by unfold spike; positivity)).trans
      apply (e.trans (mul_le_mul_of_nonneg_right hls (show 0 ≤ E by unfold E spike; positivity))).trans
      unfold E; rw [shrink (r := 65*k) (by omega)]; apply spike_le
    have mag : ‖(b:ℂ)*exactGo b y ls + y i‖ ≤ ((b:ℝ)+1)^(ls.length+1)*2^(12*k+2) := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_natCast]
      exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (hy i)).trans
        (grow _ _ _ (by positivity))
    have fit : ‖(b:ℂ)*exactGo b y ls + y i‖ ≤ (2:ℝ)^(23*k) := by
      apply (mag.trans (mul_le_mul_of_nonneg_right hls (by positivity))).trans
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
    constructor
    · exact mag
    · have recu := step (by omega) valid cast _ _ _ _ _ _ h₂ (hf i) fit tiny
      have ge : go q f (i::ls) = walshGrainMulAdd q (go q f ls) (f i) := by
        simp only [go,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ge]; exact recu.trans e

#print axioms round
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

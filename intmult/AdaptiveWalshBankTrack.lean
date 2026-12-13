/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankAgenda

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical FlatWalshNode
noncomputable section
set_option maxHeartbeats 380000
variable {k σ m : ℕ} {f : BranchRule} {x : ℕ → Record k} {ok : Node → Prop}

def window (m : ℕ) (x : ℕ → Record k) := recordArray (fun i : Fin m => x i.val)

def crop (m : ℕ) (y : ℕ → ℂ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i => y i.val)

def ideal (σ : ℕ) (x : ℕ → Record k) (n : ℕ) :=
  ((agenda k σ).take n).foldl (fun y s => idealRow (A k) s y)
    (fun i => value k (Pieces.zeroAfter (2^k) x i))

def Track (k m n : ℕ) (z : ℕ → Record k) (y : ℕ → ℂ) :=
  ‖window m z‖ ≤ (2:ℝ)^(13*k) + n * allowance k ∧ ‖window m z - crop m y‖ ≤ n * allowance k

theorem total {n : ℕ} (hn : n ≤ 2^k) : (n:ℝ) * allowance k ≤ 1/(2:ℝ)^(51*k) := by
  calc
    _ ≤ (2:ℝ)^k * allowance k := mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (by unfold allowance; positivity)
    _ = _ := by unfold allowance; rw [show 52*k = k+51*k by omega,pow_add]; field_simp

theorem Track.bound {n : ℕ} {y : ℕ → ℂ} (h : Track k m n x y) (hk : 1 ≤ k) (hn : n ≤ 2^k) :
    ‖window m x‖ ≤ (2:ℝ)^(14*k) := by
  have e : (n:ℝ) * allowance k ≤ 1 := (total hn).trans
    ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ (2:ℝ)^(13*k) + 1 := h.1.trans (add_le_add le_rfl e)
    _ ≤ (2:ℝ)^(13*k) + 2^(13*k) := add_le_add le_rfl (one_le_pow₀ (by norm_num))
    _ ≤ _ := by rw [← mul_two,← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Covers.advance (h : Covers f ok k σ) (j : Fin (agenda k σ).length)
    (hk : 1 ≤ k) (hn : j.val ≤ 2^k)
    (prior : Track k (span k σ) j.val (state f σ x j.val) (ideal σ x j.val)) :
    Track k (span k σ) (j.val+1) (state f σ x (j.val+1)) (ideal σ x (j.val+1)) := by
  let o : Occurrence := ⟨k,σ,state f σ x,j⟩
  have ha : Accurate o.node := (h.reached j (prior.bound hk hn)).2
  have step : ideal σ x (j.val+1) = idealRow (A k) o.shape (ideal σ x j.val) := by
    unfold ideal
    rw [← List.take_append_getElem (l := agenda k σ) (i := j.val) j.isLt,List.foldl_append]; rfl
  obtain ⟨b,e⟩ := ha.bounds (ideal σ x j.val)
  rw [← o.count_eq] at prior ⊢
  unfold Track
  rw [step,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
  exact ⟨b.trans (add_le_add prior.1 le_rfl),e.trans (add_le_add prior.2 le_rfl)⟩

theorem Covers.track (h : Covers f ok k σ) (hk : 1 ≤ k) (hl : (agenda k σ).length ≤ 2^k)
    (start : ‖window (span k σ) (Pieces.zeroAfter (2^k) x)‖ ≤ (2:ℝ)^(13*k))
    (n : ℕ) (hn : n ≤ (agenda k σ).length) :
    Track k (span k σ) n (state f σ x n) (ideal σ x n) := by
  induction n with
  | zero =>
    unfold Track
    rw [Nat.cast_zero,zero_mul,add_zero]
    have eq : window (span k σ) (state f σ x 0) = crop (span k σ) (ideal σ x 0) := rfl
    exact ⟨start,by rw [eq,sub_self,norm_zero]⟩
  | succ n ih => exact h.advance ⟨n,hn⟩ hk ((Nat.le_of_lt hn).trans hl) (ih (Nat.le_of_lt hn))

#print axioms Covers.track
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

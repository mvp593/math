/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankCertificate

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AstraWeighted Filter TreeRun
noncomputable section
set_option maxHeartbeats 360000

/-- The spatial charge decreases geometrically with the level. A fixed
polynomial of the compact batch width pays for the other gains per level. -/
def spent (d k l : ℕ) := 7 * A k ^ l + l * W k ^ d

def cap (d k l : ℕ) := (2:ℝ)^(16*k - spent d k l)

def tol (d k l : ℕ) := (2:ℝ)^(spent d k l) / 2^(60*k)

theorem arity (k : ℕ) : 7 ≤ A k := by
  rw [A_eq_walshArity,walshArity]
  have ha : 2 ≤ walshAlphabetExponent k := by unfold walshAlphabetExponent; exact Nat.le_add_right _ _
  have hh : 1 ≤ walshHalfLabels k := by unfold walshHalfLabels; dsimp; omega
  have big := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  omega

theorem step (d k l : ℕ) : spent d k l + (6 * A k ^ (l+1) + W k ^ d) ≤ spent d k (l+1) := by
  have a := Nat.mul_le_mul_right (A k ^ l) (arity k)
  rw [← pow_succ'] at a
  unfold spent
  rw [Nat.add_mul l,one_mul]
  omega

variable {d k l : ℕ}

theorem level_bound {σ : ℕ} {s : Shape} (hk : 4 ≤ k) (hs : σ ≤ k/2) (h : s ∈ agenda k σ) :
    A k ^ s.level ≤ k/4 := by
  have hl := VisitAgendaGuard.agenda_root_level_le_depth h
  unfold WalshPadding.depth at hl
  by_cases hz : σ / 2 = 0
  · rw [hz,Nat.log_zero_right] at hl
    rw [Nat.eq_zero_of_le_zero hl,pow_zero]; omega
  · exact (Nat.pow_le_pow_right (by have := arity k; omega) hl).trans
      ((Nat.pow_log_le_self _ hz).trans (by omega))

theorem Safe_level {t : TreeRun} {c : ℕ → ℕ → ℝ} {n : Node} (hk : 4 ≤ n.k) (h : t.Safe c n) :
    A n.k ^ n.s.level ≤ n.k/4 := by
  obtain ⟨σ,hs,_,r,m,hr,path⟩ := h.2.1
  have e := (VisitDescent.descends_invariant (root_dvd hr) path).2.2.2
  exact (Nat.pow_le_pow_right (by have := arity n.k; omega) (by omega : n.s.level ≤ r.level)).trans
    (level_bound hk hs hr)

theorem fits (d : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ l, A k ^ l ≤ k/4 → spent d k l ≤ 2*k := by
  filter_upwards [walshBatchWidth_pow_fits (d+1)] with k hk l h
  have hw : 2 ≤ W k := by have := arity k; have := A_le_W k; omega
  have hl : l ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left (A_ge_two k) l).trans (h.trans (Nat.div_le_self ..)))
  change (Nat.log 2 k + 1) * W k ^ (d+1) ≤ k/2 at hk
  rw [pow_succ,← Nat.mul_assoc] at hk
  have z := (Nat.mul_le_mul (Nat.mul_le_mul_right (W k^d) (Nat.le_succ_of_le hl)) hw).trans hk
  unfold spent; omega

theorem cap_start (h : spent d k l ≤ 2*k) : (2:ℝ)^(14*k) ≤ cap d k l :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem tol_end (h : spent d k l ≤ 2*k) : tol d k l ≤ 1/(2:ℝ)^(53*k) := by
  rw [tol,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms step
#print axioms Safe_level
#print axioms fits
#print axioms tol_end
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

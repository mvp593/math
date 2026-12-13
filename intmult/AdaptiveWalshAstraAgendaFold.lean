/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraAgendaStep

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {k σ m : ℕ} {g : Script k σ} {ok : Node → Prop}

structure Sized (k σ : ℕ) : Prop where
  pos : 1 ≤ k
  sel : σ ≤ k/2
  low : 2^k ≤ span k σ
  high : span k σ ≤ 2^(2*k)
  len : (agenda k σ).length ≤ 2^k

def Starts (σ : ℕ) (x : Stream k) :=
  ‖recordArray (window (span k σ) (Pieces.zeroAfter (2^k) x))‖ ≤ (2:ℝ)^(13*k)

/-- Simultaneously bound each reached bank and its defect from the ideal agenda fold. -/
theorem Works.fold (h : g.Works ok) (a : Sized k σ) {x : Stream k} (hx : Starts σ x)
    (n : ℕ) (hn : n ≤ (agenda k σ).length) :
    Fine k (span k σ) n (g.state x n) (ideal k σ x n) := by
  induction n with
  | zero =>
    unfold Fine
    rw [Nat.cast_zero,zero_mul,add_zero]
    refine ⟨hx,?_⟩
    have eq : recordArray (window (span k σ) (g.state x 0)) = crop (span k σ) (ideal k σ x 0) := by
      ext i; rfl
    rw [eq,sub_self,norm_zero]
  | succ n ih =>
    let j : Pos k σ := ⟨n,hn⟩
    have f := ih (Nat.le_of_lt hn)
    rw [← span_eq j] at f ⊢
    exact h.advance x j ((span_eq j).le.trans a.high) a.pos (le_trans (Nat.le_of_lt hn) a.len) f

theorem Works.pass_actual (h : g.Works ok) (a : Sized k σ) {x : Stream k} (hx : Starts σ x)
    (j : Pos k σ) : ok (⟨k,σ,(g.history x).state,j⟩ : Occurrence).node := by
  change ok (⟨k,σ,g.state x,j⟩ : Occurrence).node
  rw [step_node]
  have f := h.fold a hx _ j.isLt.le
  rw [← span_eq j] at f
  exact h.pass _ _ (f.bound a.pos (j.isLt.le.trans a.len))

open Matrix

theorem Works.error (h : g.Works ok) (a : Sized k σ) {x : Stream k} (hx : Starts σ x) :
    ‖recordArray (Odd.finish σ (window (2^k) ((g.history x).state (agenda k σ).length))) -
      WithLp.toLp 2 (BoxFin.flatWalsh (FlatWalshWindow.bits k σ 0 (by have := a.sel; omega)) *ᵥ
        (fun j => value k (x j.val)))‖ ≤ 1/(2:ℝ)^(50*k) := by
  have hk := a.pos
  have f := (h.fold a hx _ le_rfl).project a.low
  have prior := f.2.trans (tiny a.len)
  unfold ideal at prior
  rw [List.take_length] at prior
  let u := fun i => value k (Pieces.zeroAfter (2^k) x i)
  have comp := Odd.complete_error (A k) (W k) (A_ge_two k) (walshBatchWidth_pos k)
    (show σ ≤ k by have := a.sel; omega) (componentBits k) u _ (f.bound hk a.len) prior
  have eq : (fun j : Fin (2^k) => u j.val) = (fun j => value k (x j.val)) := by
    funext j; simp [u,Pieces.zeroAfter,j.isLt]
  rw [eq] at comp
  refine comp.trans ?_
  have d (q : ℕ) (hq : 50 * k + 1 ≤ q) : 1 / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ (50 * k + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
  refine (add_le_add (d _ (by omega)) (d _ (by omega))).trans_eq ?_
  rw [pow_succ]; field_simp; ring

#print axioms Works.error
#print axioms Works.pass_actual
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

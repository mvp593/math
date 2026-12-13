/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankTrack
import AdaptiveWalshInitialNorm
import AdaptiveWalshBankTask
import OAI.Computability.NearSquareRoot.PrecisionPieceSize

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical FlatWalshNode Matrix GatherProgram MultiplierWorkDraft.BankTask
noncomputable section
set_option maxHeartbeats 430000
variable {k σ m : ℕ} {f : BranchRule} {x : ℕ → Record k} {ok : Node → Prop}

theorem Track.project {l n : ℕ} {y : ℕ → ℂ} (h : Track k m n x y) (hl : l ≤ m) : Track k l n x y := by
  let e : Fin l ↪ Fin m := ⟨fun i => ⟨i.val,i.isLt.trans_le hl⟩,fun i j eq =>
    Fin.ext (congrArg (fun t : Fin m => t.val) eq)⟩
  exact ⟨(norm_comp_embedding_le e (window m x)).trans h.1,
    (norm_comp_embedding_le e (window m x - crop m y)).trans h.2⟩

theorem Track.final {z : ℕ → Record k} (hk : 1 ≤ k) (hs : σ ≤ k)
    (hl : (agenda k σ).length ≤ 2^k)
    (t : Track k (2^k) (agenda k σ).length z (ideal σ x (agenda k σ).length)) :
    ‖recordArray (Odd.finish σ (fun j => z j.val)) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k σ 0 (by omega)) *ᵥ (fun j => value k (x j.val)))‖ ≤
        1/(2:ℝ)^(50*k) := by
  have prior := t.2.trans (total hl)
  unfold ideal at prior
  rw [List.take_length] at prior
  let u := fun i => value k (Pieces.zeroAfter (2^k) x i)
  have comp := Odd.complete_error (A k) (W k) (A_ge_two k) (walshBatchWidth_pos k)
    hs (componentBits k) u (fun j => z j.val) (t.bound hk hl) prior
  have eq : (fun j : Fin (2^k) => u j.val) = (fun j => value k (x j.val)) := by
    funext j; simp [u,Pieces.zeroAfter,j.isLt]
  rw [eq] at comp
  refine comp.trans ?_
  have d (q : ℕ) (hq : 50*k+1 ≤ q) : 1/(2:ℝ)^q ≤ 1/(2:ℝ)^(50*k+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
  refine (add_le_add (d _ (by omega)) (d _ (by omega))).trans_eq ?_
  rw [pow_succ]; field_simp; ring

theorem Covers.finish (h : Covers f ok k σ) (hk : 1 ≤ k) (hs : σ ≤ k)
    (start : ‖window (span k σ) (Pieces.zeroAfter (2^k) x)‖ ≤ (2:ℝ)^(13*k)) :
    (∀ j : Fin (agenda k σ).length, ok (⟨k,σ,state f σ x,j⟩ : Occurrence).node) ∧
    ‖recordArray (output σ (state f σ x)) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k σ 0 (by omega)) *ᵥ (fun j => value k (x j.val)))‖ ≤
        1/(2:ℝ)^(50*k) := by
  have low : 2^k ≤ span k σ := (Nat.le_add_right _ _).trans
    (Padding.total (walshArity k) (walshBatchWidth_pos k) hs).le
  have hl : (agenda k σ).length ≤ 2^k :=
    (Pieces.schedule_length_le (A_ge_two k) (walshBatchWidth_pos k) k σ (componentBits k)).trans
      (hs.trans (Nat.lt_two_pow_self).le)
  constructor
  · intro j
    exact (h.reached (x := x) j ((h.track hk hl start j.val j.isLt.le).bound hk (j.isLt.le.trans hl))).1
  have es : steps k σ = agenda k σ := by
    unfold steps agenda VisitAgendaGuard.agenda
    rw [A_eq_walshArity]
  unfold output
  rw [es]
  exact Track.final (x := x) (z := state f σ x (agenda k σ).length) hk hs hl
    ((h.track hk hl start _ le_rfl).project low)

#print axioms Covers.finish
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

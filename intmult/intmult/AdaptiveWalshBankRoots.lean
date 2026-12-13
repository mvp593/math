/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankFinish
import AdaptiveWalshVisitLinkArena

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical Matrix GatherProgram MultiplierWorkDraft BankTask
open DigitPacking FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers
open SynchronizedLayers.ScheduleProgram FixedLayerTickets
noncomputable section
set_option maxHeartbeats 420000
variable {extra : ℕ} {crt : ℕ → ℕ} (f : BranchRule) (z : WalshRoot extra crt)

def stream := state f z.selector.val z.gathered

def result := output z.selector.val (stream f z)

theorem large : extra ≤ addressBits z.width ∧ 1 ≤ addressBits z.width := by
  have h : 1024 + (CoprimeBox.eventually_valid.choose + extra) ≤ addressBits z.width :=
    widthGuard_addressBits z.2.val.instanceIndex.property
  omega

theorem initial : ‖window (span (addressBits z.width) z.selector.val)
    (Pieces.zeroAfter (2^addressBits z.width) z.gathered)‖ ≤ (2:ℝ)^(13*addressBits z.width) := by
  let q := rawParameters extra crt (fun _ => 0) (fun _ => 0)
  let v := q.directory z.2.val.instanceIndex
  let _ := BoxFin.modulus_neZero v
  have hx : ‖recordArray (ι := Fin (2^addressBits z.width)) z.2.val.payload‖ ≤ (2:ℝ)^(13*addressBits z.width) :=
    ((ProductRecovery.pull (index v)).norm_map (recordArray (ι := Fin (2^addressBits z.width))
      z.2.val.payload)).symm.le.trans z.2.val.inRange
  have low : 2^addressBits z.width ≤ span (addressBits z.width) z.selector.val :=
    (Nat.le_add_right _ _).trans (Padding.total (walshArity _) (walshBatchWidth_pos _) (Nat.le_of_lt_succ z.selector.isLt)).le
  exact (Fence12k.norm_recordArray_zeroAfter_fin low (gatherInput (gatherPerm (walshRowBits z.2))
    z.2.val.payload)).trans ((norm_recordArray_gatherInput _ _).le.trans hx)

variable {f} {ok : Node → Prop}

theorem gathered {k σ : ℕ} (hk : 1 ≤ k) (hs : σ ≤ k) (y : Fin (2^k) → Record k)
    (h : Covers f ok k σ)
    (hx : ‖window (span k σ) (Pieces.zeroAfter (2^k) (lift y))‖ ≤ (2:ℝ)^(13*k)) :
    (∀ j : Fin (agenda k σ).length, ok (⟨k,σ,state f σ (lift y),j⟩ : Occurrence).node) ∧
    ‖recordArray (output σ (state f σ (lift y))) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k σ 0 (by omega)) *ᵥ (fun j => value k (y j)))‖ ≤
        1/(2:ℝ)^(50*k) := by
  obtain ⟨live,err⟩ := h.finish (x := lift y) hk hs hx
  have eq : (fun j : Fin (2^k) => value k (lift y j.val)) = (fun j => value k (y j)) := by
    funext j; simp [lift,j.isLt]
  rw [eq] at err
  exact ⟨live,err⟩

theorem root (h : Covers f ok (addressBits z.width) z.selector.val) :
    (∀ j : Fin (agenda (addressBits z.width) z.selector.val).length,
      ok (⟨addressBits z.width,z.selector.val,stream f z,j⟩ : Occurrence).node) ∧
    ‖recordArray (result f z) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits (addressBits z.width) z.selector.val 0
        (by simpa using Nat.le_of_lt_succ z.selector.isLt)) *ᵥ
        (fun j => value (addressBits z.width) (gatherInput (gatherPerm (walshRowBits z.2)) z.2.val.payload j)))‖ ≤
      1/(2:ℝ)^(50*addressBits z.width) := by
  unfold result stream WalshRoot.gathered
  exact gathered (f := f) (ok := ok) (k := addressBits z.width) (σ := z.selector.val)
    (large z).2 (Nat.le_of_lt_succ z.selector.isLt)
    (gatherInput (gatherPerm (walshRowBits z.2)) z.2.val.payload) h (initial z)

#print axioms root
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

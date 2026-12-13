/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedCheckBankSetupDyn
import AdaptiveWalshPairedReach

/-! # One physical transpose before the charged dynamic bank -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open private asRecord from AdaptiveWalshMomentPacket

abbrev WalshPayloadRect := {p : Tally × List WalshMomentSlice //
  ∀ row ∈ p.2, row.length = p.1.length}
abbrev WalshPayloadScheduled := WalshPayloadRect × List (Tally × Tally)

def walshPayloadTransposeWork (p : WalshPayloadRect) : ℕ :=
  4 * (p.val.2.length + 1) * (size p.val + 1)

def walshPayloadBankSetup (p : WalshPayloadScheduled) : WalshSetupBank :=
  (walshReblock p.1.val.1.length p.1.val.2, p.2)

theorem walshPayloadTranspose_bounded :
    BoundedTask (fun p : WalshPayloadScheduled => walshPayloadTransposeWork p.1)
      (fun p => ((send p.1.val).count + walshPayloadTransposeWork p.1) + (send p.2).count)
      (fun p => send (p.1.val, p.2)) (fun p => send (walshPayloadBankSetup p)) := by
  have tr := ((BoundedTask.of_time walshReblock_task).on
    (fun p : WalshPayloadScheduled => p.1)).left (fun p => send p.2)
  apply tr.conform (fun _ => rfl) (fun _ => rfl)
  · intro p
    exact (send_prod (p.1.val, p.2)).symm
  · intro p
    rw [walshPayloadBankSetup, send_prod]

def walshPayloadBankRunWork (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : WalshPayloadScheduled) : ℕ :=
  walshSetupBankWork (walshPayloadBankSetup p) +
    walshPreparedBankWork k C e sign (walshPayloadBankSetup p)

theorem walshPayloadBank_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ C e : ℕ, BoundedTask
      (fun p : WalshPayloadScheduled => walshPayloadTransposeWork p.1 +
        walshPayloadBankRunWork k C e sign p)
      (fun p => max
        (((send p.1.val).count + walshPayloadTransposeWork p.1) + (send p.2).count)
        (size (walshPayloadBankSetup p) + walshPayloadBankRunWork k C e sign p))
      (fun p => send (p.1.val, p.2))
      (fun p => send (walshPreparedBankOut k sign (walshPayloadBankSetup p))) := by
  obtain ⟨C, e, bank⟩ := walshSetupPreparedBank_bounded k sign
  exact ⟨C, e, walshPayloadTranspose_bounded.compose (bank.on walshPayloadBankSetup)⟩

/-- Actual prepared packet rows meet the transpose guard, by their cell layout. -/
def walshPayloadRectAt {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) : WalshPayloadRect :=
  ⟨(tally (walshMomentLaneLength a W s), walshRowPayload a W N k x), by
    have hbank : walshRowPayload a W N k x = List.ofFn (fun j : Fin N =>
        List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
          Dusk.mark (asRecord width (x j c.val)))) := by
      rw [walshRowPayload, walshMomentPacketPrep_cells s pos width x]
      simp [walshPacketCell]
    simp only [hbank, tally_length]
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    exact List.length_ofFn⟩

theorem walshPayloadBankSetup_at {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sched : List (Tally × Tally)) :
    walshPayloadBankSetup (walshPayloadRectAt (a := a) (W := W) s pos width x, sched) =
      (walshRowBank a W width x, sched) := by
  unfold walshPayloadBankSetup walshPayloadRectAt
  dsimp only
  rw [tally_length, walshRowPayload, walshReblock_prep s pos width x, walshRowBank]

#print axioms walshPayloadTranspose_bounded
#print axioms walshPayloadBank_bounded
#print axioms walshPayloadRectAt
#print axioms walshPayloadBankSetup_at

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

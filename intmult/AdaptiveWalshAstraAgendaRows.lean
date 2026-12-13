/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraAgendaInputs
import OAI.Computability.NearSquareRoot.FixedCandidateThreshold

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
open DigitPacking PhysicalWalsh.GatherProgram
open FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Matrix
open SynchronizedLayers.ScheduleProgram FixedLayerTickets
noncomputable section
set_option maxHeartbeats 140000
set_option maxRecDepth 4096

variable {ok : Node → Prop} {n : ℕ}

theorem unpack (v : Directory n) (x : FixedCandidate.Array n) (hx : working v x) :
    ‖recordArray (ι := Fin (2^addressBits n)) x‖ ≤ (2:ℝ)^(13*addressBits n) := by
  let _ := BoxFin.modulus_neZero v
  exact ((ProductRecovery.pull (index v)).norm_map (recordArray (ι := Fin (2^addressBits n))
    x)).symm.le.trans hx

/-- Only used at actual width-guarded inputs. -/
theorem at_width {extra : ℕ} (h : widthGuard 2 (CoprimeBox.eventually_valid.choose + extra) ≤ n) :
    extra ≤ addressBits n ∧ 2 ≤ addressBits n := by
  have h' := widthGuard_addressBits h
  omega

/-- Supply the full on-bank certificate only for legal selector sizes. -/
def Available (ok : Node → Prop) := ∀ᶠ k : ℕ in atTop, ∀ σ ≤ k/2,
  ∃ g : Script k σ, g.Works ok


def RowSpec (ok : Node → Prop) (k₀ k : ℕ) (bits : Finset (Fin k)) (x : Fin (2^k) → Record k)
    (d : AgendaTrajectoryData (k := k) (σ := bits.card)) : Prop :=
  d.x = lift (gatherInput (gatherPerm bits) x) ∧
  (∀ j : Pos k bits.card, Eligible k₀ ok ⟨k,bits.card,d.state,j⟩) ∧
  let out : Fin (2^k) → Record k := Odd.finish bits.card
    (fun j => d.state (agenda k bits.card).length j.val)
  ‖recordArray out - WithLp.toLp 2 (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0
    (by simpa using bits.card_le_univ)) *ᵥ (fun j => value k (gatherInput (gatherPerm bits) x j)))‖ ≤
      1/(2:ℝ)^(50*k)

theorem row_of_script {k k₀ : ℕ} {bits : Finset (Fin k)} {g : Script k bits.card}
    (h : g.Works ok) (a : Sized k bits.card) (hk : k₀ ≤ k)
    (x : Fin (2^k) → Record k) (hx : ‖recordArray x‖ ≤ (2:ℝ)^(13*k)) :
    ∃ d, RowSpec ok k₀ k bits x d :=
  ⟨g.history (lift (gatherInput (gatherPerm bits) x)),rfl,
    h.eligible a hk bits x hx,h.gathered_error a bits x hx⟩

theorem size_of_pad {padFrom : ℕ} (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
    PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k)
    {k s : ℕ} (h : padFrom ≤ k) (hk : 2 ≤ k) (hs : s ≤ k/2) : Sized k s := by
  have hA : 2 ≤ walshArity k := walshArity_ge_two k
  apply sized_of_occ (by omega) hs
  simpa only [Nat.sub_add_cancel (show 1 ≤ walshArity k by omega)] using
    pad k h (walshArity k-1) s (by omega) hs

#print axioms row_of_script
#print axioms size_of_pad
#print axioms unpack
#print axioms at_width
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

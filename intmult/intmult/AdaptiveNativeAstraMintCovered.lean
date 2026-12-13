/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRows
import AdaptiveNativeAstraMintMeter

/-! A paid per-stage script suffices for a paid all-stages sweep. The
script may reorder its own local operations (e.g. hoist all preparations
outside the query loop); no per-query full bank exchange is required. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

namespace Score

def Covered (A : Score (WidePacket cutoff)) (parameter : ℕ) :=
  ∀ x : A.Family, ∃ s : FrameStage _ (fun i => send (A.start x i)) (fun i => send (A.endState x i).2),
    Nonempty (FieldMeter s parameter)

theorem cover {A : Score (WidePacket cutoff)} {t : Stroke A → List Packet}
    (h : A.AcrossRows (Entry.allowance parameter) t) (p : A.Tariff parameter t) :
    A.Covered parameter := by
  intro x
  obtain ⟨r,tr,pay⟩ := (h x).term
  exact ⟨r,tariff p (fun _ => ReadyMint.stages_pos _) x r tr pay⟩
end Score

namespace ReadyMint

theorem sweep : ∃ a, ∀ (e : ℕ) {k r : ℕ} (L : Ready k r), a + e ≤ r →
    ∀ t : Score.Stroke (score L) → List Packet,
    (score L).Rows (budget r e) t → (score L).Tariff r t → (score L).Covered r := by
  obtain ⟨d,h⟩ := issue
  refine ⟨d+11,?_⟩
  intro e k r L hr t g p
  have s : (score L).Scheduled (budget r d) := h L
  have pay := absorbed L (d := d+e) (by omega)
  exact Score.cover (Score.compress g s (mono (Nat.le_add_right d e))
    (mono (Nat.le_add_left e d)) pay) p

#print axioms sweep
end ReadyMint
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

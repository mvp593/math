/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIndexed
import AdaptiveNativeAstraPivotAtlas
import AdaptiveNativeAstraPivotDigits

namespace AdaptiveTape.AstraPivot.Basis
open OAI.Computability.NearSquareRoot.Interchange NativeAstraChart Digits
noncomputable section
set_option maxHeartbeats 1500000

/-- Physical big-endian ordinals, defined before the stage so that the
pivot construction can use the same order as the address atlas. -/
def wordIndex (p k : ℕ) : Word p (2^k) ≃ Fin (Fintype.card (Word p (2^k))) :=
  (packEquiv _ _).trans (finCongr (card_word p (2^k)).symm)

def labelIndex (p k : ℕ) : Lbl p k ≃ Fin (Fintype.card (Lbl p k)) :=
  ((Equiv.piCongrRight fun _ => wordIndex p k).trans (packEquiv _ _)).trans
    (finCongr (by simp [Lbl,Label]))

variable (p k : ℕ) [Fact p.Prime]

def minor := StrokeMinor.indexed (hammingLabelMatrix p (2^k)) (labelIndex p k)

theorem minor_valid : MinorROM.valid (hammingLabelMatrix p (2^k)) (minor p k) = true :=
  StrokeMinor.indexed_valid _ _

#print axioms minor_valid
end
end AdaptiveTape.AstraPivot.Basis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

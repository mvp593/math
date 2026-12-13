/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInversePreScaleExec

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord fromRecord record_roundtrip from AdaptiveWalshMomentPacket

abbrev WalshInversePrepInput := Tally × (Tally × (Tally × HermiteFraction))

def walshInverseMarkedPrep (p : WalshInversePrepInput) : Dusk.Pair :=
  Grid.spell (Grid.fit (p.1 ++ [()],(walshInverseEncodeExec p,walshZeroRow)))

theorem walshInverseMarkedPrep_poly : Poly walshInverseMarkedPrep := by
  have width : Easy (fun p : WalshInversePrepInput => p.1 ++ [()]) := by fun_prop
  exact (width.poly.pair (walshInverseEncodeExec_poly.pair (Easy.const walshZeroRow).poly)).compose
    (Grid.fit_easy.compose Grid.spell_easy).poly

theorem walshInverseMarkedPrep_bounded :
    ∃ C e : ℕ, let b (p : WalshInversePrepInput) := C*(size p+1)^e
    BoundedTask b (fun p => size p+b p) send (fun p => send (walshInverseMarkedPrep p)) := by
  obtain ⟨_,⟨e,C,h⟩,run⟩ := walshInverseMarkedPrep_poly
  exact ⟨C,e,BoundedTask.of_time (run.mono h)⟩

/-- The actual marked inverse input, not just the quotient register. -/
theorem walshInverseMarkedPrep_at {k : ℕ} {s : Shape} (width : s.w = componentBits k)
    (q : ℕ → HermiteFraction) (n : ℕ)
    (hv : hermiteFractionValid (walshInverseScaledFraction k (q n)))
    (hf : WalshRecordFitsAt k (walshInverseScaledFraction k (q n))) :
    walshInverseMarkedPrep (tally (componentBits k),tally (fractionBits k),tally (9*k),q n) =
      Dusk.mark (asRecord width (walshInverseEncodeRow width (fun i => walshInverseScaledFraction k (q i)) n)) := by
  unfold walshInverseMarkedPrep
  rw [walshInverseEncodeExec_at]
  have h : tally (componentBits k) ++ [()] = tally (componentBits k+1) := by
    unfold tally
    rw [List.replicate_add]
    rfl
  rw [h]
  change walshRecordPair k (walshRecordEncode _) = _
  rw [walshRecordPair_mark _ hv hf (by simp [tally_length])]
  unfold walshInverseEncodeRow
  rw [record_roundtrip]
  rfl

#print axioms walshInverseMarkedPrep_bounded
#print axioms walshInverseMarkedPrep_at
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

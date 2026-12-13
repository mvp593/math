/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalEncode

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket
open private querySign from AdaptiveWalshHermite

def walshFinalMark (k : ℕ) (p : WalshFinalCellInput) : Dusk.Pair :=
  walshFinalEncode k (walshFinalEncodeAtInput k (walshFinalCell p))

theorem walshFinalMark_accuracy {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let p := walshFinalLiveCellInput hw parent width x sign (rowPos a s g z t) j
    ‖value k (walshPairedRecordOfMark (k := k) (walshFinalMark k p)) -
      (querySign sign : ℂ) * value k (asRecord width (x j (rowPos a s g z t)))‖ ≤ 1/(2:ℝ)^(50*k) := by
  intro p
  have hv := walshFinalLiveCell_value hw parent width x sign g t z j
  have hk : 2 ≤ k := by have := criterion_of_log_two k hx; omega
  unfold walshFinalMark
  apply walshFinalEncodeAt_accuracy hk _ hv.1 hv.2.1
  · have hl : 0 < s.level := by omega
    have hnorm : ‖value k (asRecord width (x j (rowPos a s g z t)))‖ ≤ (2:ℝ)^(16*k) := by
      rw [value_asRecord]
      exact (nodeValues_entry_le (x j) (rowPos_lt_count s hl g z t hg)).trans (hsrc j)
    have hs : ‖(querySign sign : ℂ)‖ = 1 := by simp [querySign, norm_pow]
    rw [norm_mul,hs,one_mul]
    exact hnorm
  · change ‖complexRat (hermiteFractionValue (walshFinalCell p).1) (hermiteFractionValue (walshFinalCell p).2) - _‖ ≤ _
    rw [hv.2.2.1,hv.2.2.2,walshSpatialRat_eq]
    exact walshComplexSpatial_accuracy hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j

theorem walshFinalMark_bounded (k : ℕ) :
    ∃ C e : ℕ,
      let b (p : WalshFinalCellInput) := C*(size p+1)^e
      BoundedTask (fun p => b p + size (walshFinalCell p) +
          walshFinalEncodeBudget k (walshFinalEncodeAtInput k (walshFinalCell p)))
        (fun p => max (max (size p+b p) (2*size (walshFinalCell p)))
          (walshFinalEncodeBudget k (walshFinalEncodeAtInput k (walshFinalCell p))))
        send (fun p => send (walshFinalMark k p)) := by
  obtain ⟨C,e,h⟩ := walshFinalCell_bounded
  have prep : Easy (walshFinalEncodeAtInput k) := by unfold walshFinalEncodeAtInput; fun_prop
  have b := (BoundedTask.of_time prep).on walshFinalCell
  have c := (walshFinalEncode_bounded k).on (fun p : WalshFinalCellInput => walshFinalEncodeAtInput k (walshFinalCell p))
  refine ⟨C,e,?_⟩
  refine ((h.compose b).compose c).mono (fun _ => le_rfl) ?_
  intro p
  simp only [Nat.two_mul]
  exact le_rfl

#print axioms walshFinalMark_bounded
#print axioms walshFinalMark_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

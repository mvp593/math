/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPlates

/-! Pay all actual reached callbacks, including the ones whose input is
another callback output, out of the ledger's own reserve summand. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk.Plates
open OAI.Computability.IntegerMultiplication.Code (send size tally Tally Codec)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open InterchangeFrameExec InterchangeStepLedger Layout
open private guarded from AdaptiveNativeAstraChartCharge
noncomputable section
set_option maxHeartbeats 620000
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter} (p : Plates D)

theorem meter : Nonempty (FieldMeter p.exec parameter) := by
  obtain ⟨K,hK,h⟩ := charge D
  have hk : 0 ≤ K := zero_le_one.trans hK
  have each (i : WidePacket cutoff) (q : Packet) (hq : q ∈ p.calls i) :
      (N D i : ℝ) * packetVolume q ≤ K * (2 + packetLogWidth i.val) * packetVolume i.val := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq; exact h i d
  refine ⟨⟨fun i q hq => (p.short i q hq).2.2,1,K,hk,?_,K,hK,1,?_,?_⟩⟩
  · intro i; rw [trace,pow_one]
    have hl : 0 ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
    have hn : (0:ℝ) < N D i := by exact_mod_cast positive D i
    have hc : ((p.calls i).length:ℝ) ≤ 2*(N D i:ℝ)*a (D.job i) := by exact_mod_cast p.count i
    have hr : 2*(a (D.job i):ℝ) ≤ NativeLedger.frameTheta parameter i.val.n :=
      by
        change 2*(OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve parameter i.val.n:ℝ) ≤ _
        rw [OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_eq_hammingReserve]
        exact NativeLedger.two_mul_frameReserve_le_theta parameter i.val.n
    have hg := hc.trans ((le_of_eq (show 2*(N D i:ℝ)*a (D.job i) = N D i * (2*(a (D.job i):ℝ)) by ring)).trans
      (mul_le_mul_of_nonneg_left hr hn.le))
    apply le_of_mul_le_mul_left _ hn
    exact (guarded (p.calls i) (fun q => (packetVolume q : ℝ)) _ _ (each i)).trans
      ((mul_le_mul_of_nonneg_right hg (by positivity)).trans (le_of_eq (by ac_rfl)))
  · intro i q hq; rw [trace] at hq; rw [pow_one]
    have hn : (1:ℝ) ≤ N D i := by exact_mod_cast positive D i
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hn).trans (each i q hq)
  · obtain ⟨C,hC⟩ := p.price
    exact ⟨C,fun i => (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((hC i).trans (Nat.mul_le_mul_left _ (Entry.scale_le_allowance parameter i))))⟩

theorem certified : Scoped p.source p.target p.calls := ⟨p.exec,p.meter,p.trace⟩

theorem acts : p.source.Acts p.target := p.certified.acts

#print axioms meter
#print axioms certified
#print axioms acts
end
end AdaptiveTape.NativeAstraChart.Slab.Walk.Plates
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

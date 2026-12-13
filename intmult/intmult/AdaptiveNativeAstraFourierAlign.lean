/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierChart
import AdaptiveNativeAstraFourierPlan

/-! Exact chart/predictor hand-off at the strided bit ABI. -/
namespace AdaptiveTape.NativeFourier
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeLabelWire
open NativeGood NativeLarge NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ}

namespace Wire
variable (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))

include hJ in
theorem batch_Q (hn : (batch j hm).N = (finalBits j).length) (z : Fin (finalBits j).length) :
    (batch j hm).Q hn k z = Fin.cast (preserved j) (Layout.Q j k (Fin.cast (preserved j).symm z)) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := ((batch j hm).addr hn).surjective z
  obtain ⟨r,e,rfl⟩ := Axis.cat_surj r
  change Fin (cols j * pre j * capacity (m j)) at r
  obtain ⟨u,c,rfl⟩ := Axis.cat_surj r
  obtain ⟨l,u,rfl⟩ := Axis.cat_surj u
  change Fin (tail j * (src j).w) at e
  obtain ⟨t,d,rfl⟩ := Axis.cat_surj e
  let r := Axis.cat (Axis.cat l u) c
  let addr (t : Fin (tail j)) := (batch j hm).addr hn (i,Axis.cat r (Axis.cat t d))
  have hq : (batch j hm).Q hn k (addr t) = addr (step j k t) := by
    apply Eq.trans ((batch j hm).Q_at hn k i r (Axis.cat t d))
    exact congrArg (fun v => (batch j hm).addr hn (i,Axis.cat r v)) (batch_step j k hm t d)
  have he (v : Fin (tail j)) : (addr v).val = pos j l u (joint j hJ i c) v d :=
    flat j hm hJ hn l u i c v d
  exact hq.trans (Fin.ext ((he _).trans (chart_at j k l u (joint j hJ i c) t d
    (Fin.cast (preserved j).symm (addr t)) (he t)).symm))
end Wire

variable (H : Ready cutoff parameter) (i : WidePacket cutoff)

/-- Pullback in the actual residue-bank type (same index transport as
`NativeAstraChart.Residue.Qbank`). -/
theorem physical_Q (k : Fin (m (H.clock.radices.job i))) (z : Fin (destBits H.clock i).length) :
    (physicalPlan H i).B.Q (physicalPlan H i).size k z =
      Fin.cast (physicalPlan H i).length (Layout.Q (H.clock.radices.job i) k
        (Fin.cast (physicalPlan H i).length.symm z)) :=
  Wire.batch_Q _ (physicalArity H i) (physicalStride H i) k _ z

/-- This equality is on *arbitrary data*, so also applies to every
intermediate stage and to the fourth prediction on the correction. -/
theorem physical_query {p : ℕ} [Fact p.Prime] (k : Fin (m (H.clock.radices.job i)))
    (r : Fin (physicalPlan H i).B.R) (x : Fin (destBits H.clock i).length → ZMod p) :
    let L := physicalPlan H i
    Pencil.query (L.B.pencil p r) L.B.swaps (k.val+1) (L.B.pull L.size x r) =
      L.B.pull L.size (fun z =>
        (x z - x (Fin.cast L.length (Layout.Q (H.clock.radices.job i) k (Fin.cast L.length.symm z)))) / 2) r := by
  let L := physicalPlan H i
  have h : L.B.Q L.size k = fun z => Fin.cast L.length
      (Layout.Q (H.clock.radices.job i) k (Fin.cast L.length.symm z)) := funext (physical_Q H i k)
  have he := L.B.pull_query L.size k r x
  rw [h] at he
  exact he

#print axioms physical_Q
#print axioms physical_query
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

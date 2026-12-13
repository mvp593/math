/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRoll
import AdaptiveNativeAstraFourierPlan

/-! # The real padded packet, without a chart, mask, or row oracle -/
namespace AdaptiveTape.AstraPivot.Physical
open NativeFourier NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
open NativeAstraChart.Layout AdaptiveNativeStagePrime
open OAI.Computability.NearSquareRoot.AdaptiveTape
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev k (parameter : ℕ) (i : WidePacket cutoff) := stageRadixExponent parameter i.1.n

theorem modulus_eq (parameter : ℕ) (i : WidePacket cutoff) :
    Batch.modulus parameter i = stagePrime parameter i.1.n := value_stagePrimeWord _ _

local instance prime (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

theorem reserve_eq :
    a (H.clock.radices.job i) = OAI.Computability.NearSquareRoot.Interchange.hammingReserve
      (Batch.modulus parameter i) (k parameter i) := by
  rw [modulus_eq]; exact stageReserve_eq_hammingReserve parameter i.1.n

theorem labels_eq :
    (H.clock.radices.job i).1.geometry.labels = Fintype.card (Lbl (Batch.modulus parameter i) (k parameter i)) := by
  rw [modulus_eq,H.clock.radices.labels]; exact stageLabelCount_eq_card parameter i.1.n

def grouping : Grouping (physicalPlan H i).B (Batch.modulus parameter i) (k parameter i) :=
  let j := H.clock.radices.job i
  let e := (labelIndex (Batch.modulus parameter i) (k parameter i)).trans (finCongr (labels_eq H i).symm)
  let b := j.1.geometry.batches
  let h := ((Equiv.refl (Fin b)).prodCongr e).trans finProdFinEquiv
  ⟨place parameter (src j) (frag j) (a j) j.1.fragmentFits (reserve_eq H i),
    Fin b × Fin (pre j),Grouping.extend h⟩

def predict (x : Fin (destBits H.clock i).length → ZMod (Batch.modulus parameter i)) :=
  (grouping H i).apply (modulus_spec parameter i).2 (physicalPlan H i).size x

theorem predict_eq (x : Fin (destBits H.clock i).length → ZMod (Batch.modulus parameter i)) : predict H i x =
    (physicalPlan H i).B.predict (p := Batch.modulus parameter i) (physicalPlan H i).size x :=
  (grouping H i).apply_eq (modulus_spec parameter i).2 (physicalPlan H i).size x
end
#print axioms grouping
#print axioms predict_eq
end AdaptiveTape.AstraPivot.Physical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

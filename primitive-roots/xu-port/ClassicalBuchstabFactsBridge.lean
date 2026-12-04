import Artin.BuchstabPartition
import RoughDensityBridge
import BuchstabLogIdentity
import BuchstabJointContinuity

namespace PrimitiveRootPrimes

theorem classicalBuchstabFacts : Artin.BuchstabPartition.ClassicalBuchstabFacts := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hbhalf
    exact classicalLogKernelContinuous hb hbhalf
  · intro γ s hγ hs
    exact archived_density_nonnegative hγ hs
  · exact classicalBuchstabIntegralIdentity

#print axioms classicalBuchstabFacts

end PrimitiveRootPrimes

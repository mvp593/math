import SubmissionControls
import AcceptedSourcesBridge

namespace PrimitiveRootPrimes

theorem target_iff_bound_one : Target ↔ BigOSpeedrun.PrimitiveRoots.Bound 1 := by
  unfold Target BigOSpeedrun.PrimitiveRoots.Bound
  simp only [Rat.cast_one, Real.rpow_one]
  rfl

end PrimitiveRootPrimes

namespace Race

theorem bound : BigOSpeedrun.PrimitiveRoots.Bound 1 :=
  PrimitiveRootPrimes.target_iff_bound_one.mp archived_sources_prove_target

end Race

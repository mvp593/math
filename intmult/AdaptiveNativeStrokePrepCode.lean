/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignCode

namespace AdaptiveTape.StrokeMinor.StrokePrep43
open AdaptiveTape.AstraPivot AdaptiveTape.NativeSite.AstraMint Align36
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {p k m f : ℕ} [Fact p.Prime]

/-- Both directions use the pin computed by the deterministic chart. -/
theorem prepare_code43 (hp : 2 < p)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    (StrokeScript.compile hp f (.prepare e)).code =
      (StrokeScript.prepare (m := m) (n := 2 ^ f) (selPin e) (point e)
        (cval (p := p) (f := f)) (prime_unit hp f)).code :=
  (StrokeScript.chart_codes (m := m) (cval (p := p) (f := f)) (prime_unit hp f) (point e)).1

theorem restore_code43 (hp : 2 < p)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    (StrokeScript.compile hp f (.restore e)).code =
      Gate.back (StrokeScript.prepare (m := m) (n := 2 ^ f) (selPin e) (point e)
        (cval (p := p) (f := f)) (prime_unit hp f)).code :=
  congrArg Gate.back (StrokeScript.chart_codes (m := m) (cval (p := p) (f := f))
    (prime_unit hp f) (point e)).1

#print axioms prepare_code43
#print axioms restore_code43
end
end AdaptiveTape.StrokeMinor.StrokePrep43
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriMode
namespace Astra.Tri
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
def Z : ℤ := 2^80
def distN (a : ℤ) (i : ℕ) : ℤ := 51^2*2^68+a^2-51*2^19*a*(2*(i:ℤ)-65536)
def boxN (i : ℕ) (a : ℤ) := max (distN a i) (distN a (i+1))
def pairN (i n : ℕ) := boxN i (unitAN.getD n 0) + boxN i (unitBN.getD n 0)
def L (d : ℤ) := let u := 49*2^76-d; max 0 (min (5253*u-150*Z) (min (4950*u+23*Z) (4870*u+90*Z)))
def den : ℤ := 10^8*Z
def mixN (b : Mode) (d : ℤ) := max (89300000*Z) (den-A b*L d)
def check (i : ℕ) : Bool :=
  let d := boxN i (2^40)
  let P := d^12 * ((List.range 106).map (pairN i)).prod * 64^192
  let R := Z^12*(2*Z)^106*51^192
  decide (P*(16*d)^116 ≤ (14117:ℤ)^4*R*(49*Z)^116 ∧
    P*(mixN .low d)^232 ≤ (M .low)^4*R*den^232 ∧ P*(mixN .med d)^232 ≤ (M .med)^4*R*den^232)
set_option maxRecDepth 12000
set_option maxHeartbeats 0
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

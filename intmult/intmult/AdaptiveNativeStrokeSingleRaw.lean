/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSingleIssue
import AdaptiveNativeStrokeCommonCode
import AdaptiveNativeStrokeAxisBook
import AdaptiveNativeStrokeOddInverse

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open AstraPivot NativeSite.AstraMint PinWire EntryWire Align36 StrokeSingleIssueS45 FieldInv28 OddInv38
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev CommonArgs := BasicWire.Context × Tally × Geometry × Tally

def singleInput (z : CommonArgs × Point) : SingleIssueInput :=
  let q := z.1
  (q.1.1,q.1.2,q.2.1,q.2.2.1.1,q.2.2.2,invTally (q.2.1,q.2.2.1.1),z.2.2,axisBook q.2.2.1,z.2.1)

def singleRaw (z : CommonArgs × Point) := singleIssue (singleInput z)

theorem singleRaw_poly : Poly singleRaw := by
  have a : Poly (fun z : CommonArgs × Point => z.1.1.1) := by fun_prop
  have b : Poly (fun z : CommonArgs × Point => z.1.1.2) := by fun_prop
  have c : Poly (fun z : CommonArgs × Point => z.1.2.1) := by fun_prop
  have d : Poly (fun z : CommonArgs × Point => z.1.2.2.1.1) := by fun_prop
  have e : Poly (fun z : CommonArgs × Point => z.1.2.2.2) := by fun_prop
  have g : Poly (fun z : CommonArgs × Point => z.1.2.2.1) := by fun_prop
  have x : Poly (fun z : CommonArgs × Point => z.2.2) := by fun_prop
  have s : Poly (fun z : CommonArgs × Point => z.2.1) := by fun_prop
  have h := ((c.pair d).compose invTally_odd_poly).pair (x.pair ((g.compose axisBook_poly).pair s))
  exact (a.pair (b.pair (c.pair (d.pair (e.pair h))))).compose singleIssue_poly

variable {p k m f : ℕ} [Fact p.Prime]

theorem singleRaw_eq (hp : 2 < p) (width : ℕ) (j : Fin m) (s : Bool) (v : Lbl p k) :
    singleRaw (((tally width,tally m),tally (2^f),geometry p k,tally j.val),s,encLabel v) =
      (singleCode (f := f) j s v).map fun g =>
        (g.calls.map (BasicWire.ordinal width),ScanRaw.rawScans g) := by
  simp only [singleRaw,singleInput,axisBook_eq,ScanAxes.axes_eq_axesRank]
  change singleIssue (tally width,tally m,tally (2^f),tally p,tally j.val,
    invTally (tally (2^f),tally p),_,_,_) = _
  rw [invTally_oddPrime_pow_two f p Fact.out hp]
  exact (singleIssue_main width j s (cval (p := p) (f := f)) v).2.1

#print axioms singleRaw_poly
#print axioms singleRaw_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

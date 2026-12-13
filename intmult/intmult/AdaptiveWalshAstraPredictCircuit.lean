/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictDeterministic
import AdaptiveWalshAstraPredictPath

/-! The four predictor rows are computed by the explicit reached recurrence.
The external middle pass supplies only its two lifted outputs and check
jobs, not a preselected set of predictor results. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Lookup
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024

structure Circuit (p : Parent) where
  first : Driver p
  second : Driver p
  third : Driver p
  fourth : Driver p
  z : p.Bank
  fz : p.Bank
  middle : List Job
  order : middle.map Job.p = (checks p).map p.site

namespace Circuit
variable {p : Parent} (c : Circuit p) (x : p.Bank)

def px := evaluate p c.first .input x
def ppx := evaluate p c.second .px (c.px x)
def pppx := evaluate p c.third .ppx (c.ppx x)
def pz := evaluate p c.fourth .z c.z

def answer : p.Bank := tailOut ⟨p,c.pppx x,c.px x,c.fz,c.pz⟩

def ask : Path.CheckInput := (Mint.wire p,p.words x,p.words (c.px x))
def got : Path.CheckOutput := (p.words c.z,p.words c.fz)

def ordered := jobs p (Forecast.wrap p x c.first) .input x ++ c.middle ++
  jobs p (Forecast.wrap p (c.px x) c.second) .px (c.px x) ++
  jobs p (Forecast.wrap p (c.ppx x) c.third) .ppx (c.ppx x) ++
  jobs p (Forecast.wrap p c.z c.fourth) .z c.z

theorem sites : p.Ordered (c.ordered x) := by
  simp only [Parent.Ordered,ordered,List.map_append,jobs_ordered,c.order,Parent.trace,checks]

structure Valid (op : Cmd) (L : ℕ) : Prop where
  one : Legal p c.first .input x op L
  two : Legal p c.second .px (c.px x) op L
  three : Legal p c.third .ppx (c.ppx x) op L
  four : Legal p c.fourth .z c.z op L

#print axioms sites
end Circuit
end
end AdaptiveTape.SharedExecution.AstraPredict.Lookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

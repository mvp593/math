/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictFull
import AdaptiveWalshAstraPredictForecast

/-! Public conditional endpoint with no assumptions on execution of the
scalar predictor markers. Inputs are four reached rectangle recurrences and
the middle check path. No assertion of an implementation of the latter. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Forecast
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

structure Certificate (p : Parent) (op : Cmd) (L : ℕ) where
  good : Good p p.k
  x : p.Bank
  px : p.Bank
  ppx : p.Bank
  pppx : p.Bank
  z : p.Bank
  fz : p.Bank
  pz : p.Bank
  d₁ : Driver p
  d₂ : Driver p
  d₃ : Driver p
  d₄ : Driver p
  one : Predicts p d₁ .input op L x px
  two : Predicts p d₂ .px op L px ppx
  three : Predicts p d₃ .ppx op L ppx pppx
  four : Predicts p d₄ .z op L z pz
  middle : List Job
  sites : middle.map Job.p = (checks p).map p.site

namespace Certificate
variable {p : Parent} {op : Cmd} {L : ℕ} (a : Certificate p op L)

def path : Path p where
  x := a.x
  px := a.px
  ppx := a.ppx
  pppx := a.pppx
  z := a.z
  fz := a.fz
  pz := a.pz
  first := wrap p a.x a.d₁
  second := wrap p a.px a.d₂
  third := wrap p a.ppx a.d₃
  fourth := wrap p a.z a.d₄
  middle := a.middle
  order := a.sites
  e1 := (realize _ _ _ _ _ _ a.good.width a.good.high a.one).2
  e2 := (realize _ _ _ _ _ _ a.good.width a.good.high a.two).2
  e3 := (realize _ _ _ _ _ _ a.good.width a.good.high a.three).2
  e4 := (realize _ _ _ _ _ _ a.good.width a.good.high a.four).2

theorem arithmetic : Full.Arithmetic a.path op L :=
  ⟨(realize _ _ _ _ _ _ a.good.width a.good.high a.one).1,
   (realize _ _ _ _ _ _ a.good.width a.good.high a.two).1,
   (realize _ _ _ _ _ _ a.good.width a.good.high a.three).1,
   (realize _ _ _ _ _ _ a.good.width a.good.high a.four).1⟩
end Certificate

/-- All closure conditions concern the actual chronological ordered jobs,
well before the rank-erased count is taken. -/
theorem step (ok : Node → Prop) (op : Cmd) (L : ℕ) (a : (i : Active ok) → Certificate (parent i) op L)
    (initial : ∀ i, (a i).x = i.val.x)
    (terminal : ∀ i, (a i).path.answer = i.val.y)
    (children : ∀ i, ∀ j ∈ (a i).path.ordered, ok j.node)
    (mid : Middle parent (fun i => (a i).path)) :
    ∃ N K : ℕ, ∃ cmd : Cmd, Node.FundedStep (fun n => ok n ∧ N ≤ n.k) K cmd :=
  Full.step ok (fun i => (a i).path) ⟨fun i => (a i).good,initial,terminal,children⟩
    op L (fun i => (a i).arithmetic) mid

#print axioms Certificate.arithmetic
#print axioms step
end
end AdaptiveTape.SharedExecution.AstraPredict.Forecast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

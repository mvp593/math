/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictPredictor
import AdaptiveWalshVisitRepairTail

/-! A chronological repaired-core witness. The separate middle is exactly
`checkPX, checkX, inverseZ, inverseFZ` (and local solve/lift work); its
implementation is not assumed for any other calls. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter Tape
noncomputable section
set_option maxHeartbeats 1200000

def checks (p : Parent) := p.serialChecks .checkPX ++ p.serialChecks .checkX ++
    p.serialChecks .inverseZ ++ p.serialChecks .inverseFZ

/-- Names of intermediate banks are semantic, not advice. In particular
`px` enters both the physical check middle and the later predictor. -/
structure Path (p : Parent) where
  x : p.Bank
  px : p.Bank
  ppx : p.Bank
  pppx : p.Bank
  z : p.Bank
  fz : p.Bank
  pz : p.Bank
  first : Driver p
  second : Driver p
  third : Driver p
  fourth : Driver p
  middle : List Job
  order : middle.map Job.p = (checks p).map p.site
  e1 : image p first .input x = px
  e2 : image p second .px px = ppx
  e3 : image p third .ppx ppx = pppx
  e4 : image p fourth .z z = pz

namespace Path
variable {p : Parent} (a : Path p)

structure Ordinary (op : Cmd) (L : ℕ) : Prop where
  one : ReadyAt p op L a.first .input a.x
  two : ReadyAt p op L a.second .px a.px
  three : ReadyAt p op L a.third .ppx a.ppx
  four : ReadyAt p op L a.fourth .z a.z

def ordered := jobs p a.first .input a.x ++ a.middle ++ jobs p a.second .px a.px ++
    jobs p a.third .ppx a.ppx ++ jobs p a.fourth .z a.z

theorem sites : p.Ordered a.ordered := by
  simp only [Parent.Ordered,ordered,List.map_append,jobs_ordered,a.order,Parent.trace,checks]

theorem length : a.ordered.length = p.trace.length := by
  have h : a.ordered.map Job.p = p.trace.map p.site := a.sites
  simpa only [List.length_map] using congrArg List.length h

def tail : TailInput := ⟨p,a.pppx,a.px,a.fz,a.pz⟩

def answer : p.Bank := tailOut a.tail

theorem answer_eq : a.answer = scheduledRepairTailWith
    (fun (q : ℚ) (c d : p.Bank) => fun j => walshGrainMulAdd (encFraction q) (c j) (d j))
    a.px a.pppx a.pz a.fz := tailOut_eq a.tail

abbrev CheckInput := Header.Wire × Row × Row
abbrev CheckOutput := Row × Row

def ask : CheckInput := (Mint.wire p,p.words a.x,p.words a.px)
def got : CheckOutput := (p.words a.z,p.words a.fz)
def saved : Input := request p a.px
def pending := (a.ask,a.saved)
def resume := (a.got,a.saved)
def twoOut := (p.words a.ppx,a.resume)
def threeOut := (p.words a.pppx,a.resume)
def fourOut := (p.words a.pz, p.words a.pppx,p.words a.px,p.words a.fz,Mint.wire p)
def tailIn := (((p.words a.pppx,p.words a.px),(p.words a.fz,p.words a.pz)),Mint.wire p)
end Path

variable {I : Type} (P : I → Parent) (a : (i : I) → Path (P i))

def Middle := Pipe P (fun i => (a i).ask) (fun i => (a i).got) (fun i => (a i).middle)

theorem predictorTo (op : Cmd) (L : ℕ) (d : (i : I) → Driver (P i)) (src : CoreSource)
    (x y : (i : I) → (P i).Bank) (ok : ∀ i, ReadyAt (P i) op L (d i) src (x i))
    (e : ∀ i, image (P i) (d i) src (x i) = y i) :
    Pipe P (fun i => request (P i) (x i)) (fun i => (P i).words (y i))
      (fun i => jobs (P i) (d i) src (x i)) := by
  have h := predictor P op L d src x ok
  simp only [e] at h; exact h

#print axioms Path.sites
#print axioms Path.answer_eq
#print axioms predictorTo
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

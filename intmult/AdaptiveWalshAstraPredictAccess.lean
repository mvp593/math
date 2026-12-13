/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTariff
import AdaptiveWalshAstraPredictScript

/-! Decode the actual pin, never a precomputed table or a slice of the
bank. Each branch of the ordinary-marker command is itself uniform. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private halfCount numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024

inductive Mode where
  | seed
  | beginPass
  | inject

structure Address where
  p : Parent
  hw : p.s.w = componentBits p.k
  high : count (A p.k) p.s ≤ 2^(2*p.k)
  n : ℕ
  hn : n ≤ walshWindowDegree p.k

variable (mode : Mode)

def block (a : Address) : Tape.Block a.p.k := (a.n,match mode with
  | .seed => .start
  | .beginPass => .pencil
  | .inject => .horner)

def address (a : Address) := Tape.mark a.p (block mode a)

def q (a : Address) := match mode with
  | .beginPass => pencil a.p.k
  | _ => coefficient a.p.k a.n

def ideal (a : Address) := match mode with
  | .beginPass => halfCount a.p.k
  | _ => numeratorCoeff a.p.k a.n

theorem correct (a : Address) {w : ℕ} (x y : Dusk.Grain w) :
    walshGrainMulAdd (q mode a) x y = walshGrainMulAdd (exactFraction (ideal mode a)) x y := by
  cases mode
  · exact mac _ _ a.hn x y
  · exact Mac.substitute (pencil_correct _).1 (pencil_correct _).2 _ _
  · exact mac _ _ a.hn x y

theorem short (a : Address) : cost (q mode a) ≤ 6000 * walshShiftCount a.p.k := by
  cases mode
  · exact cost_coefficient ..
  · exact cost_pencil _
  · exact cost_coefficient ..

def scale (a : Address) := a.p.k

theorem gauge : Dom scale (fun a => size (address mode a)) := by
  have wire : Dom scale (fun a => size (Mint.wire a.p)) :=
    Mint.wire_dom.map (fun a : Address => (⟨a.p,a.hw,a.high⟩,.input))
  have deg : Mint.width.Has (fun k => tally (walshWindowDegree k)) := Mint.degree
  have d : Dom scale (fun a => size (tally (walshWindowDegree a.p.k))) := deg.extent.map scale
  apply ((wire.add d).add (Dom.const scale 40)).mono
  intro a
  have := a.hn
  change size (Mint.wire a.p,Tape.pin (block mode a)) ≤ _
  cases mode <;>
    simp only [block,Tape.pin,size_prod,size_tally,tally_length,size_nil,List.length_nil] <;> omega

def setup : Regime Address := ⟨scale,fun a => send (address mode a),gauge mode⟩

theorem access : (setup mode).Has (q mode) := by
  have whole : (setup mode).Has (address mode) := Regime.self
  have width : (setup mode).Has (fun a => tally a.p.k) :=
    Mint.readWidth Address.p Address.hw (whole.ez Easy.fst)
  have take {X : Type} [Codec X] {f : ℕ → X} (h : Mint.width.Has f) :
      (setup mode).Has (fun a => f a.p.k) := width.chain (Task.BT.map h scale)
  have n : (setup mode).Has (fun a => tally a.n) := whole.ez (Easy.snd.compose Easy.fst)
  have atIndex := ((take buffer_has).pair n).thenDo Radix.pick_poly
  cases mode
  · exact atIndex
  · exact take pencil_has
  · exact atIndex

theorem access_bounded : ∃ d C : ℕ, let t (a : Address) := C * (a.p.k+1)^d
    BoundedTask t t (fun a => send (address mode a)) (fun a => send (q mode a)) :=
  Mint.bounded_of_has (access mode)

#print axioms correct
#print axioms short
#print axioms access_bounded
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

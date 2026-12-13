/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictApply
import AdaptiveWalshAstraPredictCash

/-! The three array layouts on the parent machine: `(seed source,empty)`,
`(accumulator,saved)` and `(film total,source,saved)`. Only the active
bank goes into a child. Copies, clears and restoration are real commands. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitSpace Filter Route
open Tape (State Mark packed)
open private clearList_easy from AdaptiveWalshVisitZero
open private keep from AdaptiveWalshAstraPredictDispatch
open private paid from AdaptiveWalshAstraPredictOpen
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

structure Frame where
  addr : Address
  src : addr.p.Bank
  saved : addr.p.Bank
  total : addr.p.Bank

abbrev Frame.p (f : Frame) := f.addr.p

variable (mode : Mode) (f : Frame)

def incoming : State f.p := match mode with
  | .seed => (f.src,.atom false)
  | .beginPass => (f.src,send (f.p.words f.saved))
  | .inject => (f.total,send (f.p.words f.src,f.p.words f.saved))

def cell : Cell := ⟨f.addr,match mode with | .inject => f.saved | _ => f.src,
  match mode with | .inject => f.total | _ => fun _ => 0⟩

def park := match mode with
  | .seed => send (f.p.words f.src)
  | .beginPass => send (f.p.words f.src,f.p.words f.saved)
  | .inject => send (f.p.words f.saved)

def outgoing : State f.p := (result mode (cell mode f),park mode f)

def request := Tree.fork (send (address mode f.addr)) (packed f.p (incoming mode f))
def prepared := Tree.fork (input mode (cell mode f)) (park mode f)

private theorem unfold0 : f.p.words (fun _ => 0) = (f.p.words f.src).map clearPair :=
  (clearWords_eq f.p f.src).symm

private def seedIn (v : Mark × (List Dusk.Pair) × Tree) := ((v.1,v.2.1,v.2.1.map clearPair),v.2.1)
private def pencilIn (v : Mark × (List Dusk.Pair) × (List Dusk.Pair)) := ((v.1,v.2.1,v.2.1.map clearPair),v.2)
private def addIn (v : Mark × (List Dusk.Pair) × (List Dusk.Pair) × (List Dusk.Pair)) := ((v.1,v.2.2.2,v.2.1),v.2.2.2)

private theorem rearrange : BoundedTask (fun f => (request mode f).count)
    (fun f => (request mode f).count + (request mode f).count) (request mode) (prepared mode) := by
  have e {X Y : Type} [Codec X] [Codec Y] (x : Frame → X) (u : X → Y) (h : Easy u) :=
    BoundedTask.of_time (h.on x)
  have clear : Easy (List.map clearPair) := clearList_easy
  cases mode
  · have b := e (fun f => (address .seed f.addr,f.p.words f.src,Tree.atom false)) seedIn
      (by unfold seedIn; fun_prop)
    have eq (f : Frame) : prepared .seed f = send (seedIn (address .seed f.addr,f.p.words f.src,Tree.atom false)) := by
      simp only [prepared,park,input,banks,cell,Cell.p,unfold0 f]; rfl
    rw [show prepared .seed = _ from funext eq]
    exact b
  · have b := e (fun f => (address .beginPass f.addr,f.p.words f.src,f.p.words f.saved)) pencilIn
      (by unfold pencilIn; fun_prop)
    have eq (f : Frame) : prepared .beginPass f = send (pencilIn (address .beginPass f.addr,f.p.words f.src,f.p.words f.saved)) := by
      simp only [prepared,park,input,banks,cell,Cell.p,unfold0 f]; rfl
    rw [show prepared .beginPass = _ from funext eq]
    exact b
  · exact e (fun f => (address .inject f.addr,f.p.words f.total,f.p.words f.src,f.p.words f.saved)) addIn
      (by unfold addIn; fun_prop)

private theorem counts : (park mode f).count ≤ 3*f.p.volume ∧
    (packed f.p (incoming mode f)).count ≤ 5*f.p.volume := by
  have hv := volume_pos f.p
  have h (x : f.p.Bank) : (send (f.p.words x)).count ≤ f.p.volume := f.p.words_le x
  have a := h f.src
  have b := h f.saved
  have c := h f.total
  have d : (send (f.p.words f.src,f.p.words f.saved)).count ≤ 3*f.p.volume := by
    change (Tree.fork (send (f.p.words f.src)) (send (f.p.words f.saved))).count ≤ _
    rw [Tree.count]; omega
  cases mode <;> simp only [park,incoming,packed,Tree.count] <;> omega

theorem perform : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ f : Frame, Good f.p k → Run f.p cmd K (request mode f) (packed f.p (outgoing mode f)) := by
  obtain ⟨c,A,h⟩ := rearrange mode
  obtain ⟨d,C,g⟩ := apply_task mode
  obtain ⟨i,B,a⟩ := gauge mode
  refine ⟨c.join (keep d),A*15+(C+3+7)+2,?_⟩
  filter_upwards [paid B i,g] with k fund run f ok
  have hv := volume_pos f.p
  have cap : (request mode f).count ≤ 7*f.p.volume := by
    have b := (a f.addr).trans (fund f.p ok.eq ok.low)
    change (send (address mode f.addr)).count ≤ _ at b
    have := (counts mode f).2
    rw [request,Tree.count]; omega
  have first : Run f.p c (A*15) (request mode f) (prepared mode f) := by
    intro env r b hr
    have hs : A*((request mode f).count + (request mode f).count + 1) ≤ A*15*f.p.volume := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have t := (Nat.mul_le_mul_left A (show (request mode f).count+1 ≤ _ by omega)).trans hs
    exact (h f env r b hr).mono (t.trans (by ring_nf; omega)) (Nat.add_le_add_left hs _) hs
  exact first.join ((run (cell mode f) ok).keep (counts mode f).1)

#print axioms perform
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

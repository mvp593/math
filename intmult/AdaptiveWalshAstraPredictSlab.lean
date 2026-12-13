/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictSpool
import AdaptiveWalshAstraPredictScript
import AdaptiveWalshVisitZero

/-! Actual final scale from the finish marker plus live and saved bank.
Discard saved only here. Produce physical rounded coefficients on every
position at arbitrary positive depth and charge the whole materialization. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Phase
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice
open private clearList_easy fraction_size_le from AdaptiveWalshVisitZero
open private predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

structure Last where
  p : Parent
  hw : p.s.w = componentBits p.k
  high : count (A p.k) p.s ≤ 2^(2*p.k)
  x : p.Bank
  saved : p.Bank

abbrev Row := List Dusk.Pair

def scale (p : Parent) (x : p.Bank) : p.Bank := fun j =>
  walshGrainMulAdd (exactFraction (predictorScale p.k (stripe p j))) (x j) 0

def mark (p : Parent) := Tape.mark p (0,.finish)
def source (a : Last) := (mark a.p,a.p.words a.x,a.p.words a.saved)
def pads (a : Last) := (a.p.words a.x,a.p.words (fun _ => 0))
def dest (a : Last) := a.p.words (scale a.p a.x)
def finish (a : Last) := (dest a,Tree.atom false)

abbrev b (p : Parent) := 10000*walshShiftCount p.k
abbrev wide (p : Parent) := 768*p.k+2*b p+52
abbrev data (a : Last) := (entries a.p,pads a)
abbrev units (a : Last) := count (A a.p.k) a.p.s * (16384 * (wide a.p * b a.p))

private def layout (z : Tape.Mark × Row × Row) := (z.1.1,z.2.1,z.2.1.map clearPair)

private theorem rearrange : BoundedTask (fun a => size (source a)) (fun a => size (source a)+size (source a))
    (fun a => send (source a)) (fun a => send (Mint.wire a.p,pads a)) := by
  have c : Easy (List.map clearPair) := clearList_easy
  have e : Easy layout := by unfold layout; fun_prop
  exact (BoundedTask.of_time (e.on source)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => by simp only [source,layout,pads,clearWords_eq]; rfl)

private theorem slice : BoundedTask (fun a => 3*size (data a)+a.p.volume+units a)
    (fun a => 2*size (data a)+a.p.volume+16384*wide a.p) (fun a => send (data a)) (fun a => send (dest a)) := by
  have z := walshFixedPointSlice_bounded (fun a : Last => a.p.k) (fun a => count (A a.p.k) a.p.s)
    (fun a => b a.p) (fun a j => factor (stripe a.p j)) Last.x (fun _ _ => 0) (fun _ _ => cost _)
  refine z.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro a
  simp only [dest,scale,Parent.words,Function.comp_def,rounded]

def clock (m : ℕ) (a : Last) := size (source a) + (m + size (entries a.p)) +
  (3*size (data a)+a.p.volume+units a) + size (dest a)

def room (m : ℕ) (a : Last) := max (max (max (size (source a)+size (source a))
  (m + size (entries a.p)+size (pads a))) (2*size (data a)+a.p.volume+16384*wide a.p))
    (size (dest a)+size (dest a))

theorem slab : ∃ d C : ℕ, let m (a : Last) := C*(a.p.k+1)^d
    BoundedTask (fun a => clock (m a) a) (fun a => room (m a) a)
      (fun a => send (source a)) (fun a => send (finish a)) := by
  obtain ⟨d,C,r⟩ := entries_mint.bounded
  have pre := (r.on (fun a : Last => (⟨a.p,a.hw,a.high⟩,.input))).left (fun a => send (pads a))
  have last := BoundedTask.of_time ((Easy.identity.pair (Easy.const (Tree.atom false))).on dest)
  exact ⟨d,C,((rearrange.compose pre).compose slice).compose last⟩

theorem size_entries (p : Parent) (hs : walshShiftCount p.k ≤ p.k) : size (entries p) ≤ 60*p.volume := by
  have h (j : Fin (count (A p.k) p.s)) : size (factor (stripe p j)) ≤ 20000*p.k+3 := by
    apply (fraction_size_le _).trans
    have h : coeffWidth (factor (stripe p j)) ≤ b p := cost _
    unfold b at *; omega
  apply (PhysicalWalshBank.size_rows_le _ _ h).trans
  have e := Nat.mul_le_mul_left (count (A p.k) p.s) (show 20000*p.k+3+1 ≤ 60*(384*p.k+24) by omega)
  unfold Parent.volume; ring_nf at e ⊢; omega

#print axioms slab
#print axioms size_entries
end
end AdaptiveTape.SharedExecution.AstraPredict.Phase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

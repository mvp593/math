/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictSlab
import AdaptiveWalshAstraPredictApply
import AdaptiveWalshAstraPredictCash

/-! Time and arena at the actual final marker, including construction of
the per-position words. The word length is a factor on time only. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Phase
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Filter Route AdaptiveWalshVisitSpace
open private paid from AdaptiveWalshAstraPredictOpen
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

private theorem unit_cost (a : Last) (h : walshShiftCount a.p.k ≤ a.p.k) :
    units a ≤ 11000000000*walshShiftCount a.p.k*a.p.volume ∧ 16384*wide a.p ≤ 1000000*a.p.volume := by
  let n := count (A a.p.k) a.p.s
  have hn : 0 < n := Nat.mul_pos a.p.s.pref_pos (stride_pos _)
  have hw : wide a.p ≤ 60*(384*a.p.k+24) := by unfold wide b; omega
  have w : n*wide a.p ≤ 60*a.p.volume := by
    have x := Nat.mul_le_mul_left n hw
    change n*wide a.p ≤ 60*(n*(384*a.p.k+24)+1)
    ring_nf at x ⊢; omega
  have e := (Nat.le_mul_of_pos_left _ hn).trans w
  refine ⟨?_,by omega⟩
  have t := Nat.mul_le_mul_left (16384 * (10000*walshShiftCount a.p.k)) w
  change n*(16384*(wide a.p*(10000*walshShiftCount a.p.k))) ≤ _
  refine le_trans (b := 9830400000*walshShiftCount a.p.k*a.p.volume) ?_
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  ring_nf at t ⊢; exact t

private theorem estimates (a : Last) (m : ℕ) (h : walshShiftCount a.p.k ≤ a.p.k)
    (hm : m ≤ a.p.volume) (hw : size (Mint.wire a.p) ≤ a.p.volume) :
    clock m a + 1 ≤ 11000000000*(walshShiftCount a.p.k+1)*a.p.volume ∧
    room m a + 1 ≤ 11000000000*a.p.volume := by
  have hv := volume_pos a.p
  have x := a.p.words_le a.x
  have y := a.p.words_le a.saved
  have z := a.p.words_le (fun _ => 0)
  have d : size (dest a) ≤ a.p.volume := a.p.words_le _
  have hs : size (source a) ≤ 40*a.p.volume := by
    simp only [source,mark,Tape.mark,Tape.pin,size_prod,size_tally,tally_length,size_nil] at hw ⊢; omega
  have hp : size (pads a) ≤ 3*a.p.volume := by simp only [pads,size_prod]; omega
  have he := size_entries a.p h
  have hd : size (data a) ≤ 64*a.p.volume := by rw [data,size_prod]; dsimp only; omega
  obtain ⟨time,mem⟩ := unit_cost a h
  unfold clock room
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem close : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ a : Last, Good a.p k → Horner.Run a.p cmd K (send (source a)) (send (finish a)) := by
  obtain ⟨d,C,cmd,A,h⟩ := slab
  obtain ⟨i,B,w⟩ := Mint.wire_dom
  refine ⟨cmd,A*11000000000,?_⟩
  filter_upwards [paid C d,paid B i,Horner.shifts_eventual] with k hc hb hs a g env r base hr
  obtain ⟨t,s⟩ := estimates a _ (by rw [g.eq]; exact hs) (hc a.p g.eq g.low)
    ((w (⟨a.p,a.hw,a.high⟩,.input)).trans (hb a.p g.eq g.low))
  have q := Nat.mul_le_mul_left A t
  have v := Nat.mul_le_mul_left A s
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at q
  rw [← Nat.mul_assoc] at v
  exact (h a env r base hr).mono q (Nat.add_le_add_left v _) v

theorem grant : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ a : Last, Good a.p k → Tape.Credit.Ticket a.p cmd (K*a.p.volume) (mark a.p)
      (Tape.packed a.p (a.x,send (a.p.words a.saved))) (Tape.packed a.p (scale a.p a.x,Tree.atom false)) := by
  obtain ⟨cmd,K,h⟩ := close
  refine ⟨cmd,K,?_⟩
  filter_upwards [h] with k run a g env r base hr
  have e : Tape.Credit.extra a.p (mark a.p) = walshShiftCount a.p.k := by
    simp [Tape.Credit.extra,mark,Tape.mark,Tape.pin]
  exact (run a g env r base hr).mono (by rw [e]; exact le_of_eq (by ring)) le_rfl le_rfl

#print axioms close
#print axioms grant
end
end AdaptiveTape.SharedExecution.AstraPredict.Phase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

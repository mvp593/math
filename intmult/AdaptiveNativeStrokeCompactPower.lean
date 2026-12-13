/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeExpandFast
import AdaptiveNativeAstraMintWidths
import AdaptiveNativeAstraMintSpeed

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeSite.AstraMint OAI.Computability.NearSquareRoot.PhysicalWalsh
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512

/-- The radix itself can grow much faster than the control width. Compress it
before the program loop; only the final power needs to be printed in unary. -/
theorem compactPower {I : Type} {R N n e : I → ℕ} (hn : ∀ i, n i ≤ N i)
    (he : Dom R e) (hp : ∀ i, n i ^ e i ≤ N i) :
    Fast R N (fun i => (tally (n i),tally (e i))) (fun i => tally (n i ^ e i)) := by
  have nb : Dom (overhead R N) (fun i => size (born (n i))) := by
    apply domWord
    refine ((Dom.base _).add (Dom.const _ 1)).mono ?_
    intro i
    refine (AdaptiveNativeStagePrime.born_length_le_clog_add_one _).trans (Nat.add_le_add ?_ le_rfl)
    exact (Nat.clog_mono_right 2 ((hn i).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)
  have ed : Dom (overhead R N) e := he.sub ((Dom.base _).mono (fun _ => Nat.le_add_right ..))
  let short := fun i => (born (n i),tally (e i))
  let r : Regime I := { scale := overhead R N, header := fun i => send (short i),
                        gauge := domPair nb (domTally ed) }
  have self : r.Has short := Regime.self
  have base : Figure r n := ⟨_,fpart self,fun _ => birthValue _⟩
  have expo : Realizes r e := spart self
  have print : Fast R N short (fun i => tally (n i ^ e i)) :=
    Fast.mint (r := r) rfl (fun _ => rfl) (Mint.tally (base.repeated expo))
      ((Cost.vol R N).mono hp).unary
  have inp := ((Cost.vol R N).mono hn).unary.pair (Cost.small N he).unary
  have read : Easy (fun z : Tally × Tally => (born z.1.length,z.2)) :=
    (Easy.fst.compose easy_chart).pair Easy.snd
  have prep : Fast R N (fun i => (tally (n i),tally (e i))) short :=
    (Fast.easy inp read).eq (fun i => by simp only [short,tally_length])
  exact prep.thenDo print

theorem powers {I : Type} {R N f : I → ℕ} (h : ∀ i, 2 ^ f i ≤ N i) : Powers R N f :=
  fun _ he hp => compactPower h he hp

#print axioms compactPower
#print axioms powers
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

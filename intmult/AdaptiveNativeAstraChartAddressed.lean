/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartBare

/-! Header-free dynamic mixed script entry: one pair of physical slot
tallies per step, and only one input row per script. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk.Plates
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec Layout
open private fund from AdaptiveNativeAstraChartPlates
open private push from AdaptiveNativeAstraChartBare
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter} (p : Plates D)

def raw : Stock cutoff parameter (List Bare) where
  get i := (p.input i).map bare
  paid := by
    obtain ⟨K,h⟩ := (Pass.easy (stock_paid p.source) _ bare_easy.mapping).counts.2
    refine ⟨K*2,fun i => (h i).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add_left (Plan.positive (parameter := parameter) i) _).trans (Nat.two_mul _).symm.le

abbrev steps (i : WidePacket cutoff) := ((p.rows i).flatMap Job.plan).length

theorem steps_bound (i : WidePacket cutoff) : p.steps i ≤ (p.rows i).length * a (D.job i) := by
  unfold steps; generalize p.rows i = l
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul l.length,Nat.add_comm (_*_)]
    exact Nat.add_le_add d.small ih

theorem replicate_price (i : WidePacket cutoff) : (p.steps i+1)*size (compact (D.job i)) ≤
    2880*Entry.scale parameter i 100000 := by
  have hc := (compact_paid (job_slack D i)).trans (Nat.mul_le_mul_left _ (paid _))
  have hn : p.steps i+1 ≤ 2*N D i*(a (D.job i)+1) := by
    have hh := (p.steps_bound i).trans (Nat.mul_le_mul_right _ (p.bound i))
    have hp := positive D i; rw [Nat.mul_add _ _ 1,Nat.mul_one]; omega
  refine (Nat.mul_le_mul hn hc).trans ?_
  have eq (x y z : ℕ) : x*y*(80*z) = 80*(x*(y*z)) := by ac_rfl
  rw [eq]; exact (Nat.mul_le_mul_left _ (fund D i)).trans (le_of_eq (Nat.mul_assoc 80 36 _).symm)

private theorem liftRows (m : Stock cutoff parameter Radices.Meta) (x : Stock cutoff parameter (List Bare))
    (y : Stock cutoff parameter (List wire)) (n : WidePacket cutoff → ℕ) (z : WidePacket cutoff → Compact)
    (hn : ∀ i, (slotsOf (x.get i)).length = n i)
    (hz : Pass (Setup.scale (parameter := parameter)) m.get z)
    (hc : ∀ i, (n i+1)*size (z i) ≤ 2880*Entry.scale parameter i 100000)
    (he : ∀ i, attachAll (List.replicate (n i) (z i),x.get i) = y.get i) :
    Scoped (m.pair x) y (fun _ => []) := by
  have h := stock_paid (m.pair x)
  have hu : Pass (Setup.scale (parameter := parameter)) (m.pair x).get x.get := Pass.easy h _ Easy.snd
  have ht : Pass (Setup.scale (parameter := parameter)) (m.pair x).get m.get := Pass.easy h _ Easy.fst
  have hs : Pass (Setup.scale (parameter := parameter)) (m.pair x).get (fun i => tally (n i)) :=
    ((hu.post slotsOf slots_easy).post ruler (by fun_prop)).eq
      (fun i => by rw [← recover_tally (ruler _),Code.ruler_length,hn])
  have hp : NativeAstraChart.Fits (Setup.scale (parameter := parameter)) (fun i => (n i+1)*size (z i)) :=
    ⟨2880,fun i => (hc i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact Scoped.costed ((((duplicate hs (ht.trans hz) hp).pair hu).post attachAll attachAll_easy).eq he)

theorem addressed : Scoped (D.metaStock.pair p.raw) p.target p.calls := by
  have hs : ∀ i, (slotsOf (p.raw.get i)).length = p.steps i := by
    intro i; simp only [raw,input,push,List.length_map,steps]
  have hz : Pass (Setup.scale (parameter := parameter)) D.metaStock.get (fun i => compact (D.job i)) := by
    simp only [metaStock]; exact Setup.compact_pass D
  exact (liftRows _ _ p.source _ _ hs hz p.replicate_price (fun i => attachAll_eq (p.rows i))).before p.certified

#print axioms replicate_price
#print axioms addressed
end
end AdaptiveTape.NativeAstraChart.Slab.Walk.Plates
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

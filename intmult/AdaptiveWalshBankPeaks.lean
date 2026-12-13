/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankCost
import AdaptiveWalshBankRoom
import AdaptiveWalshStrokePeaks

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open AstraPredict AstraPredict.Pencil.Film
noncomputable section
set_option maxHeartbeats 390000

structure Peaks (p : Parent) (U ε D : ℝ) : Prop where
  panel : U ≤ D
  gather : sumPeak p.k U ≤ D
  common : commonPeak p U ε ≤ D
  source : amplitude p U (axisBound p.k) ε ≤ D
  middle : mixPeak p U ε ≤ D
  deliver : freePeak p U ε ≤ D
  total : sweepPeak p U ε ≤ D

theorem Room.peaks {p : Parent} {B z D T U : ℝ} (a : Room p.k (span p) B z D T)
    (u : At p B U 4 37) : Peaks p U (span p * z) D := by
  have ep := a.reset (Major.start p.k a.spatial a.seed.base le_rfl).space (by decide) (by decide)
  have m : 0 ≤ massBound p.k := by unfold massBound; positivity
  have l := ep.batch (by unfold axisBound; positivity : 0 ≤ axisBound p.k) (axis_reserve p.k)
  have g := u.batch (Nat.cast_nonneg _) (cast_reserve (k := p.k) (n := 1)
    (x := (Gather.labels p.k).length) (by simpa using labels_W p.k) (by decide))
  have c := ((ep.batch (by positivity) (common_reserve p.k)).plus g.space).twice
  have s := (l.plus u.space).twice
  have mix := ((s.batch m (mass_reserve p.k)).plus a.one).batch (Nat.cast_nonneg _)
    (cast_reserve (pairs_W p.k) (by decide))
  have free := (l.plus mix.space).twice
  have v := ((c.batch m (mass_reserve p.k)).plus a.one).batch (Nat.cast_nonneg _) (entries_reserve p.k)
  have cf := rect_reserve p.k
  have h := ((u.batch (norm_nonneg _) (half_reserve p.k)).plus a.one).plus
    (v.batch (Nat.cast_nonneg _) ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans cf))
  have f := free.batch (Nat.cast_nonneg _) ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans cf)
  exact ⟨a.cap u (by decide) (by decide),a.cap g (by decide) (by decide),
    a.cap c (by decide) (by decide),a.cap s (by decide) (by decide),
    a.cap mix (by decide) (by decide),a.cap free (by decide) (by decide),
    a.cap (h.plus f) (by decide) (by decide)⟩

#print axioms Room.peaks
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

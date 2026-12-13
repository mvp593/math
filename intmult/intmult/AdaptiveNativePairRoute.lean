/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI
import AdaptiveNativePairSizes
import AdaptiveNativePairRun

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativePairStage NativeDigitTile NativeTileSizes
noncomputable section

theorem meter_mono {d : ℕ} (hd : 2 ≤ d) (i : Shape) : meter 2 i ≤ meter d i := by
  unfold meter
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)

/-- Easy reassociation components: `side` is definitionally
`(x.1.1, f.1, x.2)` and `args` is `(f.2, x.1.2)` by the ABI `reindex`. -/
theorem reassoc_eq (q : Enabled) :
    ((job q).side, (job q).args) =
      ((q.val.2.2.1.1, q.val.2.1.1, q.val.2.2.2), (q.val.2.1.2, q.val.2.2.1.2)) := by
  rw [Prod.ext_iff]
  exact ⟨rfl, Prod.ext (reindex q) rfl⟩

/-- Canonical size bounds (`AdaptiveNativePairSizes`): `size f, size x ≤ 100 * meter d i`. -/
theorem size_bounds (d : ℕ) (hd : 2 ≤ d) (q : Enabled) :
    size q.val.2.1 ≤ 100 * meter d q.val.1 ∧ size q.val.2.2 ≤ 100 * meter d q.val.1 :=
  ⟨factor_size_le hd q.2.1, state_size_le hd q.2.2⟩

/-- Easy reassociation to `(side, args)`, priced into `meter 2`, parked on
the spectator `q.val.2.2.1` via `.right`. -/
theorem fork_bounded :
    BoundedTask (fun q : Enabled => meter 2 q.val.1) (fun q : Enabled => meter 2 q.val.1)
      (fun q => .fork (send q.val.2.2.1) (send q.val.2))
      (fun q => .fork (send q.val.2.2.1) (send ((job q).side, (job q).args))) := by
  have hφ : Easy (fun y : Factor × State =>
      ((y.2.1.1, y.1.1, y.2.2), (y.1.2, y.2.1.2))) := by fun_prop
  have raw0 := BoundedTask.of_time (hφ.on (fun q : Enabled => q.val.2))
  have raw : BoundedTask (fun q : Enabled => size q.val.2)
      (fun q => (send q.val.2).count + size q.val.2)
      (fun q => send q.val.2)
      (fun q => send ((job q).side, (job q).args)) :=
    raw0.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun q => congrArg send (reassoc_eq q).symm)
  refine (raw.right (fun q => send q.val.2.2.1)).bound 1000 1000 ?_ ?_ <;> intro q
  · have hb := size_bounds 2 le_rfl q
    have hsplit : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hx1 : size q.val.2.2.1 ≤ size q.val.2.2 := by simp only [size_prod]; omega
    change size q.val.2.2.1 + size q.val.2 + 1 ≤ 1000 * (meter 2 q.val.1 + 1)
    omega
  · have hb := size_bounds 2 le_rfl q
    have hsplit : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hx1 : size q.val.2.2.1 ≤ size q.val.2.2 := by simp only [size_prod]; omega
    change size q.val.2 + size q.val.2 + size q.val.2.2.1 + 1 ≤
      1000 * (meter 2 q.val.1 + 1)
    omega

/-- One `step` at clock `meter d` (`d ≥ 2`), conditional on the `Job` task
`solve` priced by `Job.meter d`, with the spectator `q.val.2.2.1` parked
via `.right`. -/
theorem step_bounded (d : ℕ) (hd : 2 ≤ d)
    (solve : BoundedTask (fun j : Job => j.meter d) (fun j : Job => j.meter d)
      (fun j => send (j.side, j.args)) (fun j => send j.result)) :
    BoundedTask (fun q : Enabled => meter d q.val.1) (fun q : Enabled => meter d q.val.1)
      (fun q => send q.val.2) (fun q => send (step q.val.2)) := by
  have hfork : BoundedTask (fun q : Enabled => meter d q.val.1)
      (fun q : Enabled => meter d q.val.1)
      (fun q => .fork (send q.val.2.2.1) (send q.val.2))
      (fun q => .fork (send q.val.2.2.1) (send ((job q).side, (job q).args))) :=
    fork_bounded.mono (fun q => meter_mono hd q.val.1) (fun q => meter_mono hd q.val.1)
  have hprep0 : Easy (fun y : Factor × State => (y.2.1, y)) := by fun_prop
  have hprep : BoundedTask (fun q : Enabled => size q.val.2)
      (fun q => size q.val.2 + size q.val.2)
      (fun q => send q.val.2)
      (fun q => .fork (send q.val.2.2.1) (send q.val.2)) :=
    (BoundedTask.of_time (hprep0.on (fun q : Enabled => q.val.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun q => by simp [send_prod])
  have hjob := (solve.on job).right (fun q => send q.val.2.2.1)
  refine (((hprep.compose hfork).compose hjob).bound 1000 1000 ?_ ?_).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q => by rw [step_eq q]; rfl) <;> intro q
  · have hb := size_bounds d hd q
    have hsplit : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hx1 : size q.val.2.2.1 ≤ size q.val.2.2 := by simp only [size_prod]; omega
    have hjm : (job q).meter d = meter d q.val.1 := rfl
    change size q.val.2 + meter d q.val.1 + (size q.val.2.2.1 + (job q).meter d) + 1 ≤
      1000 * (meter d q.val.1 + 1)
    rw [hjm]
    omega
  · have hb := size_bounds d hd q
    have hsplit : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hx1 : size q.val.2.2.1 ≤ size q.val.2.2 := by simp only [size_prod]; omega
    have hjm : (job q).meter d = meter d q.val.1 := rfl
    change max (max (size q.val.2 + size q.val.2) (meter d q.val.1))
        (meter d q.val.1 + size q.val.2.2.1) + 1 ≤ 1000 * (meter d q.val.1 + 1)
    rw [hjm] at *
    omega

/-- Unconditional one-step task: use the canonical `NativePairStage.run`
witness `d ≥ 2` for the `Job` solve, reassociation/reindex, and `.right`
spectator pricing by `meter d`. -/
theorem step_bounded_run :
    ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun q : Enabled => meter d q.val.1)
      (fun q : Enabled => meter d q.val.1)
      (fun q => send q.val.2) (fun q => send (step q.val.2)) := by
  obtain ⟨d, hd, solve⟩ := NativePairStage.run
  exact ⟨d, hd, step_bounded d hd solve⟩

#print axioms reassoc_eq
#print axioms size_bounds
#print axioms fork_bounded
#print axioms step_bounded
#print axioms step_bounded_run
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

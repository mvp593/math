/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalBoxWalshFrames
import OAI.Computability.NearSquareRoot.PhysicalWalshGroupedCommand
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceRateCommand
import OAI.Computability.NearSquareRoot.PhysicalWalshPositionCommand
import AdaptiveWalshSelected

set_option maxHeartbeats 2400000

/-! The actual synchronized row mask fits the adaptive grouped sweep's
half-width padding guard. -/

namespace OAI.Computability.NearSquareRoot.BoxFin

/-- Mapping active blocks to physical address bits cannot increase their
count. The CRT box has at least two address bits per designated block. -/
theorem selected_card_le_half {k : ℕ} (hb : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (hk : 2 ≤ k) (a : Finset (Fin ((CoprimeBox.box k).length / 4))) :
    (a.image (selectedPosition hb)).card ≤ k / 2 := by
  have hwidth : 2 ≤ BoxScale.width k := by
    have hlog : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
    unfold BoxScale.width
    omega
  have haxes := hb.axisCount
  have hquotient := Nat.zero_le (k / BoxScale.width k)
  have hblocks : (CoprimeBox.box k).length / 4 ≤ k / BoxScale.width k := by omega
  have hcount := Finset.card_le_univ a
  rw [Fintype.card_fin] at hcount
  have hmass := Nat.mul_le_mul_left ((CoprimeBox.box k).length / 4) hwidth
  have hfits := (Nat.mul_le_mul_right (BoxScale.width k) hblocks).trans
    (Nat.div_mul_le_self k (BoxScale.width k))
  exact Finset.card_image_le.trans (hcount.trans (by omega))

end OAI.Computability.NearSquareRoot.BoxFin

namespace OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled Controlled.Reflections KernelPass PhysicalWalshNode

/-- One position-table command with width-dependent resource bounds. The
forward and inverse routing calls use the same command. -/
abbrev PositionTaskAt (K : ℕ) (T A : ℕ → ℕ) :=
  BoundedTask (fun q : {v : PositionInput // K ≤ v.k} => T q.val.k) (fun q => A q.val.k)
    (fun q => send (table q.val.positions, Odd.words q.val.row))
    (fun q => send (Odd.words (q.val.row ∘ (BoxFin.bitAddress q.val.positions).symm)))

/-- The command-level version of the width-dependent position task. -/
abbrev PositionRunsAtBudget (cmd : Cmd) (K : ℕ) (T A : ℕ → ℕ) :=
  EffectiveBoundedTask.Runs cmd
    (fun q : NativeInput K => T q.val.k) (fun q => A q.val.k)
    (fun q => send (table q.val.positions, Odd.words q.val.row))
    (fun q => send (Odd.words (q.val.row ∘ (BoxFin.bitAddress q.val.positions).symm)))

theorem positionRunsAtBudget_of_native {native : Cmd} {K : ℕ} {T A : ℕ → ℕ}
    (h : NativeAt native (fun q : NativeInput K => T q.val.k) (fun q => A q.val.k)
      (fun q => flatBitPullback q.val.positions)) :
    PositionRunsAtBudget (positionCmd native) K
      (fun k => T k + Odd.volume k) (fun k => A k + Odd.volume k) :=
  positionCmd_runs h

/-- Compile the selection flags, gather the low field, run the grouped pass,
and restore the original address order. The gathered result may depend on
the template chosen for each input. -/
theorem gatheredTaskAt {I : Type} {K : ℕ}
    (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (x v : (i : I) → Fin (2 ^ k i) → Record (k i))
    (T A : ℕ → ℕ) (TG AG : I → ℕ) (large : ∀ i, K ≤ k i)
    (route : PositionTaskAt K T A)
    (grouped : BoundedTask TG AG
      (fun i => send ((tally (k i), tally (bits i).card),
        Pieces.words (2 ^ k i) (lift (gatherInput (gatherPerm (bits i)) (x i)))))
      (fun i => send (Odd.words (v i)))) :
    BoundedTask (fun i => T (k i) + TG i + 2 * Odd.volume (k i))
      (fun i => max (A (k i)) (AG i) + 402 * Odd.volume (k i) + 1)
      (fun i => send (flags (bits i), Odd.words (x i)))
      (fun i => send (Odd.words (v i ∘ BoxFin.bitAddress (gatherPerm (bits i))))) := by
  let s i := (bits i).card
  let pos i := gatherPerm (bits i)
  let u i := gatherInput (pos i) (x i)
  let forwardArg (i : I) : {v : PositionInput // K ≤ v.k} := ⟨⟨k i, pos i, x i⟩, large i⟩
  let inverseArg (i : I) : {v : PositionInput // K ≤ v.k} := ⟨⟨k i, (pos i).symm, v i⟩, large i⟩
  have hinner : BoundedTask TG AG
      (fun i => send ((tally (k i), tally (s i)), Odd.words (u i)))
      (fun i => send (Odd.words (v i))) := by
    apply grouped.conform (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
    intro i
    rw [lift_words]
  have hcard (i : I) : s i ≤ k i := by simpa [s] using (bits i).card_le_univ
  have reverse : BoundedTask (fun i => T (k i)) (fun i => A (k i))
      (fun i => send (table (pos i).symm, Odd.words (v i)))
      (fun i => send (Odd.words (v i ∘ BoxFin.bitAddress (pos i)))) := by
    apply (route.on inverseArg).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro i
    simp only [inverseArg, BoxFin.bitAddress_symm, Equiv.symm_symm]
  have routed := conjugate k s hcard pos x u v (fun i => v i ∘ BoxFin.bitAddress (pos i))
    (fun i => T (k i)) (fun i => A (k i)) TG AG
    (route.on forwardArg) hinner reverse
  have scan : BoundedTask (fun m => Odd.volume m.length) (fun m => Odd.volume m.length) send
      (fun m : List Bool => send (control (m.count true) (GatherMask.perm m))) :=
    ⟨maskCmd, GatherMask.control_volume.choose_spec⟩
  have prepare := (scan.on (fun i => flags (bits i))).left (fun i => send (Odd.words (x i)))
  have packet (i : I) : control ((flags (bits i)).count true) (GatherMask.perm (flags (bits i))) =
      control (s i) (pos i) := (control_eq (bits i)).symm
  simp only [packet] at prepare
  apply (prepare.compose routed).mono
  · intro i
    rw [flags_length]
    omega
  · intro i
    change max (Odd.volume (flags (bits i)).length + size (Odd.words (x i)))
      (max (A (k i)) (AG i) + Odd.volume (k i)) ≤ _
    rw [flags_length]
    have hrow := row_volume (x i)
    omega

open Matrix in
open private norm_reindex from OAI.Computability.NearSquareRoot.PhysicalWalshGatherAccuracy in
/-- Transfer the error of the emitted low-field transform through the same
address permutations as its tape run. The output is a rounded record array. -/
theorem gatheredRowAccuracy {k : ℕ} (bits : Finset (Fin k))
    (x v : Fin (2 ^ k) → Record k)
    (lowError : ‖recordArray v - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
        simpa using bits.card_le_univ)) *ᵥ
        (fun j => value k (gatherInput (gatherPerm bits) x j)))‖ ≤ 1 / (2 : ℝ) ^ (50 * k)) :
    ‖recordArray (v ∘ BoxFin.bitAddress (gatherPerm bits)) - WithLp.toLp 2
      (BoxFin.flatWalsh bits *ᵥ (fun j => value k (x j)))‖ ≤ 1 / (2 : ℝ) ^ (50 * k) := by
  let p := gatherPerm bits
  let e := BoxFin.bitAddress p
  let y := gatherInput p x
  have hs : bits.card ≤ k := by simpa using bits.card_le_univ
  let M := BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by omega))
  let z := M *ᵥ (fun j => value k (y j))
  have target : BoxFin.flatWalsh bits *ᵥ (fun j => value k (x j)) = z ∘ e := by
    rw [BoxFin.flatWalsh_image bits p, BoxFin.gather_image bits p (gatherPerm_low bits),
      BoxFin.lowBits_eq_window hs, submatrix_mulVec_equiv]
    rfl
  rw [target]
  exact (norm_reindex e (recordArray v - WithLp.toLp 2 z)).le.trans lowError

/-- Specialize the gathered pass to the rounded result of a fixed plan. -/
theorem selectedTaskOfGrouped_at {I : Type} {a W K : ℕ}
    (hw : 0 < W) (plan : Plan (a + 1) W W)
    (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (x : (i : I) → Fin (2 ^ k i) → Record (k i))
    (T A : ℕ → ℕ) (TG AG : I → ℕ) (large : ∀ i, K ≤ k i)
    (route : PositionTaskAt K T A)
    (grouped : BoundedTask TG AG
      (fun i => send ((tally (k i), tally (bits i).card),
        Pieces.words (2 ^ k i) (lift (gatherInput (gatherPerm (bits i)) (x i)))))
      (fun i => send (Odd.words (Pieces.result hw plan (k i) (bits i).card
        (lift (gatherInput (gatherPerm (bits i)) (x i))))))) :
    BoundedTask (fun i => T (k i) + TG i + 2 * Odd.volume (k i))
      (fun i => max (A (k i)) (AG i) + 402 * Odd.volume (k i) + 1)
      (fun i => send (flags (bits i), Odd.words (x i)))
      (fun i => send (Odd.words (selectedResult hw plan (bits i) (x i)))) :=
  gatheredTaskAt k bits x _ T A TG AG large route grouped

/-- The exact selected command works with the supplied arbitrary route and
grouped clocks. This preserves the emitted command through the row interface. -/
theorem selectedTaskNamedAtBudget {I : Type} {a W K : ℕ}
    (hw : 0 < W) (plan : Plan (a + 1) W W)
    (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (x : (i : I) → Fin (2 ^ k i) → Record (k i))
    (T A : ℕ → ℕ) (TG AG : I → ℕ) (large : ∀ i, K ≤ k i)
    (router grouped : Cmd) (route : PositionRunsAtBudget router K T A)
    (inner : EffectiveBoundedTask.Runs grouped TG AG
      (fun i => send ((tally (k i), tally (bits i).card),
        Pieces.words (2 ^ k i) (lift (gatherInput (gatherPerm (bits i)) (x i)))))
      (fun i => send (Odd.words (Pieces.result hw plan (k i) (bits i).card
        (lift (gatherInput (gatherPerm (bits i)) (x i))))))) :
    EffectiveBoundedTask.Runs (selectedCmd router grouped)
      (fun i => T (k i) + TG i + 2 * Odd.volume (k i))
      (fun i => max (A (k i)) (AG i) + 402 * Odd.volume (k i) + 1)
      (fun i => send (flags (bits i), Odd.words (x i)))
      (fun i => send (Odd.words (selectedResult hw plan (bits i) (x i)))) :=
  command_contract (selectedCmd router grouped) from
    selectedTaskOfGrouped_at hw plan k bits x T A TG AG large
      (show PositionTaskAt K T A from ⟨router, route⟩) inner.task

end OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram

namespace OAI.Computability.NearSquareRoot.FixedLayer

open IntegerMultiplication Code ShortFourier.BatchWord Space FixedPoint FixedCandidate
open PhysicalWalsh.GatherProgram DigitPacking Matrix SynchronizedLayers.ScheduleProgram
open SynchronizedPadding

open private norm_reindex from OAI.Computability.NearSquareRoot.PhysicalWalshGatherAccuracy

/-- The mask read from the real chronological Walsh ticket satisfies the
padding guard used by the grouped executor. -/
theorem walshBits_card_le_half {k : ℕ} (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (hk : 2 ≤ k) (dir : Bool) (j : ℕ) (inside : j < (directedPlan (dir, tally k)).length) :
    (walshBits h dir j inside).card ≤ k / 2 := by
  exact BoxFin.selected_card_le_half h hk (rowActive (k := k) (directedPlan (dir, tally k))[j])

/-- The selected grouped program runs on the real chronological row mask.
Its output is exactly the row array used by the pinned Fourier pipeline,
with the same numerical accuracy in the original address order. -/
theorem selectedWalshOfDirectedRows {I : Type} {num den K : ℕ}
    {r : KernelPass.ComputableSyntax.Raw}
    (sel : PhysicalWalshCompile.Dispatch.Selected num den r)
    (n ordinal : I → ℕ) (dir : I → Bool) (valid : ∀ i, FixedCandidate.Directory (n i))
    (inside : ∀ i, ordinal i < (directedPlan (dir i, tally (addressBits (n i)))).length)
    (x : ∀ i, FixedCandidate.Array (n i))
    (hwidth : ∀ i, 2 ≤ addressBits (n i)) (large : ∀ i, K ≤ addressBits (n i))
    (cutoff : ∀ i, KernelPass.ComputableSyntax.rawPrecisionCutoff r ≤ addressBits (n i))
    (norm : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ) ^ (13 * addressBits (n i)))
    (T A : ℕ → ℕ) (router : Cmd) (route : PositionRunsAtBudget router K T A)
    (c : ℝ) (L P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w) (B : ℝ) (cmd : Cmd)
    (raw : EffectiveBoundedTask.Runs cmd
      (fun v : PhysicalWalshNode.Admitted (by have := sel.wide; omega) sel.plan =>
        PhysicalWalshNode.pieceTimeBound
          ((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1) sel.plan.calls
          ((num : ℝ) / den) B L P v.val.shape)
      (fun v => PhysicalWalshNode.pieceSpaceBound
        ((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1) c P v.val.shape)
      (PhysicalWalshNode.rawInput (by have := sel.wide; omega) sel.plan)
      (PhysicalWalshNode.rawOutput (by have := sel.wide; omega) sel.plan)) :
    let k i := addressBits (n i)
    let bits i := walshBits (valid i) (dir i) (ordinal i) (inside i)
    let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
    let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
    let hw : 0 < W := by have := sel.wide; omega
    let ρ := (num : ℝ) / den
    let y i := walshRowOutput hw sel.plan (valid i) (dir i) (ordinal i) (inside i) (x i)
    let root i := PhysicalWalsh.Pieces.root (k i) (bits i).card
      (lift (gatherInput (gatherPerm (bits i)) (x i)))
    ∃ d C : ℕ,
      let TG i := PhysicalWalsh.Pieces.sweepTime (a + 1) W sel.plan.calls ρ B c L P C d
        (root i).k (root i).s (root i).w + PhysicalWalsh.Odd.time (k i)
      let AG i := PhysicalWalsh.Pieces.sweepSpace (a + 1) W c P C d
        (root i).k (root i).s (root i).w + PhysicalWalsh.Odd.volume (k i)
      EffectiveBoundedTask.Runs
        (selectedCmd router (PhysicalWalsh.GroupedCommand.command (a + 1) W
          (PhysicalWalsh.Pieces.sweepCmd (a + 1) W cmd)))
        (fun i => T (k i) + TG i + 2 * PhysicalWalsh.Odd.volume (k i))
        (fun i => max (A (k i)) (AG i) + 402 * PhysicalWalsh.Odd.volume (k i) + 1)
        (fun i => send (flags (bits i), PhysicalWalsh.Odd.words (x i)))
        (fun i => send (PhysicalWalsh.Odd.words (y i))) ∧
      ∀ i, ‖recordArray (y i) - WithLp.toLp 2
        (BoxFin.flatWalsh (bits i) *ᵥ (fun j => value (k i) (x i j)))‖ ≤
          1 / (2 : ℝ) ^ (50 * k i) := by
  dsimp only
  let k i := addressBits (n i)
  let bits i := walshBits (valid i) (dir i) (ordinal i) (inside i)
  let u i := lift (gatherInput (gatherPerm (bits i)) (x i))
  have hstage (i : I) : (bits i).card ≤ k i / 2 :=
    walshBits_card_le_half (valid i) (hwidth i) (dir i) (ordinal i) (inside i)
  have hstageLe (i : I) : (bits i).card ≤ k i := (hstage i).trans (Nat.div_le_self ..)
  have hnorm (i : I) : ‖recordArray (fun j : Fin (2 ^ k i) => u i j.val)‖ ≤ (2 : ℝ) ^ (13 * k i) := by
    dsimp only [u]
    simp only [lift_fin]
    exact (norm_reindex (BoxFin.bitAddress (gatherPerm (bits i))).symm
      (recordArray (x i))).le.trans (norm i)
  let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
  let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
  have hw : 0 < W := by have := sel.wide; omega
  have ha : 1 < a + 1 := by have := sel.large; omega
  let root i := PhysicalWalsh.Pieces.root (k i) (bits i).card (u i)
  have capacity (i : I) : (root i).size (a := a) (W := W) ≤ 2 ^ ((root i).w + 1) :=
    _root_.AdaptiveTape.selectedRootCapacity sel (k i) (bits i).card (cutoff i) (hstageLe i) (u i)
  have feasible (i : I) : (root i).Feasible hw sel.plan ha :=
    _root_.AdaptiveTape.selectedRootFeasible sel (k i) (bits i).card (cutoff i) (hstageLe i) (u i) (hnorm i)
  have occupancy (i : I) :
      PhysicalWalsh.PaddingHeader.extra (a + 1) W (k i) (bits i).card ≤ 2 ^ k i :=
    _root_.AdaptiveTape.selectedRootExtraCapacityOfHalfStage sel (k i) (bits i).card (cutoff i) (hstage i)
  obtain ⟨d, C, sweep⟩ := PhysicalWalsh.Pieces.roundedSweepRateNamed hw sel.plan cmd hP raw
    ha root capacity feasible
  have grouped := PhysicalWalsh.GroupedCommand.groupedPass hw sel.plan ha
    (PhysicalWalsh.Pieces.sweepCmd (a + 1) W cmd) k (fun i => (bits i).card) u
    hstageLe occupancy _ _ sweep
  refine ⟨d, C, selectedTaskNamedAtBudget hw sel.plan k bits x T A _ _ large router _ route grouped, ?_⟩
  intro i
  exact (accurate_of_grouped (by have := sel.large; omega) hw sel.plan
    (sel.precision (k i) (cutoff i)) (bits i) (gatherPerm (bits i)) (gatherPerm_low (bits i))
    (x i) (norm i)).2

/-- Convert the flag-driven pass into the actual framed Walsh row. The
emitted ticket generates the flags, both payloads retain their width ruler,
and the numerical guarantee refers to the exact chronological row matrix. -/
theorem walshRowBranchWithBudgets {I : Type} (n ordinal : I → ℕ) (dir : I → Bool)
    (hn : ∀ i, 2 ≤ n i) (valid : ∀ i, Directory (n i)) (hd : ∀ i, 4 ≤ (box (n i)).length)
    (inside : ∀ i, ordinal i < (directedPlan (dir i, tally (addressBits (n i)))).length)
    (tag : ∀ i, ((directedPlan (dir i, tally (addressBits (n i))))[ordinal i]'(inside i)).2.1 = kindCode .walsh)
    (x y : ∀ i, FixedCandidate.Array (n i)) (T A : I → ℕ)
    (pass : BoundedTask T A
      (fun i => send (flags (walshBits (valid i) (dir i) (ordinal i) (inside i)), PhysicalWalsh.Odd.words (x i)))
      (fun i => send (PhysicalWalsh.Odd.words (y i))))
    (acc : ∀ i, ‖recordArray (ι := Fin (2 ^ addressBits (n i))) (y i) - WithLp.toLp 2
      (BoxFin.flatWalsh (walshBits (valid i) (dir i) (ordinal i) (inside i)) *ᵥ
        (fun j => value (addressBits (n i)) (x i j)))‖ ≤ 1 / (2 : ℝ) ^ (50 * addressBits (n i))) :
    BoundedTask (fun i => 192 * n i + T i) (fun i => 192 * n i + A i)
      (fun i => .fork (send (phaseStageTicket (addressBits (n i)) (dir i) (ordinal i) (inside i))) (framed (x i)))
      (fun i => framed (y i)) ∧
    ∀ i, let _ := BoxFin.modulus_neZero (valid i)
      let M := boxRow (physicalLayout (valid i)) (hd i)
        ((directedPlan (dir i, tally (addressBits (n i))))[ordinal i]'(inside i))
      ‖recordArray (y i ∘ index (valid i)) - WithLp.toLp 2
        (M *ᵥ (fun z => recordArray (x i ∘ index (valid i)) z))‖ ≤
          1 / (2 : ℝ) ^ (50 * addressBits (n i)) := by
  constructor
  · have enter := walshMaskPre n ordinal dir hn valid inside x
    have inner := pass.left (fun i => send (tally (n i)))
    have leave := walshMaskPost n hn y
    apply ((enter.compose inner).compose leave).mono
    · intro i
      omega
    · intro i
      have hi := hn i
      change max (max (n i) (A i + size (tally (n i)))) (n i) ≤ _
      simp only [size_tally, tally_length]
      omega
  · intro i
    let _ := BoxFin.modulus_neZero (valid i)
    apply transferRow (index (valid i)) _ (x i) (y i) _ _ (acc i)
    exact congrArg (fun M => M *ᵥ (fun j => recordArray (x i) j))
      (flat_walshRow (valid i) (hd i) ⟨ordinal i, inside i⟩ (tag i))

end OAI.Computability.NearSquareRoot.FixedLayer

#print axioms OAI.Computability.NearSquareRoot.BoxFin.selected_card_le_half
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.gatheredTaskAt
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.gatheredRowAccuracy
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.selectedTaskOfGrouped_at
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.positionRunsAtBudget_of_native
#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.selectedTaskNamedAtBudget
#print axioms OAI.Computability.NearSquareRoot.FixedLayer.walshBits_card_le_half
#print axioms OAI.Computability.NearSquareRoot.FixedLayer.selectedWalshOfDirectedRows
#print axioms OAI.Computability.NearSquareRoot.FixedLayer.walshRowBranchWithBudgets
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

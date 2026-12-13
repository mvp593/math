/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeRectangleExecution
import AdaptiveWalshChargedPlans

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space KernelNormalization
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh
open OAI.LinearAlgebra.FiniteFourier Matrix WalshGeneratedPhysical
open private p axes_eq from AdaptiveWalshSharedPencil
open private columnWord columnWord_spec plan_xors plan_children sourcePlan_sign sourcePlan_append_implements
  emitOp localCopy localCopy_action emitOps emitOps_projected emitOps_other emitOps_calls generatedSource_transport from AdaptiveWalshFreeSourceFactor
open private axes_split centerIn centerOut from AdaptiveWalshChargedPlans
open scoped Classical

noncomputable section

private abbrev Ax (m b p : ℕ) := Charged.Axes (m := p) (walshRoutingGeometry m b)

private def chargedPartialOps {a n r : ℕ} (e : a = n + r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) : List (SourceOp a) := by
  subst a
  exact (columnWord (out.trans (splitBits n r).symm).symm).map SourceOp.xor ++
    ((List.finRange n).map (Fin.castAdd r)).map SourceOp.child ++
    (columnWord (inp.trans (splitBits n r).symm)).map SourceOp.xor

open private partialPrefixChart prefixAxes pushAddress_submatrix from AdaptiveWalshPartialXorPlan

private theorem chargedPartialOps_spec {a n r : ℕ} (e : a = n + r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) :
    Implements (sourcePlan (chargedPartialOps e out inp)) (partialChart out inp) := by
  subst a
  let base := splitBits n r
  let cy := out.trans base.symm
  let cx := inp.trans base.symm
  have h₁ := columnWord_spec cy.symm
  have h₂ := implements_partial ((List.finRange n).map (Fin.castAdd r))
  rw [show (List.finRange n).map (Fin.castAdd r) = prefixAxes n r from rfl,
    partialPrefixChart] at h₂
  have h₃ := columnWord_spec cx
  rw [← plan_xors] at h₁ h₃
  rw [← plan_children] at h₂
  have H := sourcePlan_append_implements h₁ (sourcePlan_append_implements h₂ h₃)
  rw [← Matrix.mul_assoc, pushAddress_submatrix] at H
  have eq : (partialChart base base).submatrix cy cx = partialChart out inp := by
    ext y x
    have fy : base (cy y) = out y := base.apply_symm_apply _
    have fx : base (cx x) = inp x := base.apply_symm_apply _
    simp only [partialChart, Matrix.submatrix_apply, fy, fx]
    split_ifs <;> rfl
  rw [eq] at H
  simpa only [chargedPartialOps, ← List.append_assoc, prefixAxes, cx, cy, base] using H

open private centerFactor from AdaptiveWalshChargedPlans

/-- A concrete instruction spine for the reference kernel. The only paid
instructions are the prefix axes of the common chart. -/
def chargedCommonOps (m b p : ℕ) : List (SourceOp (Ax m b p)) :=
  [.sign (walshChargedCenterPhase m b p)] ++
  (chargedPartialOps (axes_split m b p) (centerOut m b p) (centerIn m b p) ++
    [.sign (walshChargedCenterPhase m b p)])

private theorem chargedCommonOps_spec (m b p : ℕ) :
    Implements (sourcePlan (chargedCommonOps m b p))
      (BinaryQuery.query (0 : Fin (p + 1)) : Local (Ax m b p)) := by
  have s := sourcePlan_sign (walshChargedCenterPhase m b p)
  have H := sourcePlan_append_implements s
    (sourcePlan_append_implements (chargedPartialOps_spec (axes_split m b p) (centerOut m b p)
      (centerIn m b p)) s)
  rw [← Matrix.mul_assoc, centerFactor] at H
  exact H

private theorem chargedActualCommon_spec {m b : ℕ} (p : ℕ)
    (r : ChargedRectangle (2 * m) b m) (d : Fin (p + 1)) :
    Implements ((walshChargedKernelFactors p r).common d)
      (BinaryQuery.query (0 : Fin (p + 1)) : Local (Ax m b p)) := by
  let G := walshRoutingGeometry m b
  let v : BitLabel (2*m) b := fun _ _ => false
  let ref := Charged.chart G (m := p) 0 v
  have H := (Charged.realizes_transfer G.form (labelFrame G v false) (labelFrame G v true)
    (labelFrame_pair G v) ref ref).choose_spec.2
  exact (congrArg (Implements ((walshChargedKernelFactors p r).common d))
    (Charged.transfer_self G (0 : Fin (p + 1)) v)).mp H

/-- Width semantics of the emitted spine are those of the actual pinned
factor; no identification of choice-based syntax is used. -/
theorem chargedCommonOps_eval {m b : ℕ} (p : ℕ)
    (r : ChargedRectangle (2 * m) b m) (d : Fin (p + 1)) (h : ℕ) :
    oneRow ((sourcePlan (chargedCommonOps m b p)).eval h) =
      oneRow (((walshChargedKernelFactors p r).common d).eval h) :=
  ((chargedCommonOps_spec m b p).oneRow_eq h).trans ((chargedActualCommon_spec p r d).oneRow_eq h).symm

open private lift_push from OAI.Computability.NearSquareRoot.KernelPassMonomial

private def addrPush {a h : ℕ} (e : Bits a ≃ Bits a) (z : Addr a h) : Addr a h :=
  (expose h).symm (e ∘ expose h z)

private theorem pushRows {a h : ℕ} (e : Bits a ≃ Bits a) (x : Addr a h → ℂ) (z : Addr a h) :
    (lift h (pushAddress e) *ᵥ x) z = x (addrPush e.symm z) := by
  classical
  have he (u : Addr a h) : expose h z = e ∘ expose h u ↔ u = addrPush e.symm z := by
    constructor
    · intro H
      apply (expose h).injective
      funext t
      have hh := congrFun H t
      exact (e.symm_apply_eq.mpr hh).symm
    · rintro rfl
      funext t
      exact (e.apply_symm_apply ((expose h) z t)).symm
  simp only [Matrix.mulVec, dotProduct, lift_push, he, ite_mul, one_mul, zero_mul]
  simp

private def inputChart {m b p : ℕ} (d : Fin (p + 1)) (v : BitLabel (2*m) b) :
    Bits (Ax m b p) ≃ Bits (Ax m b p) :=
  (Charged.chart (walshRoutingGeometry m b) d v).toEquiv.trans
    (Charged.chart (walshRoutingGeometry m b) (0 : Fin (p+1)) (fun _ _ => false)).toEquiv.symm

private theorem actualInput {m b p : ℕ} (r : ChargedRectangle (2*m) b m)
    (d : Fin (p+1)) (v : BitLabel (2*m) b) :
    Implements ((walshChargedKernelFactors p r).input d v) (pushAddress (inputChart d v)) :=
  (Charged.realizes_source (Charged.chart (walshRoutingGeometry m b) (0 : Fin (p+1)) (fun _ _ => false))
    (Charged.chart (walshRoutingGeometry m b) d v)).choose_spec.2

private theorem actualOutput {m b p : ℕ} (r : ChargedRectangle (2*m) b m)
    (d : Fin (p+1)) (v : BitLabel (2*m) b) :
    Implements ((walshChargedKernelFactors p r).output d v) (pushAddress (inputChart d v).symm) :=
  (Charged.realizes_target (Charged.chart (walshRoutingGeometry m b) (0 : Fin (p+1)) (fun _ _ => false))
    (Charged.chart (walshRoutingGeometry m b) d v)).choose_spec.2

private theorem castPushRows {a a' h : ℕ} (eq : a = a') (P : Plan a 1 1) (e : Bits a ≃ Bits a)
    (he : Implements P (pushAddress e)) (x : Addr a' h → ℂ) (z : Addr a' h) :
    let un : Addr a h ≃ Addr a' h := Equiv.cast (congrArg (fun n => Addr n h) eq)
    (complexPlan h (cast (congrArg (fun n => Plan n 1 1) eq) P) *ᵥ x) z =
      x (un (addrPush e.symm (un.symm z))) := by
  subst a'
  change (complexPlan h P *ᵥ x) z = x (addrPush e.symm z)
  rw [show complexPlan h P = lift h (pushAddress e) from he h]
  exact pushRows e x z

private abbrev M (k : ℕ) := walshHalfLabels k
private abbrev B (k : ℕ) := walshAlphabetExponent k
private abbrev ChargedAt (k : ℕ) := ChargedRectangle (2 * M k) (B k) (M k)

variable {I : Type} {k : ℕ}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
private abbrev sh := (agenda mask).get j
private abbrev N := count (A k) (sh mask j)
private abbrev width := H k (sh mask j)
private abbrev Bank := WalshPieceState (fun _ : I => k) (fun _ => N mask j)
private abbrev AddrK := Addr (A k) (width mask j)
private abbrev Slice := Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff

private def commonOpsAt (k : ℕ) : List (SourceOp (A k)) :=
  (chargedCommonOps (M k) (B k) (p k)).map (fun op => cast (congrArg SourceOp (axes_eq k)) op)

/-- One physical role stores the summed operand for a shift. The call spine
runs on all grouped slices of that role, not on one source/target pair. -/
def emitChargedCommon (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) mask j) : Pass 1 x :=
  emitOps mask j hs w b (commonOpsAt k) x

private theorem emitChargedCommon_norm_aux (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) mask j) (i : I) (v : Vector (N mask j)) :
    ‖(emitOps mask j hs w b ops x).action i v‖ = ‖v‖ := by
  have copyNorm (e : Equiv.Perm (Fin (N mask j))) (x' : Bank (I := I) mask j)
      (u : Vector (N mask j)) : ‖(localCopy e x').action i u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, localCopy_action]
    exact Equiv.sum_comp e (fun a => ‖u a‖ ^ 2)
  induction ops generalizing x with
  | nil => exact copyNorm _ _ _
  | cons op ops ih =>
    rw [emitOps, Pass.then_action, ← ih x]
    let y := (emitOps mask j hs w b ops x).out
    let u := (emitOps mask j hs w b ops x).action i v
    change ‖(emitOp mask j hs w b op y).action i u‖ = ‖u‖
    cases op with
    | xor g => exact copyNorm _ _ _
    | child a => exact terminalLane_isometry _ _ _ _
    | sign φ =>
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro z _
      simp only [emitOp, mac_action, id_eq]
      split_ifs <;> norm_num [KernelPass.value] <;>
        rw [show -(2 * u z) + u z = -(u z) by ring, norm_neg]

/-- Every emitted instruction block preserves the Euclidean norm; in particular
no amplification is charged for a completed normalized physical child. -/
theorem emitChargedCommon_isometry (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) mask j) (i : I) (v : Vector (N mask j)) :
    ‖(emitChargedCommon mask j hs w b x).action i v‖ = ‖v‖ :=
  emitChargedCommon_norm_aux mask j hs w b _ x i v

#print axioms emitChargedCommon_isometry

/-- Exact requests in chronological order, with the axis and physical role. -/
def chargedCommonRequests (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    List (Fin (A k) × Fin (W k)) :=
  (sourceAxes (commonOpsAt k)).map fun a => (a, role w b)

theorem emitChargedCommon_requests (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) mask j) :
    (emitChargedCommon mask j hs w b x).code.calls =
      (chargedCommonRequests w b).map (fun _ => (1,0)) := by
  rw [emitChargedCommon, emitOps_calls, chargedCommonRequests, List.map_map]
  rfl

theorem emitChargedCommon_projected (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k + 1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) mask j) (i : I) (v : Vector (N mask j))
    (a : Slice mask j) (z : AddrK mask j) :
    let slot := fun z => scheduledFreeSlot mask j hs a (w,b,z)
    (emitChargedCommon mask j hs w b x).action i v (slot z) =
      (complexPlan _ (cast (congrArg (fun n => Plan n 1 1) (axes_eq k))
        ((walshChargedKernelFactors (p k) r).common d)) *ᵥ (v ∘ slot)) z := by
  intro slot
  change (emitOps mask j hs w b (commonOpsAt k) x).action i v (slot z) = _
  rw [show slot = projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 a.1 a.2 w b from rfl,
    emitOps_projected, commonOpsAt, generatedSource_transport (axes_eq k) _ _ _
    (chargedCommonOps_eval (p k) r d _)]

theorem emitChargedCommon_rounded (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) mask j) :
    let a := emitChargedCommon mask j hs w b x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitChargedCommon mask j hs w b x).rounded

open private pick pick_easy from AdaptiveWalshFreeLiveTransforms
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private queryWeight queries_eq from AdaptiveWalshSharedPencil

private def chargedRead (d : Fin (p k + 1)) (w : WalshFilmLabel k)
    (out : Bool) (z : AddrK mask j) : AddrK mask j :=
  let un : Addr (Ax (M k) (B k) (p k)) (width mask j) ≃ AddrK mask j :=
    Equiv.cast (congrArg (fun n => Addr n (width mask j)) (axes_eq k))
  un (addrPush (if out then inputChart d w else (inputChart d w).symm) (un.symm z))

/-- Input and output read-address functions agree with the actual endpoint
operators after casting to the scheduled address type. -/
theorem chargedEndpointRows (r : ChargedAt k) (d : Fin (p k + 1)) (w : WalshFilmLabel k)
    (x : AddrK mask j → ℂ) (z : AddrK mask j) :
    let C := walshChargedKernelFactors (p k) r
    let mat (P : Plan (Ax (M k) (B k) (p k)) 1 1) :=
      complexPlan (width mask j) (cast (congrArg (fun n => Plan n 1 1) (axes_eq k)) P)
    (mat (C.input d w) *ᵥ x) z = x (chargedRead mask j d w false z) ∧
    (mat (C.output d w) *ᵥ x) z = x (chargedRead mask j d w true z) := by
  exact ⟨castPushRows (axes_eq k) _ _ (actualInput r d w) x z,
    castPushRows (axes_eq k) _ _ (actualOutput r d w) x z⟩

private abbrev Rows (k n : ℕ) := Fin n → Record k
private abbrev PairBank := List Dusk.Pair × List Dusk.Pair
private def packed {k n : ℕ} (x a : Rows k n) : PairBank := (walshPieceProgBank x, walshPieceProgBank a)

/-- Fixed address dispatch. Misses are copied, not subjected to a zero MAC. -/
private def selected {k n : ℕ} (read : Fin n → Option (Fin n)) (q : HermiteFraction)
    (x a : Rows k n) (z : Fin n) : Record k :=
  match read z with
  | none => a z
  | some u => walshGrainMulAdd q (x u) (a z)

private theorem selectedRun {k n : ℕ} (read : Fin n → Option (Fin n)) (q : HermiteFraction) :
    ∃ T S, BoundedTask T S (fun za : Rows k n × Rows k n => send (packed za.1 za.2))
      (fun za => send (packed za.1 (selected read q za.1 za.2))) := by
  let e (z : Fin n) := (read z).getD z
  let frame (a : PairBank) :=
    ((List.ofFn (fun _ : Fin n => q), (List.ofFn (fun z => pick (e z) a.1), a.2)), a)
  have gather : Easy (fun a : PairBank => List.ofFn (fun z => pick (e z) a.1)) :=
    Easy.fst.compose (Toom.easy_ofFn _ (fun z => pick_easy (e z)))
  have frameEasy : Easy frame := (Easy.const _).pair (gather.pair Easy.snd) |>.pair Easy.identity
  let seed (za : Rows k n × Rows k n) := packed za.1 za.2
  let X (za : Rows k n × Rows k n) (z : Fin n) := za.1 (e z)
  have H := walshFixedPointSlice_bounded (fun _ : Rows k n × Rows k n => k) (fun _ => n)
    (fun _ => q.1.2.length + q.2.length + 1) (fun _ _ => q) X Prod.snd (fun _ _ => le_rfl)
  let Y (za : Rows k n × Rows k n) := walshPieceProgBank (fun z => walshGrainMulAdd q (X za z) (za.2 z))
  let finishCell (z : Fin n) (a : List Dusk.Pair × PairBank) :=
    match read z with | none => pick z a.2.2 | some _ => pick z a.1
  have finishCellEasy (z : Fin n) : Easy (finishCell z) := by
    unfold finishCell
    split
    · exact (Easy.snd.compose Easy.snd).compose (pick_easy z)
    · exact Easy.fst.compose (pick_easy z)
  let finish (a : List Dusk.Pair × PairBank) := (a.2.1,List.ofFn fun z => finishCell z a)
  have finishEasy : Easy finish := (Easy.snd.compose Easy.fst).pair (Toom.easy_ofFn _ finishCellEasy)
  have first := (BoundedTask.of_time frameEasy).on seed
  have mid := H.left (fun za => send (seed za))
  have last := (BoundedTask.of_time finishEasy).on (fun za => (Y za, seed za))
  have eqFrame (za : Rows k n × Rows k n) :
      List.ofFn (fun z => pick (e z) (seed za).1) = walshPieceProgBank (X za) := by
    simp only [pick, X, seed, packed, walshPieceProgBank, Iter.entry]
  have eqLast (za : Rows k n × Rows k n) : finish (Y za, seed za) = packed za.1 (selected read q za.1 za.2) := by
    refine Prod.ext ?_ ?_
    · rfl
    · change List.ofFn (fun z => finishCell z (Y za, seed za)) =
      List.ofFn (fun z => Dusk.mark (selected read q za.1 za.2 z))
      congr 1
      funext z
      cases hz : read z <;> simp [finishCell, hz, pick, Y, X, e, seed, packed, walshPieceProgBank, Iter.entry, selected]
  have first' := first.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun za => congrArg send (congrArg (fun v => ((List.ofFn (fun _ : Fin n => q), (v, (seed za).2)), seed za)) (eqFrame za)))
  exact ⟨_,_, first'.compose (mid.compose (last.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun za => congrArg send (eqLast za))))⟩

private def selectedFold {k n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (x a : Rows k n) : Rows k n :=
  es.foldl (fun a e => selected e.1 e.2 x a) a

set_option maxHeartbeats 1500000 in
private theorem selectedFoldRun {k n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction)) :
    ∃ T S, BoundedTask T S (fun za : Rows k n × Rows k n => send (packed za.1 za.2))
      (fun za => send (packed za.1 (selectedFold es za.1 za.2))) := by
  induction es with
  | nil =>
    exact ⟨_,_,(BoundedTask.of_time (Easy.identity : Easy (id : PairBank → PairBank))).on
      (fun za : Rows k n × Rows k n => packed za.1 za.2)⟩
  | cons e es ih =>
    obtain ⟨T,S,run⟩ := selectedRun (k := k) e.1 e.2
    obtain ⟨T',S',rest⟩ := ih
    let next (za : Rows k n × Rows k n) : Rows k n × Rows k n :=
      (za.1,selected e.1 e.2 za.1 za.2)
    change ∃ T S, BoundedTask T S (fun za : Rows k n × Rows k n => send (packed za.1 za.2))
      (fun za => send (packed (next za).1 (selectedFold es (next za).1 (next za).2)))
    exact ⟨_,_,run.compose (rest.on next)⟩

open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution

private def slot (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (az : Slice mask j × AddrK mask j) : Fin (N mask j) :=
  scheduledFreeSlot mask j hs az.1 (w,b,az.2)

private theorem slotInj (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) : Function.Injective (slot mask j hs w b) := by
  intro a z he
  have eq := scheduledFreeSlot_injective mask j hs
    (a₁ := (a.1,w,b,a.2)) (a₂ := (z.1,w,b,z.2)) he
  exact Prod.ext (congrArg (fun q : Slice mask j × (WalshFilmLabel k × Fin (walshShiftCount k) × AddrK mask j) => q.1) eq)
    (congrArg (fun q : Slice mask j × (WalshFilmLabel k × Fin (walshShiftCount k) × AddrK mask j) => q.2.2.2) eq)

private def endpointRead (hs : (sh mask j).level = 1) (d : Fin (p k+1))
    (src dst label : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (out : Bool)
    (n : Fin (N mask j)) : Option (Fin (N mask j)) :=
  if he : ∃ az, slot mask j hs dst b az = n then
    let az := Classical.choose he
    some (slot mask j hs src b (az.1,chargedRead mask j d label out az.2))
  else none

private theorem endpointRead_hit (hs : (sh mask j).level = 1) (d : Fin (p k+1))
    (src dst label : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (out : Bool)
    (az : Slice mask j × AddrK mask j) :
    endpointRead mask j hs d src dst label b out (slot mask j hs dst b az) =
    some (slot mask j hs src b (az.1,chargedRead mask j d label out az.2)) := by
  have he : ∃ a, slot mask j hs dst b a = slot mask j hs dst b az := ⟨_,rfl⟩
  rw [endpointRead, dite_eq_left he, slotInj mask j hs dst b (Classical.choose_spec he)]

private def plus : HermiteFraction := ((false,[true]),[true])
private def endpoints (r : ChargedAt k) : List (WalshFilmLabel k) :=
  (chargedEndpoint r).toFinset.toList

private def gatherEntries (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :=
  (endpoints r).map fun v => (endpointRead mask j hs d v w v b false,plus)

private def scatterEntries (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction) :=
  (endpoints r).map fun v => (endpointRead mask j hs d w v v b true,
    exactFraction (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect))

/-- The rounded gather starts with a fresh zero bank. Every term is read
from the original source, through the actual query endpoint chart. -/
def chargedGather (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (x : Rows k (N mask j)) :=
  selectedFold (gatherEntries mask j hs r d w b) x (fun _ => 0)

/-- The accumulator uses the reached common bank, not its ideal matrix value. -/
def chargedScatter (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction)
    (x a : Rows k (N mask j)) :=
  selectedFold (scatterEntries mask j hs r d w b rect) x a

set_option maxHeartbeats 1500000 in
/-- A single fixed query and shift. The command gathers, executes one shared
physical child spine and distributes, preserving the source on the tape. -/
theorem scheduledChargedVisit (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction)
    (src total : Bank (I := I) mask j) :
    let gather := chargedGather mask j hs r d w b ∘ src
    let common := emitChargedCommon mask j hs w b gather
    ∃ T S, BoundedTask T S (fun i => send (packed (src i) (total i)))
      (fun i => send (packed (src i) (chargedScatter mask j hs r d w b rect
        (common.code.trajectory i).final (total i)))) := by
  intro gather common
  let live (i : I) := packed (src i) (total i)
  let zero : Rows k (N mask j) := fun _ => 0
  let start := (BoundedTask.of_time ((Easy.fst.pair (Easy.const (walshPieceProgBank zero))).pair Easy.identity :
    Easy (fun a : PairBank => ((a.1,walshPieceProgBank zero),a)))).on live
  obtain ⟨T,S,gatherRun⟩ := selectedFoldRun (k := k) (gatherEntries mask j hs r d w b)
  let gathered := (gatherRun.on (fun i => (src i,zero))).left (send ∘ live)
  let take := (BoundedTask.of_time (Easy.snd : Easy (Prod.snd : PairBank → List Dusk.Pair))).on
    (fun i => packed (src i) (gather i))
  have core : BoundedTask common.ticks common.room
      (fun i => send (walshPieceProgBank (gather i)))
      (fun i => send (walshPieceProgBank ((common.code.trajectory i).final))) := ⟨_,common.code.runs_trajectory⟩
  let done (i : I) := (common.code.trajectory i).final
  let forScatter (a : List Dusk.Pair × PairBank) := ((a.1,a.2.2),a.2.1)
  have forScatterEasy : Easy forScatter := by unfold forScatter; fun_prop
  let frame := (BoundedTask.of_time forScatterEasy).on (fun i => (walshPieceProgBank (done i),live i))
  obtain ⟨T',S',scatterRun⟩ := selectedFoldRun (k := k) (scatterEntries mask j hs r d w b rect)
  let scattered := (scatterRun.on (fun i => (done i,total i))).left (fun i => send (walshPieceProgBank (src i)))
  let finish (a : PairBank × List Dusk.Pair) := (a.2,a.1.2)
  have finishEasy : Easy finish := by unfold finish; fun_prop
  let out := (BoundedTask.of_time finishEasy).on (fun i =>
    (packed (done i) (chargedScatter mask j hs r d w b rect (done i) (total i)),walshPieceProgBank (src i)))
  exact ⟨_,_, (((((start.compose gathered).compose (take.left (send ∘ live))).compose
    (core.left (send ∘ live))).compose frame).compose scattered).compose out⟩

/-- Exact pre-round interpretation of the same address/weight list used by
`selectedFold`; no reaching state is supplied externally. -/
private def exactSelected {n : ℕ} (read : Fin n → Option (Fin n)) (q : HermiteFraction)
    (x a : Fin n → ℂ) (z : Fin n) : ℂ :=
  match read z with
  | none => a z
  | some u => (hermiteFractionValue q : ℂ) * x u + a z

private def exactFold {n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (x a : Fin n → ℂ) : Fin n → ℂ :=
  es.foldl (fun a e => exactSelected e.1 e.2 x a) a

private theorem exactFold_row {n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (x a : Fin n → ℂ) (z : Fin n) :
    exactFold es x a z = a z + (es.map fun e =>
      ((e.1 z).map (fun u => (hermiteFractionValue e.2 : ℂ) * x u)).getD 0).sum := by
  induction es generalizing a with
  | nil => simp [exactFold]
  | cons e es ih =>
    change exactFold es x (exactSelected e.1 e.2 x a) z = _
    rw [ih]
    cases hz : e.1 z <;> (simp [exactSelected,hz]; try ring)

private def mass {n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction)) : ℝ :=
  (es.map fun e => |(hermiteFractionValue e.2 : ℝ)|).sum

private theorem mass_nonneg {n : ℕ} (es : List ((Fin n → Option (Fin n)) × HermiteFraction)) :
    0 ≤ mass es := by
  induction es with
  | nil => simp [mass]
  | cons e es ih => exact add_nonneg (abs_nonneg _) ih

private abbrev eps (k : ℕ) : ℝ := 1 / (2 : ℝ)^(70*k)

/-- The read-only source makes this an additive bound: the old accumulator
has gain one, and source mismatches are weighted only once. -/
private theorem selectedFold_bounds {k n : ℕ}
    (es : List ((Fin n → Option (Fin n)) × HermiteFraction))
    (valid : ∀ e ∈ es, hermiteFractionValid e.2)
    (x a : Rows k n) (xe ae : Fin n → ℂ) (X A DX DA : ℝ)
    (hX : 0 ≤ X) (hDX : 0 ≤ DX)
    (hx : ∀ z, ‖value k (x z)‖ ≤ X) (ha : ∀ z, ‖value k (a z)‖ ≤ A)
    (hdx : ∀ z, ‖value k (x z) - xe z‖ ≤ DX)
    (hda : ∀ z, ‖value k (a z) - ae z‖ ≤ DA)
    (fit : A + mass es * X + es.length * eps k ≤ (2 : ℝ)^(24*k)) :
    (∀ z, ‖value k (selectedFold es x a z)‖ ≤ A + mass es * X + es.length * eps k) ∧
    (∀ z, ‖value k (selectedFold es x a z) - exactFold es xe ae z‖ ≤
      DA + mass es * DX + es.length * eps k) := by
  have hε : 0 ≤ eps k := by positivity
  induction es generalizing a ae A DA with
  | nil => simpa [selectedFold, exactFold, mass] using And.intro ha hda
  | cons e tail ih =>
    let c : ℂ := ((hermiteFractionValue e.2 : ℝ) : ℂ)
    let m : ℝ := |(hermiteFractionValue e.2 : ℝ)|
    have hc : ‖c‖ = m := Complex.norm_real _
    have hm : 0 ≤ m := abs_nonneg _
    have hmass : mass (e :: tail) = m + mass tail := rfl
    simp only [hmass, List.length_cons, Nat.cast_add, Nat.cast_one] at fit ⊢
    have hstep : A + m * X ≤ (2 : ℝ)^(24*k) := by
      have := mul_nonneg (mass_nonneg tail) hX
      have := mul_nonneg (show (0 : ℝ) ≤ tail.length by positivity) hε
      nlinarith only [fit, ‹0 ≤ mass tail * X›, ‹0 ≤ (tail.length : ℝ) * eps k›, hε]
    have localBounds (z : Fin n) :
        ‖value k (selected e.1 e.2 x a z)‖ ≤ A + m * X + eps k ∧
        ‖value k (selected e.1 e.2 x a z) - exactSelected e.1 e.2 xe ae z‖ ≤
          DA + m * DX + eps k := by
      cases hz : e.1 z with
      | none =>
        simp only [selected, exactSelected, hz]
        exact ⟨by linarith only [ha z, mul_nonneg hm hX, hε],
          by linarith only [hda z, mul_nonneg hm hDX, hε]⟩
      | some u =>
        have hprod (v : ℂ) (B : ℝ) (h : ‖v‖ ≤ B) : ‖c * v‖ ≤ m * B := by
          rw [norm_mul, hc]
          exact mul_le_mul_of_nonneg_left h hm
        have hpre : ‖c * value k (x u) + value k (a z)‖ ≤ A + m * X :=
          (norm_add_le ..).trans (by linarith only [hprod _ _ (hx u), ha z])
        have err := walshFixedPointMulAdd_accuracy e.2 (x u) (a z)
          (valid e (List.mem_cons_self ..)) (walshFixedPoint_headroom _ (hpre.trans hstep))
        simp only [selected, exactSelected, hz]
        change ‖value k (walshGrainMulAdd e.2 (x u) (a z))‖ ≤ _ ∧
          ‖value k (walshGrainMulAdd e.2 (x u) (a z)) - (c * xe u + ae z)‖ ≤ _
        constructor
        · calc
            _ ≤ ‖value k (walshGrainMulAdd e.2 (x u) (a z)) -
                  (c * value k (x u) + value k (a z))‖ +
                  ‖c * value k (x u) + value k (a z)‖ := norm_le_norm_sub_add ..
            _ ≤ _ := by linarith only [err, hpre]
        · have he : ‖(c * value k (x u) + value k (a z)) - (c * xe u + ae z)‖ ≤
              m * DX + DA := by
            rw [show (c * value k (x u) + value k (a z)) - (c * xe u + ae z) =
                c * (value k (x u) - xe u) + (value k (a z) - ae z) by ring]
            exact (norm_add_le ..).trans (add_le_add (hprod _ _ (hdx u)) (hda z))
          calc
            _ = ‖(value k (walshGrainMulAdd e.2 (x u) (a z)) -
                  (c * value k (x u) + value k (a z))) +
                  ((c * value k (x u) + value k (a z)) - (c * xe u + ae z))‖ := by rw [sub_add_sub_cancel]
            _ ≤ _ := (norm_add_le ..).trans (by linarith only [he, err])
    have nextFit : (A + m * X + eps k) + mass tail * X + tail.length * eps k ≤ _ :=
      (show _ ≤ (2 : ℝ)^(24*k) by convert fit using 1; ring)
    obtain ⟨h₁,h₂⟩ := ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))
      (selected e.1 e.2 x a) (exactSelected e.1 e.2 xe ae) _ _
      (fun z => (localBounds z).1) (fun z => (localBounds z).2) nextFit
    constructor
    · intro z
      change ‖value k (selectedFold tail x (selected e.1 e.2 x a) z)‖ ≤ _
      convert h₁ z using 1; ring
    · intro z
      change ‖value k (selectedFold tail x (selected e.1 e.2 x a) z) -
        exactFold tail xe (exactSelected e.1 e.2 xe ae) z‖ ≤ _
      convert h₂ z using 1; ring

private def asVector {k n : ℕ} (a : Rows k n) : Vector n := WithLp.toLp 2 (value k ∘ a)

private theorem vector_bound {n : ℕ} (v : Vector n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ z, ‖v z‖ ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _z : Fin n, B^2 := Finset.sum_le_sum fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h z) 2
    _ = _ := by simp

/-- Weighted count in the emitted common spine: copies cost zero precision,
signs one local error, and normalized terminal calls seven. -/
def chargedSpineWeight {a : ℕ} : List (SourceOp a) → ℕ
  | [] => 0
  | .xor _ :: ops => chargedSpineWeight ops
  | .sign _ :: ops => chargedSpineWeight ops + 1
  | .child _ :: ops => chargedSpineWeight ops + 7

def chargedCommonFault (mask : Finset (Fin k)) (j : Fin (agenda mask).length) : ℝ :=
  chargedSpineWeight (commonOpsAt k) * (Real.sqrt (N mask j) * eps k)

private theorem emitOps_reached_fault (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) mask j) (i : I) (U : ℝ)
    (input : ‖asVector (x i)‖ ≤ U)
    (fit : 8 * (U + chargedSpineWeight ops * (Real.sqrt (N mask j) * eps k)) + 6 * eps k ≤
      (2 : ℝ)^(24*k)) :
    ‖asVector ((emitOps mask j hs w b ops x).out i) -
      (emitOps mask j hs w b ops x).action i (asVector (x i))‖ ≤
        chargedSpineWeight ops * (Real.sqrt (N mask j) * eps k) := by
  let δ := Real.sqrt (N mask j) * eps k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hU : 0 ≤ U := (norm_nonneg _).trans input
  have hε : 0 ≤ eps k := by positivity
  induction ops with
  | nil =>
    have eq : asVector ((emitOps mask j hs w b [] x).out i) =
        (emitOps mask j hs w b [] x).action i (asVector (x i)) := by
      apply PiLp.ext; intro z
      rw [emitOps, localCopy_action]
      rfl
    rw [eq, sub_self, norm_zero]; simp [chargedSpineWeight]
  | cons op ops ih =>
    let g : ℕ := match op with | .xor _ => 0 | .sign _ => 1 | .child _ => 7
    have cnt : chargedSpineWeight (op :: ops) = chargedSpineWeight ops + g := by cases op <;> simp [chargedSpineWeight, g]
    rw [cnt, Nat.cast_add, add_mul] at fit ⊢
    change 8 * (U + ((chargedSpineWeight ops : ℝ) * δ + (g : ℝ) * δ)) + 6 * eps k ≤ _ at fit
    have hg : 0 ≤ (g : ℝ) * δ := mul_nonneg (by positivity) hδ
    have subfit : 8 * (U + (chargedSpineWeight ops : ℝ) * δ) + 6 * eps k ≤ (2 : ℝ)^(24*k) := by linarith
    let t := emitOps mask j hs w b ops x
    let q := emitOp mask j hs w b op t.out
    let u := asVector (t.out i)
    let v := t.action i (asVector (x i))
    have herr : ‖u-v‖ ≤ (chargedSpineWeight ops : ℝ) * δ := ih subfit
    have hn : ‖u‖ ≤ U + (chargedSpineWeight ops : ℝ) * δ := by
      refine (norm_le_norm_sub_add u v).trans ?_
      have hv : ‖v‖ ≤ U := (emitChargedCommon_norm_aux mask j hs w b ops x i _).le.trans input
      linarith only [herr,hv]
    have H : ∀ z, ‖asVector (q.out i) z - q.action i u z‖ ≤ (g : ℝ) * eps k := by
      intro z
      cases op with
      | xor a =>
        dsimp [g]
        have eq : asVector (q.out i) z = q.action i u z := by
          unfold q emitOp; rw [localCopy_action]; rfl
        simp [eq]
      | sign φ =>
        dsimp [g]
        unfold q emitOp
        refine (mac_row_fault _ _ _ _ i z ?_).trans (by simp)
        apply (PiLp.norm_apply_le _ z).trans
        have ns := emitChargedCommon_norm_aux mask j hs w b [.sign φ] t.out i u
        have he : (emitOps mask j hs w b [.sign φ] t.out).action i u = q.action i u := by
          rw [emitOps, Pass.then_action]
          congr 1
          apply PiLp.ext; intro a
          rw [emitOps, localCopy_action]; rfl
        rw [he] at ns
        change ‖q.action i u‖ ≤ _
        rw [ns]
        linarith only [subfit, hε, hn, norm_nonneg u]
      | child a =>
        change ‖value k (q.out i z) - q.action i u z‖ ≤ 7 * eps k
        exact terminalLane_row_fault _ _ _ _ ((norm_nonneg u).trans hn)
          (fun r => (PiLp.norm_apply_le u r).trans hn) subfit z
    have loc : ‖asVector (q.out i) - q.action i u‖ ≤ (g : ℝ) * δ := by
      have hh := vector_bound (asVector (q.out i) - q.action i u) ((g : ℝ) * eps k) (by positivity) H
      dsimp [δ]; convert hh using 1; ring
    have hq (a : Vector (N mask j)) : ‖q.action i a‖ = ‖a‖ := by
      have he : (emitOps mask j hs w b [op] t.out).action i a = q.action i a := by
        rw [emitOps, Pass.then_action]
        congr 1
        apply PiLp.ext; intro r
        rw [emitOps, localCopy_action]; rfl
      rw [← he]; exact emitChargedCommon_norm_aux mask j hs w b [op] t.out i a
    rw [emitOps, Pass.then_action]
    change ‖asVector (q.out i) - q.action i v‖ ≤ _
    rw [show asVector (q.out i) - q.action i v =
       (asVector (q.out i) - q.action i u) + q.action i (u-v) by rw [map_sub, sub_add_sub_cancel]]
    refine (norm_add_le ..).trans ?_
    rw [hq]
    linarith only [loc,herr]

/-- Reached precision on the actual common-spine trajectory. -/
theorem emitChargedCommon_reached_fault (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (x : Bank (I := I) mask j) (i : I) (U : ℝ)
    (input : ‖asVector (x i)‖ ≤ U)
    (prefixHeadroom : 8 * (U + chargedCommonFault mask j) + 6 * eps k ≤ (2 : ℝ)^(24*k)) :
    ‖asVector ((emitChargedCommon mask j hs w b x).code.trajectory i).final -
      (emitChargedCommon mask j hs w b x).action i (asVector (x i))‖ ≤ chargedCommonFault mask j := by
  rw [WalshOpenPiece.trajectory_final]
  exact emitOps_reached_fault mask j hs w b _ x i U input prefixHeadroom

#print axioms emitChargedCommon_reached_fault

private theorem gatherMass (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    mass (gatherEntries mask j hs r d w b) = (endpoints r).length := by
  have hp : |(hermiteFractionValue plus : ℝ)| = 1 := by
    norm_num [plus, hermiteFractionValue,
      Grid.whole, Grid.tag]
  simp [mass, gatherEntries, List.map_map, Function.comp_def, hp]

private theorem scatterMass (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction) :
    mass (scatterEntries mask j hs r d w b rect) =
      (endpoints r).length * (|(hermiteFractionValue rect : ℝ)| / 2) := by
  have hp : |(queryWeight k b (d.cast (queries_eq k)) : ℝ)| = 1 / 2 := by
    simp [queryWeight, abs_mul, abs_pow]
  simp [mass, scatterEntries, List.map_map, Function.comp_def, (exactFraction_spec _).1,
    Rat.cast_mul, abs_mul, hp, div_eq_mul_inv, mul_comm]

/-- Rounding through the two endpoint loops, using the actual reached child
bank. `fault` isolates the still separate precision obligation for the common
spine (starting on its rounded gather); it is not a readiness premise. -/
theorem scheduledChargedVisit_bounds_of_common (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction)
    (src total : Bank (I := I) mask j) (i : I) (acc : Fin (N mask j) → ℂ)
    (X A D F : ℝ) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (source : ∀ z, ‖value k (src i z)‖ ≤ X) (initial : ∀ z, ‖value k (total i z)‖ ≤ A)
    (accError : ∀ z, ‖value k (total i z) - acc z‖ ≤ D) :
    let L : ℝ := (endpoints r).length
    let W : ℝ := L * (|(hermiteFractionValue rect : ℝ)| / 2)
    let C := Real.sqrt (N mask j)
    let E := L * eps k
    let G := L * X + E
    let B := C * G + F
    let gather := chargedGather mask j hs r d w b ∘ src
    let common := emitChargedCommon mask j hs w b gather
    let mid := (common.code.trajectory i).final
    let xe := exactFold (gatherEntries mask j hs r d w b) (value k ∘ src i) 0
    let me := common.action i (WithLp.toLp 2 xe)
    let out := chargedScatter mask j hs r d w b rect mid (total i)
    G ≤ (2 : ℝ)^(24*k) → A + W * B + E ≤ (2 : ℝ)^(24*k) →
    ‖common.action i‖ ≤ 1 → ‖asVector mid - common.action i (asVector (gather i))‖ ≤ F →
    (∀ z, ‖value k (out z)‖ ≤ A + W * B + E) ∧
    (∀ z, ‖value k (out z) - exactFold (scatterEntries mask j hs r d w b rect) me acc z‖ ≤
      D + W * (C * E + F) + E) := by
  intro L W C E G B gather common mid xe me out fitG fitS contract fault
  have hE : 0 ≤ E := by dsimp [E,L]; positivity
  have hG : 0 ≤ G := by dsimp [G,L]; positivity
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  have hv : value k (0 : Record k) = 0 := by
    unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
    simp
  obtain ⟨gSize,gError⟩ := selectedFold_bounds (gatherEntries mask j hs r d w b)
    (by intro e he; obtain ⟨v,_,rfl⟩ := List.mem_map.mp he; change hermiteFractionValid plus; unfold hermiteFractionValid; decide)
    (src i) (fun _ => 0) (value k ∘ src i) 0 X 0 0 0 hX le_rfl source
    (by simp [hv]) (by simp) (by simp [hv])
    (by simpa [gatherMass, show (gatherEntries mask j hs r d w b).length = (endpoints r).length from List.length_map _, E, G, L] using fitG)
  have hg : ‖asVector (gather i)‖ ≤ C * G := by
    apply vector_bound _ _ hG
    simpa [asVector,gather,chargedGather,gatherMass,show (gatherEntries mask j hs r d w b).length = (endpoints r).length from List.length_map _,G,E,L] using gSize
  have hgErr : ‖asVector (gather i) - WithLp.toLp 2 xe‖ ≤ C * E := by
    apply vector_bound _ _ hE
    simpa [asVector,gather,chargedGather,gatherMass,gatherEntries,xe,E,L] using gError
  have gain (v : Vector (N mask j)) : ‖common.action i v‖ ≤ ‖v‖ :=
    ((common.action i).le_opNorm v).trans (by simpa using (
      mul_le_mul_of_nonneg_right contract (norm_nonneg v)))
  have hm : ‖asVector mid‖ ≤ B := by
    exact (norm_le_norm_sub_add (asVector mid) (common.action i (asVector (gather i)))).trans
      (by linarith only [fault,(gain _).trans hg])
  have hmErr : ‖asVector mid - me‖ ≤ C * E + F := by
    calc
      _ = ‖(asVector mid - common.action i (asVector (gather i))) +
          common.action i (asVector (gather i) - WithLp.toLp 2 xe)‖ := by
        rw [map_sub, sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le ..).trans (by linarith only [fault,(gain _).trans hgErr])
  obtain ⟨sSize,sError⟩ := selectedFold_bounds (scatterEntries mask j hs r d w b rect)
    (by
      intro e he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      exact (exactFraction_spec _).2)
    mid (total i) me acc B A (C * E + F) D hB (by dsimp [C]; positivity)
    (fun z => (PiLp.norm_apply_le (asVector mid) z).trans hm) initial
    (fun z => (PiLp.norm_apply_le (asVector mid - me) z).trans hmErr) accError
    (by simpa [scatterMass, show (scatterEntries mask j hs r d w b rect).length = (endpoints r).length from List.length_map _, W, E, L] using fitS)
  exact ⟨by simpa [out,chargedScatter,scatterMass,show (scatterEntries mask j hs r d w b rect).length = (endpoints r).length from List.length_map _,W,E,L] using sSize,
    by simpa [out,chargedScatter,scatterMass,show (scatterEntries mask j hs r d w b rect).length = (endpoints r).length from List.length_map _,W,E,L] using sError⟩

/-- The actual gather schedule has the exact sum of the pinned input rows,
with the same slot and order as the rounded `chargedGather`. -/
theorem chargedGather_exact (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (x : Fin (N mask j) → ℂ)
    (a : Slice mask j) (z : AddrK mask j) :
    let C := walshChargedKernelFactors (p k) r
    let mat (P : Plan (Ax (M k) (B k) (p k)) 1 1) :=
      complexPlan (width mask j) (cast (congrArg (fun n => Plan n 1 1) (axes_eq k)) P)
    exactFold (gatherEntries mask j hs r d w b) x 0 (slot mask j hs w b (a,z)) =
      ((endpoints r).map fun v => (mat (C.input d v) *ᵥ
        (fun u => x (slot mask j hs v b (a,u)))) z).sum := by
  intro C mat
  rw [exactFold_row]
  change 0 + _ = _
  rw [zero_add, gatherEntries, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, endpointRead_hit, Option.map_some, Option.getD_some]
  rw [(chargedEndpointRows mask j r d v _ z).1]
  have h : hermiteFractionValue plus = 1 := by decide +kernel
  simp [h]

private theorem endpointRead_miss (hs : (sh mask j).level = 1) (d : Fin (p k+1))
    (w v u : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (az : Slice mask j × AddrK mask j)
    (hne : v ≠ u) : endpointRead mask j hs d w v v b true (slot mask j hs u b az) = none := by
  unfold endpointRead
  apply dite_eq_right
  rintro ⟨a,he⟩
  apply hne
  have H := scheduledFreeSlot_injective mask j hs
    (a₁ := (a.1,v,b,a.2)) (a₂ := (az.1,u,b,az.2)) he
  exact congrArg (fun q : Slice mask j × (WalshFilmLabel k × Fin (walshShiftCount k) × AddrK mask j) => q.2.1) H

/-- The exact scatter multiplies the actual output reindexing by the
rectangle and query coefficient, adding it once to each incident label. -/
theorem chargedScatter_exact (hs : (sh mask j).level = 1) (r : ChargedAt k) (d : Fin (p k+1))
    (w u : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction)
    (x acc : Fin (N mask j) → ℂ) (a : Slice mask j) (z : AddrK mask j) :
    let C := walshChargedKernelFactors (p k) r
    let mat (P : Plan (Ax (M k) (B k) (p k)) 1 1) :=
      complexPlan (width mask j) (cast (congrArg (fun n => Plan n 1 1) (axes_eq k)) P)
    exactFold (scatterEntries mask j hs r d w b rect) x acc (slot mask j hs u b (a,z)) =
      acc (slot mask j hs u b (a,z)) +
      if u ∈ chargedEndpoint r then
        ((queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect : ℚ) : ℂ) *
          (mat (C.output d u) *ᵥ (fun t => x (slot mask j hs w b (a,t)))) z
      else 0 := by
  intro C mat
  rw [exactFold_row, scatterEntries, List.map_map]
  congr 1
  let weight := queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect
  have h (v : WalshFilmLabel k) :
      (((endpointRead mask j hs d w v v b true (slot mask j hs u b (a,z))).map
      (fun t => (hermiteFractionValue (exactFraction weight) : ℂ) * x t)).getD 0) =
      if v = u then (weight : ℂ) * (mat (C.output d u) *ᵥ (fun t => x (slot mask j hs w b (a,t)))) z else 0 := by
    by_cases hv : v = u
    · subst v
      rw [ite_eq_left rfl, endpointRead_hit, (chargedEndpointRows mask j r d u _ z).2]
      simp [(exactFraction_spec weight).1]
    · rw [ite_eq_right hv, endpointRead_miss mask j hs d w v u b (a,z) hv]
      rfl
  change ((endpoints r).map (fun v => (((endpointRead mask j hs d w v v b true
    (slot mask j hs u b (a,z))).map (fun t => (hermiteFractionValue (exactFraction weight) : ℂ) * x t)).getD 0))).sum = _
  simp only [h, endpoints, Finset.sum_map_toList, Finset.sum_ite_eq', Set.mem_toFinset]
  split_ifs <;> rfl

/-- One rectangle, fixed geometry: lexicographic query/shift visits. The
read-only source persists across all visits; the rounded total is threaded. -/
def scheduledChargedEntries (k : ℕ) : List (Fin (p k+1) × Fin (walshShiftCount k)) :=
  (List.finRange (p k+1)).flatMap fun d => (List.finRange (walshShiftCount k)).map fun b => (d,b)

private abbrev State := Rows k (N mask j) × Rows k (N mask j)

private def visitCommon (hs : (sh mask j).level = 1) (r : ChargedAt k) (w : WalshFilmLabel k)
    (e : Fin (p k+1) × Fin (walshShiftCount k)) :=
  emitChargedCommon mask j hs w e.2 (chargedGather mask j hs r e.1 w e.2 ∘
    (Prod.fst : State mask j → _))

private def chargedStep (hs : (sh mask j).level = 1) (r : ChargedAt k) (w : WalshFilmLabel k)
    (rect : HermiteFraction) (e : Fin (p k+1) × Fin (walshShiftCount k)) (za : State mask j) : State mask j :=
  (za.1,chargedScatter mask j hs r e.1 w e.2 rect
    (((visitCommon mask j hs r w e).code.trajectory za).final) za.2)

private theorem chargedStepsRun (hs : (sh mask j).level = 1) (r : ChargedAt k) (w : WalshFilmLabel k)
    (rect : HermiteFraction) (es : List (Fin (p k+1) × Fin (walshShiftCount k))) :
    ∃ T S, BoundedTask T S (fun za : State mask j => send (packed za.1 za.2))
      (fun za => let y := es.foldl (fun a e => chargedStep mask j hs r w rect e a) za
        send (packed y.1 y.2)) := by
  induction es with
  | nil => exact ⟨_,_,(BoundedTask.of_time (Easy.identity : Easy (id : PairBank → PairBank))).on
      (fun za : State mask j => packed za.1 za.2)⟩
  | cons e es ih =>
    obtain ⟨T,S,run⟩ := scheduledChargedVisit mask j hs r e.1 w e.2 rect
      (Prod.fst : State mask j → _) Prod.snd
    obtain ⟨T',S',rest⟩ := ih
    let next := chargedStep mask j hs r w rect e
    change ∃ T S, BoundedTask T S (fun za : State mask j => send (packed za.1 za.2))
      (fun za => let y := es.foldl (fun a e => chargedStep mask j hs r w rect e a) (next za)
        send (packed y.1 y.2))
    exact ⟨_,_,run.compose (rest.on next)⟩

def scheduledChargedTotal (hs : (sh mask j).level = 1) (r : ChargedAt k) (w : WalshFilmLabel k)
    (rect : HermiteFraction) (src total : Rows k (N mask j)) : Rows k (N mask j) :=
  ((scheduledChargedEntries k).foldl (fun a e => chargedStep mask j hs r w rect e a) (src,total)).2

private def chargedExactStep (hs : (sh mask j).level = 1) (r : ChargedAt k) (w : WalshFilmLabel k)
    (rect : HermiteFraction) (src : Rows k (N mask j))
    (acc : Fin (N mask j) → ℂ) (e : Fin (p k+1) × Fin (walshShiftCount k)) : Fin (N mask j) → ℂ :=
  let mid := (visitCommon mask j hs r w e).action (src, fun _ => 0)
    (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r e.1 w e.2) (value k ∘ src) 0))
  exactFold (scatterEntries mask j hs r e.1 w e.2 rect) mid acc

set_option maxHeartbeats 1800000 in
/-- The actual lexicographic fold adds one visit budget to the reached total
and one visit error to its discrepancy. The saved source is unchanged. -/
theorem scheduledChargedTotal_bounds_of_common (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (w : WalshFilmLabel k) (rect : HermiteFraction) (src total : Rows k (N mask j))
    (acc : Fin (N mask j) → ℂ) (X A D F : ℝ) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (source : ∀ z, ‖value k (src z)‖ ≤ X) (initial : ∀ z, ‖value k (total z)‖ ≤ A)
    (accError : ∀ z, ‖value k (total z) - acc z‖ ≤ D) :
    let L : ℝ := (endpoints r).length
    let W : ℝ := L * (|(hermiteFractionValue rect : ℝ)| / 2)
    let C := Real.sqrt (N mask j)
    let E := L * eps k
    let G := L * X + E
    let P := W * (C * G + F) + E
    let Q := W * (C * E + F) + E
    let es := scheduledChargedEntries k
    G ≤ (2 : ℝ)^(24*k) → A + es.length * P ≤ (2 : ℝ)^(24*k) →
    (∀ e ∈ es, ∀ a : Rows k (N mask j), ‖(visitCommon mask j hs r w e).action (src,a)‖ ≤ 1) →
    (∀ e ∈ es, ∀ a : Rows k (N mask j),
      let common := visitCommon mask j hs r w e
      ‖asVector (common.code.trajectory (src,a)).final - common.action (src,a)
        (asVector (chargedGather mask j hs r e.1 w e.2 src))‖ ≤ F) →
    (∀ z, ‖value k (scheduledChargedTotal mask j hs r w rect src total z)‖ ≤ A + es.length * P) ∧
    (∀ z, ‖value k (scheduledChargedTotal mask j hs r w rect src total z) -
      es.foldl (chargedExactStep mask j hs r w rect src) acc z‖ ≤ D + es.length * Q) := by
  intro L weight C E G P Q es fitG fit contract fault
  have hP : 0 ≤ P := by dsimp [P,weight,C,G,E,L]; positivity
  -- The exact action does not depend on parked total records.
  have same (e : Fin (p k+1) × Fin (walshShiftCount k)) (a : Rows k (N mask j)) :
      (visitCommon mask j hs r w e).action (src,a) = (visitCommon mask j hs r w e).action (src,fun _ => 0) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro t
    let hl : 0 < (sh mask j).level := by omega
    let R := bankChart k (sh mask j) hl t
    by_cases hh : R.1.val % W k = (role w e.2).val
    · have hd := (geometry mask j).2.2
      have hg : R.1.val / W k < groups (W k) (sh mask j) := by
        have hp := R.1.isLt
        change R.1.val < (sh mask j).pref at hp
        have hhprod := groups_mul (W := W k) hl hd
        apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt (role w e.2).isLt)).2
        exact hp.trans_le (by omega)
      let g : Fin (groups (W k) (sh mask j)) := ⟨R.1.val / W k,hg⟩
      let az : Slice mask j × AddrK mask j := ((g,R.2.2),R.2.1)
      have ht : t = slot mask j hs w e.2 az := by
        obtain ⟨a,ha,he⟩ := bankChart_slot hl hd g R.2.2 w e.2 R.2.1
        apply (bankChart k _ hl).injective
        change R = bankChart k _ hl (projectionSlot hl hd g R.2.2 w e.2 R.2.1)
        rw [he]
        have eq : R.1 = a := Fin.ext (by
          rw [ha, ← hh]
          dsimp [g]
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod (R.1.val) (W k)).symm)
        exact Prod.ext eq rfl
      rw [ht]
      exact (emitChargedCommon_projected mask j hs r e.1 w e.2 _ _ v az.1 az.2).trans
        (emitChargedCommon_projected mask j hs r e.1 w e.2 _ _ v az.1 az.2).symm
    · exact (emitOps_other mask j hs w e.2 (commonOpsAt k) _ _ v t hh).trans
        (emitOps_other mask j hs w e.2 (commonOpsAt k) _ _ v t hh).symm
  have go (ls : List (Fin (p k+1) × Fin (walshShiftCount k))) (mem : ∀ e ∈ ls, e ∈ es)
      (a : Rows k (N mask j)) (u : Fin (N mask j) → ℂ) (Y H : ℝ)
      (size : ∀ z, ‖value k (a z)‖ ≤ Y) (err : ∀ z, ‖value k (a z) - u z‖ ≤ H)
      (ready : Y + ls.length * P ≤ (2 : ℝ)^(24*k)) :
      (∀ z, ‖value k ((ls.foldl (fun st e => chargedStep mask j hs r w rect e st) (src,a)).2 z)‖ ≤
        Y + ls.length * P) ∧
      (∀ z, ‖value k ((ls.foldl (fun st e => chargedStep mask j hs r w rect e st) (src,a)).2 z) -
        ls.foldl (chargedExactStep mask j hs r w rect src) u z‖ ≤ H + ls.length * Q) := by
    induction ls generalizing a u Y H with
    | nil => simpa using And.intro size err
    | cons e ls ih =>
      let next := (chargedStep mask j hs r w rect e (src,a)).2
      have hm := mem e (List.mem_cons_self ..)
      have hr : Y + P ≤ (2 : ℝ)^(24*k) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ready
        nlinarith only [ready, mul_nonneg (show (0 : ℝ) ≤ ls.length by positivity) hP]
      obtain ⟨hsz,her⟩ := scheduledChargedVisit_bounds_of_common mask j hs r e.1 w e.2 rect
        (Prod.fst : State mask j → _) Prod.snd (src,a) u X Y H F hX hF source size err fitG
        (by dsimp [P] at hr; convert hr using 1; ring) (contract e hm a) (fault e hm a)
      have hs' : ∀ z, ‖value k (next z)‖ ≤ Y + P := by
        intro z
        convert hsz z using 1 <;> first | rfl | (dsimp [P,weight,C,G,E,L]; ring)
      have he' : ∀ z, ‖value k (next z) - chargedExactStep mask j hs r w rect src u e z‖ ≤ H + Q := by
        intro z
        change ‖value k (next z) - exactFold _ ((visitCommon mask j hs r w e).action
          (src,fun _ => 0) _) u z‖ ≤ _
        rw [← same e a]
        convert her z using 1 <;> first | rfl | (dsimp [Q,weight,C,E,L]; ring)
      have ht : Y + P + ls.length * P ≤ (2 : ℝ)^(24*k) := by
        convert ready using 1
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      obtain ⟨b₁,b₂⟩ := ih (fun f hf => mem f (List.mem_cons_of_mem _ hf)) next
        (chargedExactStep mask j hs r w rect src u e) (Y+P) (H+Q) hs' he' ht
      exact ⟨fun z => by convert b₁ z using 1 <;> first | rfl | (simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring),
        fun z => by convert b₂ z using 1 <;> first | rfl | (simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring)⟩
  exact go es (fun _ h => h) total acc A D initial accError fit

/-- The charged query/shift fold, with both common-spine premises discharged.
The remaining hypotheses are scalar headroom inequalities for the gather,
the terminal prefixes, and the full scatter accumulation. -/
theorem scheduledChargedTotal_bounds (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (w : WalshFilmLabel k) (rect : HermiteFraction) (src total : Rows k (N mask j))
    (acc : Fin (N mask j) → ℂ) (X A D : ℝ) (hX : 0 ≤ X)
    (source : ∀ z, ‖value k (src z)‖ ≤ X) (initial : ∀ z, ‖value k (total z)‖ ≤ A)
    (accError : ∀ z, ‖value k (total z) - acc z‖ ≤ D) :
    let L : ℝ := (endpoints r).length
    let W : ℝ := L * (|(hermiteFractionValue rect : ℝ)| / 2)
    let C := Real.sqrt (N mask j)
    let E := L * eps k
    let G := L * X + E
    let F := chargedCommonFault mask j
    let P := W * (C * G + F) + E
    let Q := W * (C * E + F) + E
    let es := scheduledChargedEntries k
    (gatherHeadroom : G ≤ (2 : ℝ)^(24*k)) →
    (terminalPrefixHeadroom : 8 * (C * G + F) + 6 * eps k ≤ (2 : ℝ)^(24*k)) →
    (scatterHeadroom : A + es.length * P ≤ (2 : ℝ)^(24*k)) →
    (∀ z, ‖value k (scheduledChargedTotal mask j hs r w rect src total z)‖ ≤ A + es.length * P) ∧
    (∀ z, ‖value k (scheduledChargedTotal mask j hs r w rect src total z) -
      es.foldl (chargedExactStep mask j hs r w rect src) acc z‖ ≤ D + es.length * Q) := by
  intro L W C E G F P Q es gatherHeadroom terminalPrefixHeadroom scatterHeadroom
  have hF : 0 ≤ F := by dsimp [F,chargedCommonFault]; positivity
  refine scheduledChargedTotal_bounds_of_common mask j hs r w rect src total acc X A D F hX hF
    source initial accError gatherHeadroom scatterHeadroom ?_ ?_
  · intro e _ a
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [visitCommon, emitChargedCommon_isometry, one_mul]
  · intro e _ a
    have hv : value k (0 : Record k) = 0 := by
      unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
      simp
    obtain ⟨gSize,_⟩ := selectedFold_bounds (gatherEntries mask j hs r e.1 w e.2)
      (by intro e he; obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
          change hermiteFractionValid plus; unfold hermiteFractionValid; decide)
      src (fun _ => 0) (value k ∘ src) 0 X 0 0 0 hX le_rfl source
      (by simp [hv]) (by simp) (by simp [hv])
      (by simpa [gatherMass, show (gatherEntries mask j hs r e.1 w e.2).length = (endpoints r).length from List.length_map _, E, G, L] using gatherHeadroom)
    have hg : ‖asVector (chargedGather mask j hs r e.1 w e.2 src)‖ ≤ C * G := by
      apply vector_bound _ _ (by dsimp [G,E,L]; positivity)
      simpa [asVector,chargedGather,gatherMass,show (gatherEntries mask j hs r e.1 w e.2).length = (endpoints r).length from List.length_map _,G,E,L] using gSize
    exact emitChargedCommon_reached_fault mask j hs w e.2
      (chargedGather mask j hs r e.1 w e.2 ∘ (Prod.fst : State mask j → _)) (src,a)
      (C * G) hg terminalPrefixHeadroom

#print axioms scheduledChargedTotal_bounds

/-- Fixed geometry, all visits. Only the live total changes. -/
theorem scheduledChargedRectangle (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (w : WalshFilmLabel k) (rect : HermiteFraction) (src total : Bank (I := I) mask j) :
    ∃ T S, BoundedTask T S (fun i => send (walshPieceProgBank (src i),walshPieceProgBank (total i)))
      (fun i => send (walshPieceProgBank (src i),walshPieceProgBank (scheduledChargedTotal mask j hs r w rect (src i) (total i)))) := by
  have saved (es : List (Fin (p k+1) × Fin (walshShiftCount k))) (za : State mask j) :
      (es.foldl (fun a e => chargedStep mask j hs r w rect e a) za).1 = za.1 := by
    induction es generalizing za with
    | nil => rfl
    | cons e es ih => exact ih (chargedStep mask j hs r w rect e za)
  obtain ⟨T,S,run⟩ := chargedStepsRun mask j hs r w rect (scheduledChargedEntries k)
  refine ⟨_,_,(run.on (fun i => (src i,total i))).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  change send (packed _ (scheduledChargedTotal mask j hs r w rect (src i) (total i))) = _
  rw [saved]
  rfl

/-- Exact operator for the same gather/common/scatter visit that runs above.
The source and total vectors can be independently varied. -/
theorem scheduledChargedVisit_exact (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w u : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (rect : HermiteFraction)
    (src _total : Bank (I := I) mask j) (i : I) (x acc : Vector (N mask j))
    (a : Slice mask j) (z : AddrK mask j) :
    let gather := chargedGather mask j hs r d w b ∘ src
    let common := emitChargedCommon mask j hs w b gather
    let xe := exactFold (gatherEntries mask j hs r d w b) x 0
    let mid := common.action i (WithLp.toLp 2 xe)
    let C := walshChargedKernelFactors (p k) r
    let mat (P : Plan (Ax (M k) (B k) (p k)) 1 1) :=
      complexPlan (width mask j) (cast (congrArg (fun n => Plan n 1 1) (axes_eq k)) P)
    let sum (t : AddrK mask j) := ((endpoints r).map fun v =>
      (mat (C.input d v) *ᵥ (fun q => x (slot mask j hs v b (a,q)))) t).sum
    exactFold (scatterEntries mask j hs r d w b rect) mid acc (slot mask j hs u b (a,z)) =
      acc (slot mask j hs u b (a,z)) +
      if u ∈ chargedEndpoint r then
        ((queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect : ℚ) : ℂ) *
          (mat (C.output d u) *ᵥ (mat (C.common d) *ᵥ sum)) z
      else 0 := by
  intro gather common xe mid C mat sum
  rw [chargedScatter_exact]
  have H : (fun t => mid (slot mask j hs w b (a,t))) = mat (C.common d) *ᵥ sum := by
    funext t
    have hp := emitChargedCommon_projected mask j hs r d w b gather i (WithLp.toLp 2 xe) a t
    change mid (slot mask j hs w b (a,t)) = _ at hp
    rw [hp]
    change (mat (C.common d) *ᵥ (fun q => xe (slot mask j hs w b (a,q)))) t = _
    apply congrArg (fun f : AddrK mask j → ℂ => (mat (C.common d) *ᵥ f) t)
    funext q
    exact chargedGather_exact mask j hs r d w b x a q
  rw [H]

/-- Ordered requests depend on the query/shift enumeration, never on the
Cartesian product of endpoint labels. -/
def scheduledChargedRequests (w : WalshFilmLabel k) : List (Fin (A k) × Fin (W k)) :=
  (scheduledChargedEntries k).flatMap fun e => chargedCommonRequests w e.2

theorem scheduledChargedRequests_ranks (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (w : WalshFilmLabel k) :
    ((scheduledChargedEntries k).flatMap fun e => (visitCommon mask j hs r w e).code.calls) =
      (scheduledChargedRequests w).map (fun _ => (1,0)) := by
  simp only [scheduledChargedRequests, List.map_flatMap, visitCommon, emitChargedCommon_requests]

#print axioms chargedCommonOps_eval
#print axioms emitChargedCommon_requests
#print axioms emitChargedCommon_projected
#print axioms emitChargedCommon_rounded
#print axioms chargedEndpointRows
#print axioms chargedGather_exact
#print axioms chargedScatter_exact
#print axioms scheduledChargedVisit
#print axioms scheduledChargedVisit_bounds_of_common
#print axioms scheduledChargedTotal_bounds_of_common
#print axioms scheduledChargedRectangle
#print axioms scheduledChargedVisit_exact
#print axioms scheduledChargedRequests_ranks

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

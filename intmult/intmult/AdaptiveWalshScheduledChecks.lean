/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshMomentFold

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private predAxes scheduledFreeSlot_injective slot_role from AdaptiveWalshFreeRectangleExecution
open private scaledBank slotScale numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private fullConversion_matrix stage_word from OAI.Computability.NearSquareRoot.KernelPassAxes
open private role_inj from AdaptiveWalshGeneratedPhysicalProjection
open private markSlice short from AdaptiveWalshMomentFold
open private emitOps emitOps_calls emitOps_projected emitOps_other localCopy_action from AdaptiveWalshFreeSourceFactor

set_option maxHeartbeats 2000000
noncomputable section
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
private abbrev sh := (agenda mask).get j
private abbrev N := count (A k) (sh mask j)
private abbrev State := WalshPieceState (fun _ : I => k) (fun _ => N mask j)
private abbrev Wire := List Dusk.Pair
private abbrev Check := Fin (walshRepairChecks k)
private abbrev Slice := Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff
private abbrev Site := Slice mask j × WalshFilmLabel k × Addr (A k) (H k (sh mask j))
private abbrev M := Fintype.card (Site mask j)
private def site : Fin (M mask j) ≃ Site mask j := (Fintype.equivFin _).symm

private def slot (hs : (sh mask j).level = 1) (b : Fin (walshShiftCount k)) (a : Site mask j) :=
  scheduledFreeSlot mask j hs a.1 (a.2.1,b,a.2.2)

private def degree (l : Check (k := k)) : Fin (walshShiftCount k) :=
  l.castLE (Nat.div_le_self ..)

/-- Store scaled moments in the first check-count shift positions of each label. -/
def scheduledCheckSlot (hs : (sh mask j).level = 1) (l : Check (k := k)) (a : Site mask j) :=
  slot mask j hs (degree l) a

private theorem checkSlot_injective (hs : (sh mask j).level = 1) :
    Function.Injective (fun p : Check (k := k) × Fin (M mask j) =>
      scheduledCheckSlot mask j hs p.1 (site mask j p.2)) := by
  intro p q h
  let f (p : Check (k := k) × Fin (M mask j)) : Slice mask j × Coord k (H k (sh mask j)) :=
    ((site mask j p.2).1, (site mask j p.2).2.1, degree p.1, (site mask j p.2).2.2)
  have he := scheduledFreeSlot_injective mask j hs (a₁ := f p) (a₂ := f q) h
  have ha := Prod.mk.inj he
  have hb := Prod.mk.inj ha.2
  have hc := Prod.mk.inj hb.2
  exact Prod.ext (Fin.ext (congrArg (fun b : Fin (walshShiftCount k) => b.val) hc.1)) ((site mask j).injective
    (Prod.ext ha.1 (Prod.ext hb.1 hc.2)))

private def source (hs : (sh mask j).level = 1) (x : State (I := I) mask j) (i : I)
    (b : Fin (walshShiftCount k)) (a : Fin (M mask j)) := x i (slot mask j hs b (site mask j a))

/-- Per-degree scale used by the compensated check decoder. -/
def scheduledCheckScale (k l : ℕ) : ℕ := 6 * walshShiftDegree k ^ 2 * (l + 1) + 1

private def weight (l : Check (k := k)) (b : Fin (walshShiftCount k)) : HermiteFraction :=
  exactFraction ((b.val : ℚ) ^ l.val / 2 ^ scheduledCheckScale k l.val)

private def moment (hs : (sh mask j).level = 1) (x : State (I := I) mask j) (i : I) (l : Check (k := k)) :=
  walshMomentTrajectory (List.ofFn fun b => (weight l b,source mask j hs x i b)) (fun _ => 0)

private def momentBank (hs : (sh mask j).level = 1) (x : State (I := I) mask j) : State (I := I) mask j :=
  fun i n => if h : ∃ p : Check (k := k) × Fin (M mask j),
      scheduledCheckSlot mask j hs p.1 (site mask j p.2) = n then
    moment mask j hs x i (Classical.choose h).1 (Classical.choose h).2 else 0

theorem scheduledCheckMoment_readback (hs : (sh mask j).level = 1)
    (x : State (I := I) mask j) (i : I) (l : Check (k := k)) (a : Fin (M mask j)) :
    momentBank mask j hs x i (scheduledCheckSlot mask j hs l (site mask j a)) =
      moment mask j hs x i l a := by
  let f := fun p : Check (k := k) × Fin (M mask j) => scheduledCheckSlot mask j hs p.1 (site mask j p.2)
  have h : ∃ p, f p = f (l,a) := ⟨(l,a),rfl⟩
  have he : Classical.choose h = (l,a) := checkSlot_injective mask j hs (Classical.choose_spec h)
  change (if hh : ∃ p, f p = f (l,a) then moment mask j hs x i (Classical.choose hh).1
    (Classical.choose hh).2 else 0) = _
  rw [dite_eq_left h, he]

private def pick {m : ℕ} (a : Fin m) (xs : Wire) := Iter.pick ([], []) (xs,tally a.val)
private theorem pick_easy {m : ℕ} (a : Fin m) : Easy (pick a) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

private def gather (hs : (sh mask j).level = 1) (xs : Wire) : List Wire :=
  List.ofFn fun b : Fin (walshShiftCount k) => List.ofFn fun a : Fin (M mask j) =>
    pick (slot mask j hs b (site mask j a)) xs

private theorem momentRun (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    ∃ T S, BoundedTask T S (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (momentBank mask j hs x i))) := by
  let z := markSlice (fun _ : Fin (M mask j) => (0 : Record k))
  have G : Easy (gather mask j hs) := Toom.easy_ofFn _ fun b =>
    Toom.easy_ofFn _ fun a => pick_easy _
  let read (prs : List Wire) (a : Check (k := k) × Fin (M mask j)) :=
    pick a.2 (Iter.pick [] (prs,tally a.1.val))
  let put (n : Fin (N mask j)) (prs : List Wire) :=
    if h : ∃ p : Check (k := k) × Fin (M mask j),
      scheduledCheckSlot mask j hs p.1 (site mask j p.2) = n then
      read prs (Classical.choose h) else Dusk.mark (0 : Record k)
  have e (n) : Easy (put n) := by
    unfold put
    split
    · exact ((Easy.identity.pair (Easy.const _)).compose (Iter.facile [])).compose (pick_easy _)
    · exact Easy.const _
  have row (l : Check (k := k)) : ∃ T S, BoundedTask T S
      (fun i => send (gather mask j hs (walshPieceProgBank (x i))))
      (fun i => send (markSlice (moment mask j hs x i l))) := by
    let prep (xs : List Wire) := ((List.ofFn (weight l),xs),z)
    have p : Easy prep := ((Easy.const _).pair Easy.identity).pair (Easy.const _)
    have r := walshMomentRow_bounded (fun _ : I => k) (fun _ => M mask j)
      (fun _ => ∑ b : Fin (walshShiftCount k), short (weight l b)) (fun _ => walshShiftCount k)
      (fun _ => weight l) (source mask j hs x) (fun _ _ => 0) (by
        intro i b; exact Finset.single_le_sum (f := fun b => short (weight l b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    refine ⟨_,_, ((BoundedTask.of_time p).on _).compose
      (r.conform (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl))⟩
    intro i
    simp only [prep, gather, markSlice, source, pick, walshPieceProgBank, Iter.entry]
    rfl
  have fold (ls : List (Check (k := k))) : ∃ T S, BoundedTask T S
      (fun i => send (gather mask j hs (walshPieceProgBank (x i))))
      (fun i => send (ls.map fun l => markSlice (moment mask j hs x i l))) := by
    induction ls with
    | nil => exact ⟨_,_, (BoundedTask.of_time (Easy.const ([] : List Wire))).on _⟩
    | cons l ls ih =>
      obtain ⟨_,_,first⟩ := row l
      obtain ⟨_,_,tail⟩ := ih
      let dup : List Wire → List Wire × List Wire := fun x => (x,x)
      have D : Easy dup := Easy.identity.pair Easy.identity
      have cons : Easy (fun p : Wire × List Wire => p.1 :: p.2) := by fun_prop
      let input (i : I) := gather mask j hs (walshPieceProgBank (x i))
      let a (i : I) := markSlice (moment mask j hs x i l)
      let b (i : I) := ls.map fun l => markSlice (moment mask j hs x i l)
      have hd := ((BoundedTask.of_time D).on input).conform (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun i => send_prod (input i, input i))
      have hc := ((BoundedTask.of_time cons).on (fun i => (a i,b i))).conform
        (fun _ => rfl) (fun _ => rfl) (fun i => (send_prod (a i,b i)).symm) (fun _ => rfl)
      exact ⟨_,_, (hd.compose (first.left (fun i => send (input i)))).compose
        ((tail.right (fun i => send (a i))).compose hc)⟩
  obtain ⟨_,_,s⟩ := fold (List.finRange (walshRepairChecks k))
  have first := (BoundedTask.of_time G).on (fun i => walshPieceProgBank (x i))
  have last := (BoundedTask.of_time (Toom.easy_ofFn put e)).on
    (fun i => List.ofFn fun l => markSlice (moment mask j hs x i l))
  refine ⟨_,_, (first.compose (s.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_)).compose
    (last.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_)⟩
  · intro i
    simp only [List.finRange, List.map_ofFn, Function.comp_def]
  · intro i
    apply congrArg send
    apply congrArg List.ofFn
    funext n
    by_cases h : ∃ p : Check (k := k) × Fin (M mask j),
      scheduledCheckSlot mask j hs p.1 (site mask j p.2) = n
    · simp only [put, momentBank, h, dite_true, read, pick, Iter.entry, markSlice]
    · simp only [put, momentBank, h, dite_false]

private abbrev Lane (k : ℕ) := WalshFilmLabel k × Check (k := k)
private def lanes (k : ℕ) : List (Lane k) := (Finset.univ : Finset (Lane k)).toList
private def axes (k : ℕ) : List (SourceOp (A k)) := ((List.finRange (A k)).map SourceOp.child).reverse

private def convert (hs : (sh mask j).level = 1) : List (Lane k) →
    (x : State (I := I) mask j) → Pass 1 x
  | [], x => emitOps mask j hs (fun _ => 0) ⟨0, by unfold walshShiftCount; positivity⟩ [] x
  | a::rest, x =>
    let p := emitOps mask j hs a.1 (degree a.2) (axes k) x
    p.thenDo (convert hs rest p.out)

/-- Actual ordered label, degree, axis requests (before rank erasure). -/
def scheduledCheckLedger (k : ℕ) : List (WalshFilmLabel k × Fin (walshRepairChecks k) × Fin (A k)) :=
  (lanes k).flatMap fun a => (List.finRange (A k)).map fun t => (a.1,a.2,t)

/-- A single converted bank keeps the actual moments and recursive trajectory. -/
def scheduledChecks (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    Pass 1 (momentBank mask j hs x) := convert mask j hs (lanes k) _

private theorem convert_calls (hs : (sh mask j).level = 1) (rs : List (Lane k))
    (x : State (I := I) mask j) :
    (convert mask j hs rs x).code.calls =
      (rs.flatMap fun a => (List.finRange (A k)).map fun t => (a.1,a.2,t)).map (fun _ => (1,0)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons a rs ih =>
    simp only [convert, Pass.thenDo, WalshOpenPiece.calls, emitOps_calls, ih, List.flatMap_cons,
      List.map_append, List.map_map]
    unfold sourceAxes axes
    simp [List.filterMap_map, Function.comp_def]

theorem scheduledChecks_calls (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    (scheduledChecks mask j hs x).code.calls = (scheduledCheckLedger k).map (fun _ => (1,0)) :=
  convert_calls mask j hs _ _

private theorem axes_plan : sourcePlan (axes k) = fullConversion (List.finRange (A k)).reverse := by
  rw [axes, ← List.map_reverse]
  generalize (List.finRange (A k)).reverse = ls
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change Plan.seq (Plan.child a) (sourcePlan (ls.map SourceOp.child)) = _
    rw [ih]; rfl

private theorem axes_order_independent (h : ℕ) :
    complexPlan h (fullConversion (List.finRange (A k)).reverse) =
      complexPlan h (fullConversion (List.finRange (A k))) := by
  unfold complexPlan
  congr 1
  rw [fullConversion_matrix, fullConversion_matrix]
  simp only [stage_word _ _ (List.nodup_reverse.mpr (List.nodup_finRange (A k))),
    stage_word _ _ (List.nodup_finRange (A k)), List.mem_reverse]

private theorem convert_projected (hs : (sh mask j).level = 1) (rs : List (Lane k)) (hn : rs.Nodup)
    (x : State (I := I) mask j) (i : I) (v : Vector (N mask j))
    (a : Slice mask j) (r : Lane k) :
    let pos : 0 < (sh mask j).level := by omega
    let p := projectionSlot pos (geometry mask j).2.2 a.1 a.2 r.1 (degree r.2)
    (convert mask j hs rs x).action i v ∘ p =
      if r ∈ rs then complexPlan _ (sourcePlan (axes k)) *ᵥ (v ∘ p) else v ∘ p := by
  intro pos p
  induction rs generalizing x v with
  | nil =>
    funext z
    simp only [convert, emitOps, localCopy_action, List.not_mem_nil, ite_false, Function.comp_apply, Equiv.refl_apply]
  | cons b rs ih =>
    have hn := List.nodup_cons.mp hn
    rw [convert, Pass.then_action, ih hn.2]
    by_cases h : r = b
    · subst b
      rw [ite_eq_right hn.1, ite_eq_left (List.mem_cons_self)]
      funext z
      exact emitOps_projected mask j hs r.1 (degree r.2) (axes k) x i v a.1 a.2 z
    · have he : (emitOps mask j hs b.1 (degree b.2) (axes k) x).action i v ∘ p = v ∘ p := by
        funext z
        apply emitOps_other
        have hrole := slot_role mask j hs a.1 a.2 (r.1,degree r.2) z
        change (bankChart k _ pos (p z)).1.val % W k = _ at hrole
        rw [hrole]
        intro he
        obtain ⟨ha,hb⟩ := role_inj (Fin.ext he)
        exact h (Prod.ext ha (Fin.ext (congrArg (fun b : Fin (walshShiftCount k) => b.val) hb)))
      rw [he]
      simp only [List.mem_cons, h, false_or]

/-- Ideal action of the very child sequence whose rounded trajectory supplies
both solver columns. This does not identify that trajectory with the ideal. -/
theorem scheduledChecks_action (hs : (sh mask j).level = 1) (x : State (I := I) mask j)
    (i : I) (v : Vector (N mask j)) (a : Slice mask j) (w : WalshFilmLabel k) (l : Check (k := k)) :
    let p := fun z => scheduledCheckSlot mask j hs l (a,w,z)
    (scheduledChecks mask j hs x).action i v ∘ p =
      complexPlan _ (fullConversion (List.finRange (A k))) *ᵥ (v ∘ p) := by
  intro p
  have h := convert_projected mask j hs (lanes k) (Finset.nodup_toList _) (momentBank mask j hs x) i v a (w,l)
  have hm : (w,l) ∈ lanes k := by simp [lanes]
  dsimp only at h
  rw [ite_eq_left hm, axes_plan, axes_order_independent] at h
  exact h

/-- Execute both checks on the actual weighted/plain outputs, preserving order. -/
theorem scheduledPredictor_checks (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena) (saved : State (I := I) mask j) :
    ∃ (num : State mask j) (T S : I → ℕ),
      ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num ∧
      let weighted := scaledBank mask j (slotScale mask j hs) num
      let a := scheduledChecks mask j hs weighted
      let b := scheduledChecks mask j hs saved
      a.code.calls ++ b.code.calls =
        (scheduledCheckLedger k ++ scheduledCheckLedger k).map (fun _ => (1,0)) ∧
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send ((walshPieceProgBank ((a.code.trajectory i).final),
          walshPieceProgBank ((b.code.trajectory i).final)),walshPieceProgBank (weighted i))) := by
  obtain ⟨num,_,_,fold,pred⟩ := scheduledRoundedPredictor mask j hs cost fit routes saved
  let weighted := scaledBank mask j (slotScale mask j hs) num
  let a := scheduledChecks mask j hs weighted
  let b := scheduledChecks mask j hs saved
  obtain ⟨_,_,p⟩ := momentRun mask j hs weighted
  obtain ⟨_,_,q⟩ := momentRun mask j hs saved
  have ar : BoundedTask a.ticks a.room (fun i => send (walshPieceProgBank (momentBank mask j hs weighted i)))
      (fun i => send (walshPieceProgBank (a.out i))) := ⟨_,a.code.runs⟩
  have br : BoundedTask b.ticks b.room (fun i => send (walshPieceProgBank (momentBank mask j hs saved i)))
      (fun i => send (walshPieceProgBank (b.out i))) := ⟨_,b.code.runs⟩
  let w i := walshPieceProgBank (weighted i)
  let x i := walshPieceProgBank (saved i)
  let ab i := (walshPieceProgBank (a.out i),walshPieceProgBank (b.out i))
  have D : Easy (fun z : Wire × Wire => (z,z.1)) := Easy.identity.pair Easy.fst
  have dup := ((BoundedTask.of_time D).on (fun i => (w i,x i))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => send_prod ( (w i,x i),w i))
  have cv := ((p.compose ar).left (fun i => send (x i))).compose
    ((q.compose br).right (fun i => send (walshPieceProgBank (a.out i))))
  have rr := (pred.compose dup).compose ((cv.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => send_prod (w i,x i)) (fun i => (send_prod (ab i)).symm)).left (fun i => send (w i)))
  exact ⟨num,_,_,fold, by simp only [scheduledChecks_calls, List.map_append],
    rr.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
      simp only [WalshOpenPiece.trajectory_final]
      exact (send_prod (ab i,w i)).symm)⟩

/-- Decode the compensated numerator directly from the actual frequency record. -/
def scheduledCheckFraction (k : ℕ) (imag : Bool) (l : Check (k := k)) (x : Dusk.Pair) : HermiteFraction :=
  (Grid.pull (if imag then x.2 else x.1),
    List.replicate (fractionBits k - scheduledCheckScale k l.val) false ++ [true])

/-- Job at one physical frequency. Weighted and plain components are gathered
in degree order from the two converted banks, never from an exact oracle. -/
def scheduledCheckJob (hs : (sh mask j).level = 1) (a : Site mask j) (imag : Bool)
    (p : Wire × Wire) : GeneratedWalshCorrectionFromChecksInput :=
  let key := (k, List.ofFn fun t => walshGeneratedNodeSign a.2.2 t == 1)
  let col (xs : Wire) := List.ofFn fun l : Check (k := k) =>
    scheduledCheckFraction k imag l (pick (scheduledCheckSlot mask j hs l a) xs)
  (key,(tally (walshRepairChecks k),(col p.1,col p.2)))

/-- The solver's operands are the marks at each reached degree slot. -/
theorem scheduledCheckJob_readback (hs : (sh mask j).level = 1) (a : Site mask j) (imag : Bool)
    (weighted plain : Fin (N mask j) → Record k) :
    let job := scheduledCheckJob mask j hs a imag (walshPieceProgBank weighted,walshPieceProgBank plain)
    job.2.2 =
      (List.ofFn fun l => scheduledCheckFraction k imag l (Dusk.mark (weighted (scheduledCheckSlot mask j hs l a))),
       List.ofFn fun l => scheduledCheckFraction k imag l (Dusk.mark (plain (scheduledCheckSlot mask j hs l a)))) := by
  simp only [scheduledCheckJob, pick, walshPieceProgBank, Iter.entry]

private theorem checkJob_easy (hs : (sh mask j).level = 1) (a : Site mask j) (imag : Bool) :
    Easy (fun p => (generatedWalshRepairHeader (scheduledCheckJob mask j hs a imag p).1,
      (scheduledCheckJob mask j hs a imag p).2)) := by
  have ec (l : Check (k := k)) : Easy (scheduledCheckFraction k imag l) := by
    cases imag
    · exact (Easy.fst.compose Grid.facile_pull).pair (Easy.const _)
    · exact (Easy.snd.compose Grid.facile_pull).pair (Easy.const _)
  have e : Easy (fun xs : Wire => List.ofFn fun l : Check (k := k) =>
      scheduledCheckFraction k imag l (pick (scheduledCheckSlot mask j hs l a) xs)) :=
    Toom.easy_ofFn _ (fun l : Check (k := k) =>
    (pick_easy (scheduledCheckSlot mask j hs l a)).compose (ec l))
  exact (Easy.const (generatedWalshRepairHeader (k, List.ofFn fun t => walshGeneratedNodeSign a.2.2 t == 1))).pair
    ((Easy.const (tally (walshRepairChecks k))).pair ((Easy.fst.compose e).pair (Easy.snd.compose e)))

/-- Fixed-geometry solver for one addressed label/frequency and component,
composed with the complete executable predictor and both forward conversions. -/
theorem scheduledPredictor_solve (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena) (saved : State (I := I) mask j)
    (a : Site mask j) (imag : Bool) :
    ∃ (num : State mask j) (T S : I → ℕ),
      ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num ∧
      let weighted := scaledBank mask j (slotScale mask j hs) num
      let u := scheduledChecks mask j hs weighted
      let v := scheduledChecks mask j hs saved
      let input (i : I) := scheduledCheckJob mask j hs a imag
        (walshPieceProgBank ((u.code.trajectory i).final),walshPieceProgBank ((v.code.trajectory i).final))
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send (generatedWalshCorrectionFromChecks (input i))) := by
  obtain ⟨num,_,_,fold,_,checks⟩ := scheduledPredictor_checks mask j hs cost fit routes saved
  obtain ⟨_,_,solve⟩ := generatedWalshCorrectionFromChecks_bounded
  let u := scheduledChecks mask j hs (scaledBank mask j (slotScale mask j hs) num)
  let v := scheduledChecks mask j hs saved
  let data (i : I) := (walshPieceProgBank ((u.code.trajectory i).final),
    walshPieceProgBank ((v.code.trajectory i).final))
  let input (i : I) := scheduledCheckJob mask j hs a imag (data i)
  let pairOut (i : I) := (data i,walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i))
  have drop := (BoundedTask.of_time (Easy.fst : Easy (fun x : (Wire × Wire) × Wire => x.1))).on pairOut
  exact ⟨num,_,_,fold, ((checks.compose drop).compose ((BoundedTask.of_time (checkJob_easy mask j hs a imag)).on data)).compose
    (solve.on input)⟩

/-- All label/frequency/component jobs consume the same two reached check banks.
No job reruns either the predictor or a conversion. -/
theorem scheduledPredictor_solveAll (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena) (saved : State (I := I) mask j) :
    ∃ (num : State mask j) (T S : I → ℕ),
      ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num ∧
      let u := scheduledChecks mask j hs (scaledBank mask j (slotScale mask j hs) num)
      let v := scheduledChecks mask j hs saved
      let data (i : I) := (walshPieceProgBank ((u.code.trajectory i).final),
        walshPieceProgBank ((v.code.trajectory i).final))
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send (((List.finRange (M mask j)).flatMap fun a => [false,true].map fun imag =>
          generatedWalshCorrectionFromChecks (scheduledCheckJob mask j hs (site mask j a) imag (data i))),
          walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i))) := by
  obtain ⟨num,_,_,fold,_,checks⟩ := scheduledPredictor_checks mask j hs cost fit routes saved
  obtain ⟨_,_,solve⟩ := generatedWalshCorrectionFromChecks_bounded
  let u := scheduledChecks mask j hs (scaledBank mask j (slotScale mask j hs) num)
  let v := scheduledChecks mask j hs saved
  let data (i : I) := (walshPieceProgBank ((u.code.trajectory i).final),
    walshPieceProgBank ((v.code.trajectory i).final))
  let out (a : Fin (M mask j) × Bool) (i : I) := generatedWalshCorrectionFromChecks
    (scheduledCheckJob mask j hs (site mask j a.1) a.2 (data i))
  have jobs (ls : List (Fin (M mask j) × Bool)) : ∃ T S, BoundedTask T S
      (fun i => send (data i)) (fun i => send (ls.map fun a => out a i)) := by
    induction ls with
    | nil => exact ⟨_,_,(BoundedTask.of_time (Easy.const ([] : List (List HermiteFraction × List HermiteFraction)))).on data⟩
    | cons a ls ih =>
      obtain ⟨_,_,next⟩ := ih
      let job (i : I) := scheduledCheckJob mask j hs (site mask j a.1) a.2 (data i)
      have head := ((BoundedTask.of_time (checkJob_easy mask j hs (site mask j a.1) a.2)).on data).compose (solve.on job)
      let dup : Wire × Wire → (Wire × Wire) × (Wire × Wire) := fun p => (p,p)
      have D : Easy dup := Easy.identity.pair Easy.identity
      have hd := ((BoundedTask.of_time D).on data).conform (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun i => send_prod (data i,data i))
      let result (i : I) := (out a i,ls.map fun b => out b i)
      have E : Easy (fun p : (List HermiteFraction × List HermiteFraction) ×
          List (List HermiteFraction × List HermiteFraction) => p.1 :: p.2) := by fun_prop
      have hc := ((BoundedTask.of_time E).on result).conform
        (fun _ => rfl) (fun _ => rfl) (fun i => (send_prod (result i)).symm) (fun _ => rfl)
      exact ⟨_,_, (hd.compose (head.left (fun i => send (data i)))).compose
        ((next.right (fun i => send (out a i))).compose hc)⟩
  obtain ⟨_,_,allJobs⟩ := jobs ((List.finRange (M mask j)).flatMap fun a => [false,true].map fun b => (a,b))
  have jobs' := allJobs.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp only [List.map_flatMap, List.map_map, Function.comp_def, out, data]; rfl)
  let w i := walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i)
  let y i := (List.finRange (M mask j)).flatMap fun a => [false,true].map fun imag =>
    generatedWalshCorrectionFromChecks (scheduledCheckJob mask j hs (site mask j a) imag (data i))
  exact ⟨num,_,_,fold,checks.compose ((jobs'.left (fun i => send (w i))).conform
    (fun _ => rfl) (fun _ => rfl) (fun i => send_prod (data i,w i))
    (fun i => (send_prod (y i,w i)).symm))⟩

#print axioms scheduledPredictor_solveAll
#print axioms scheduledPredictor_solve
#print axioms scheduledCheckJob_readback
#print axioms scheduledCheckMoment_readback
#print axioms scheduledChecks_action
#print axioms scheduledChecks_calls
#print axioms scheduledPredictor_checks

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

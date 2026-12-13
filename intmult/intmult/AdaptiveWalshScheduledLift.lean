/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledInverse

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private sh N State Wire Site Slice Check slot pick pick_easy from AdaptiveWalshScheduledChecks
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private predAxes from AdaptiveWalshFreeRectangleExecution
open private scaledBank slotScale numeratorCoeff bankMac from AdaptiveWalshScheduledDescriptorFilm
open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution

set_option maxHeartbeats 300000
noncomputable section
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

private abbrev Shift (k : ℕ) := Fin (walshShiftCount k)
private abbrev Key := Shift k × Site mask j

private def targetSlot (hs : (sh mask j).level = 1) (p : Key mask j) := slot mask j hs p.1 p.2

private theorem target_inj (hs : (sh mask j).level = 1) : Function.Injective (targetSlot mask j hs) := by
  intro a b h
  let f (p : Key mask j) : Slice mask j × Coord k (H k (sh mask j)) :=
    (p.2.1,p.2.2.1,p.1,p.2.2.2)
  have he := scheduledFreeSlot_injective mask j hs (a₁ := f a) (a₂ := f b) h
  have ha := Prod.mk.inj he
  have hb := Prod.mk.inj ha.2
  have hc := Prod.mk.inj hb.2
  exact Prod.ext hc.1 (Prod.ext ha.1 (Prod.ext hb.1 hc.2))

private def targetKey (hs : (sh mask j).level = 1) (n : Fin (N mask j)) : Option (Key mask j) :=
  if h : ∃ p, targetSlot mask j hs p = n then some (Classical.choose h) else none

private theorem targetKey_at (hs : (sh mask j).level = 1) (p : Key mask j) :
    targetKey mask j hs (targetSlot mask j hs p) = some p := by
  have h : ∃ q, targetSlot mask j hs q = targetSlot mask j hs p := ⟨p,rfl⟩
  have e : Classical.choose h = p := target_inj mask j hs (Classical.choose_spec h)
  unfold targetKey
  rw [dite_eq_left h, e]

private def liftCoeff (hs : (sh mask j).level = 1) (n : Fin (N mask j)) :=
  exactFraction (match targetKey mask j hs n with | none => 0 | some p => (p.1.val : ℚ))

private def liftLeg (hs : (sh mask j).level = 1) (l : Check (k := k))
    (x : State (I := I) mask j) : State (I := I) mask j := fun i n =>
  match targetKey mask j hs n with
  | none => 0
  | some p => x i (scheduledCheckSlot mask j hs l p.2)

private def liftStep (hs : (sh mask j).level = 1) (l : Check (k := k))
    (x a : State (I := I) mask j) : State (I := I) mask j := fun i n =>
  walshGrainMulAdd (liftCoeff mask j hs n) (a i n) (liftLeg mask j hs l x i n)

attribute [local irreducible] count targetKey

private theorem liftStep_run (hs : (sh mask j).level = 1) (l : Check (k := k))
    (x a : State (I := I) mask j) : ∃ T S, BoundedTask T S
      (fun i => send (walshPieceProgBank (x i),walshPieceProgBank (a i)))
      (fun i => send (walshPieceProgBank (liftStep mask j hs l x a i))) := by
  let coeff := liftCoeff mask j hs
  let leg := liftLeg mask j hs l x
  let gather (n : Fin (N mask j)) (z : Wire) := match targetKey mask j hs n with
    | none => Dusk.mark (0 : Record k) | some p => pick (scheduledCheckSlot mask j hs l p.2) z
  have g (n) : Easy (gather n) := by
    unfold gather
    split
    · exact Easy.const _
    · next p _ => exact pick_easy (scheduledCheckSlot mask j hs l p.2)
  let frame (z : Wire × Wire) := (List.ofFn coeff,(z.2,List.ofFn fun n => gather n z.1))
  have e : Easy frame := (Easy.const _).pair
    (Easy.snd.pair (Easy.fst.compose (Toom.easy_ofFn gather g)))
  have r := walshFixedPointSlice_bounded (fun _ : I => k) (fun _ => N mask j)
    (fun _ => ∑ n : Fin (N mask j), ((coeff n).1.2.length + (coeff n).2.length + 1)) (fun _ => coeff) a leg
    (fun _ n => Finset.single_le_sum (f := fun t : Fin (N mask j) => (coeff t).1.2.length + (coeff t).2.length + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ n))
  have H (i : I) : frame (walshPieceProgBank (x i),walshPieceProgBank (a i)) =
      (List.ofFn coeff,(walshPieceProgBank (a i),walshPieceProgBank (leg i))) := by
    have he : (List.ofFn fun n => gather n (walshPieceProgBank (x i))) = walshPieceProgBank (leg i) := by
      unfold walshPieceProgBank
      apply congrArg List.ofFn
      funext n
      cases e : targetKey mask j hs n with
      | none => simp only [gather, leg, liftLeg, e]
      | some p => simp only [gather, leg, liftLeg, e, pick, Iter.entry]
    unfold frame
    rw [he]
  have prep := (BoundedTask.of_time e).on (fun i => (walshPieceProgBank (x i),walshPieceProgBank (a i)))
  exact ⟨_,_,(prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (H i))).compose r⟩

/-- Physical Horner loop; its chronological input must be highest degree first. -/
def scheduledLiftFold (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    List (Check (k := k)) → State (I := I) mask j → State (I := I) mask j
  | [], a => a
  | l::ls, a => scheduledLiftFold hs x ls (liftStep mask j hs l x a)

theorem scheduledLiftFold_run (hs : (sh mask j).level = 1) (x a : State (I := I) mask j)
    (ls : List (Check (k := k))) : ∃ T S, BoundedTask T S
      (fun i => send (walshPieceProgBank (x i),walshPieceProgBank (a i)))
      (fun i => send (walshPieceProgBank (scheduledLiftFold mask j hs x ls a i))) := by
  induction ls generalizing a with
  | nil => exact ⟨_,_,(BoundedTask.of_time (Easy.snd : Easy (fun p : Wire × Wire => p.2))).on
      (fun i => (walshPieceProgBank (x i),walshPieceProgBank (a i)))⟩
  | cons l ls ih =>
    obtain ⟨_,_,step⟩ := liftStep_run mask j hs l x a
    obtain ⟨_,_,tail⟩ := ih (liftStep mask j hs l x a)
    let data (i : I) := (walshPieceProgBank (x i),walshPieceProgBank (a i))
    have D : Easy (fun z : Wire × Wire => (z.1,z)) := Easy.fst.pair Easy.identity
    have dup := ((BoundedTask.of_time D).on data).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => send_prod ((data i).1,data i))
    have tail' := tail.conform (fun _ => rfl) (fun _ => rfl)
      (fun i => (send_prod (walshPieceProgBank (x i),walshPieceProgBank (liftStep mask j hs l x a i))).symm)
      (fun _ => rfl)
    exact ⟨_,_, (dup.compose (step.right (fun i => send (walshPieceProgBank (x i))))).compose tail'⟩

/-- The rounded Horner state restricted to any live shift slot is exactly
its scalar MAC recurrence on the reached inverse records. -/
theorem scheduledLiftFold_readback (hs : (sh mask j).level = 1) (x a : State (I := I) mask j)
    (ls : List (Check (k := k))) (i : I) (b : Shift k) (p : Site mask j) :
    scheduledLiftFold mask j hs x ls a i (slot mask j hs b p) =
      ls.foldl (fun r l => walshGrainMulAdd (exactFraction (b.val : ℚ)) r
        (x i (scheduledCheckSlot mask j hs l p))) (a i (slot mask j hs b p)) := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih =>
    rw [scheduledLiftFold, ih, List.foldl_cons]
    have h := targetKey_at mask j hs (b,p)
    change targetKey mask j hs (slot mask j hs b p) = some (b,p) at h
    rw [liftStep, liftCoeff, liftLeg, h]

/-- Lift every shift from the inverse bank, visiting all degrees in descending order. -/
def scheduledLift (hs : (sh mask j).level = 1) (x : State (I := I) mask j) : State (I := I) mask j :=
  scheduledLiftFold mask j hs x (List.finRange (walshRepairChecks k)).reverse (fun _ _ => 0)

theorem scheduledLift_run (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    ∃ T S, BoundedTask T S (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (scheduledLift mask j hs x i))) := by
  obtain ⟨_,_,run⟩ := scheduledLiftFold_run mask j hs x (fun _ _ => 0) (List.finRange (walshRepairChecks k)).reverse
  have E : Easy (fun z : Wire => (z,walshPieceProgBank (fun _ : Fin (N mask j) => (0 : Record k)))) :=
    Easy.identity.pair (Easy.const _)
  exact ⟨_,_,((BoundedTask.of_time E).on (fun i => walshPieceProgBank (x i))).compose run⟩

/-- The two actual inverse banks feed the rounded shift lifts in one tape run. -/
theorem scheduledPredictor_liftAll (hs : (sh mask j).level = 1)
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
      let xs (i : I) := scheduledSolvedColumns mask j hs (data i)
      let p := scheduledInverse mask j hs (scheduledInverseBank mask j hs false xs)
      let q := scheduledInverse mask j hs (scheduledInverseBank mask j hs true xs)
      p.code.calls ++ q.code.calls = (scheduledCheckLedger k ++ scheduledCheckLedger k).map (fun _ => (1,0)) ∧
      let lhs := scheduledLift mask j hs (fun i => (p.code.trajectory i).final)
      let rhs := scheduledLift mask j hs (fun i => (q.code.trajectory i).final)
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send ((walshPieceProgBank (lhs i),walshPieceProgBank (rhs i)),
          walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i))) := by
  obtain ⟨num,_,_,fold,calls,run⟩ := scheduledPredictor_inverseAll mask j hs cost fit routes saved
  let u := scheduledChecks mask j hs (scaledBank mask j (slotScale mask j hs) num)
  let v := scheduledChecks mask j hs saved
  let xs (i : I) := scheduledSolvedColumns mask j hs (walshPieceProgBank ((u.code.trajectory i).final),
    walshPieceProgBank ((v.code.trajectory i).final))
  let p := scheduledInverse mask j hs (scheduledInverseBank mask j hs false xs)
  let q := scheduledInverse mask j hs (scheduledInverseBank mask j hs true xs)
  let a (i : I) := (p.code.trajectory i).final
  let b (i : I) := (q.code.trajectory i).final
  obtain ⟨_,_,l⟩ := scheduledLift_run mask j hs a
  obtain ⟨_,_,r⟩ := scheduledLift_run mask j hs b
  have st := (l.left (fun i => send (walshPieceProgBank (b i)))).compose
    (r.right (fun i => send (walshPieceProgBank (scheduledLift mask j hs a i))))
  let w i := walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i)
  let data i := (walshPieceProgBank (a i),walshPieceProgBank (b i))
  let out i := (walshPieceProgBank (scheduledLift mask j hs a i),walshPieceProgBank (scheduledLift mask j hs b i))
  have step := (st.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => send_prod (data i)) (fun i => (send_prod (out i)).symm)).left (fun i => send (w i))
  exact ⟨num,_,_,fold,calls,run.compose (step.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => send_prod (data i,w i)) (fun i => (send_prod (out i,w i)).symm))⟩

#print axioms scheduledPredictor_liftAll
#print axioms scheduledLift_run
#print axioms scheduledLiftFold_run
#print axioms scheduledLiftFold_readback
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

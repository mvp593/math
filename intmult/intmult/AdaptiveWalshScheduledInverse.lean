/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledChecks
import ChartBatch

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix KernelNormalization KernelPass.Plan SynchronizedPair
open scoped Classical
open private predAxes from AdaptiveWalshFreeRectangleExecution
open private scaledBank slotScale numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private sh N State Wire Site M Check site checkSlot_injective convert lanes degree
  convert_calls convert_projected axes axes_plan axes_order_independent from AdaptiveWalshScheduledChecks

set_option maxHeartbeats 150000
set_option maxRecDepth 512
noncomputable section
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

abbrev SolvedColumn := List HermiteFraction × List HermiteFraction

def scheduledSolvedColumns (hs : (sh mask j).level = 1) (data : Wire × Wire) : List SolvedColumn :=
  (List.finRange (M mask j)).flatMap fun a => [false,true].map fun imag =>
    generatedWalshCorrectionFromChecks (scheduledCheckJob mask j hs (site mask j a) imag data)

private def readAt {X : Type} (pad : X) (n : ℕ) (xs : List X) := Iter.pick pad (xs,tally n)
private theorem readAt_easy {X : Type} [Codec X] (pad : X) (n : ℕ) : Easy (readAt pad n) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile pad)

private def zeroFraction : HermiteFraction := ((false, []), [true])

def scheduledSolvedDegree (second imag : Bool) (l : Check (k := k)) (a : Fin (M mask j))
    (xs : List SolvedColumn) : HermiteFraction :=
  let col := readAt ([],[]) (2*a.val + imag.toNat) xs
  readAt zeroFraction l.val (if second then col.2 else col.1)

private theorem solvedDegree_easy (second imag : Bool) (l : Check (k := k)) (a : Fin (M mask j)) :
    Easy (scheduledSolvedDegree mask j second imag l a) := by
  cases second
  · exact ((readAt_easy _ _).compose Easy.fst).compose (readAt_easy _ _)
  · exact ((readAt_easy _ _).compose Easy.snd).compose (readAt_easy _ _)

private theorem readAt_pairs {X : Type} (pad : X) {m : ℕ} (f : Fin m → Bool → X)
    (a : Fin m) (b : Bool) :
    readAt pad (2*a.val+b.toNat) ((List.finRange m).flatMap (fun v => [f v false,f v true])) = f a b := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun i => ?_) a
    · cases b <;> rfl
    · have he : 2*(i.succ : Fin (m+1)).val+b.toNat = (2*i.val+b.toNat)+2 := by
        simp only [Fin.val_succ]; omega
      rw [he]
      simpa [readAt, Iter.pick, tally_length, Function.comp_def, List.drop] using
        ih (fun v => f v.succ) i

/-- Read the requested coefficient of the actual site's actual solve, before rounding. -/
theorem scheduledSolvedDegree_source (hs : (sh mask j).level = 1) (data : Wire × Wire)
    (second imag : Bool) (l : Check (k := k)) (a : Fin (M mask j)) :
    let col := generatedWalshCorrectionFromChecks (scheduledCheckJob mask j hs (site mask j a) imag data)
    scheduledSolvedDegree mask j second imag l a (scheduledSolvedColumns mask j hs data) =
      readAt zeroFraction l.val (if second then col.2 else col.1) := by
  let f (a : Fin (M mask j)) (b : Bool) := generatedWalshCorrectionFromChecks
    (scheduledCheckJob mask j hs (site mask j a) b data)
  have h := readAt_pairs ([],[]) f a imag
  change _ = readAt zeroFraction l.val (if second then (f a imag).2 else (f a imag).1)
  unfold scheduledSolvedDegree scheduledSolvedColumns
  change readAt zeroFraction l.val (if second then
      (readAt ([],[]) (2*a.val+imag.toNat) ((List.finRange (M mask j)).flatMap fun a => [f a false,f a true])).2
      else (readAt ([],[]) (2*a.val+imag.toNat) ((List.finRange (M mask j)).flatMap fun a => [f a false,f a true])).1) = _
  rw [h]

private def encodeAt (k : ℕ) (q : HermiteFraction × HermiteFraction) : WalshPackedMulAddInput :=
  (q.1, Dusk.mark (Grid.wrapMap (componentBits k) ⟨2^fractionBits k,0⟩),
    Dusk.mark (Grid.wrapMap (componentBits k) ⟨0,0⟩))

private def encodeAtImag (k : ℕ) (q : HermiteFraction × HermiteFraction) : WalshPackedMulAddInput :=
  (q.2, Dusk.mark (Grid.wrapMap (componentBits k) ⟨0,2^fractionBits k⟩),
    Dusk.mark (Grid.wrapMap (componentBits k) ⟨0,0⟩))

private def rawEncode (p : WalshPackedMulAddInput × WalshPackedMulAddInput) : Dusk.Pair :=
  ((walshPackedMulAdd p.1).1,(walshPackedMulAdd p.2).2)

private abbrev Enc := WalshPackedMulAddInput × WalshPackedMulAddInput

private theorem rawEncode_run : ∃ (t s : Enc → ℕ), BoundedTask t s send (fun p => send (rawEncode p)) := by
  have r := (walshPackedMulAdd_bounded.on (fun p : Enc => p.1)).left (fun p => send p.2)
  have i := (walshPackedMulAdd_bounded.on (fun p : Enc => p.2)).right (fun p => send (walshPackedMulAdd p.1))
  have E : Easy (fun p : Dusk.Pair × Dusk.Pair => (p.1.1,p.2.2)) := by fun_prop
  exact ⟨_,_,(r.compose i).compose ((BoundedTask.of_time E).on
    (fun p : Enc => (walshPackedMulAdd p.1,walshPackedMulAdd p.2)))⟩

/-- Gather the two components at each physical degree role; fill unused roles with zero. -/
def scheduledInverseInput (hs : (sh mask j).level = 1) (second : Bool)
    (n : Fin (N mask j)) (xs : List SolvedColumn) : Enc :=
  let q := if h : ∃ p : Check (k := k) × Fin (M mask j), scheduledCheckSlot mask j hs p.1 (site mask j p.2) = n then
      let p := Classical.choose h
      (scheduledSolvedDegree mask j second false p.1 p.2 xs, scheduledSolvedDegree mask j second true p.1 p.2 xs)
    else (zeroFraction,zeroFraction)
  (encodeAt k q, encodeAtImag k q)

private theorem inverseInput_easy (hs : (sh mask j).level = 1) (second : Bool) (n : Fin (N mask j)) :
    Easy (scheduledInverseInput mask j hs second n) := by
  unfold scheduledInverseInput encodeAt encodeAtImag
  split
  · exact ((solvedDegree_easy mask j ..).pair (Easy.const _)).pair
      ((solvedDegree_easy mask j ..).pair (Easy.const _))
  · exact Easy.const _

private def unitR (k : ℕ) : Record k := Grid.wrapMap _ ⟨2^fractionBits k,0⟩
private def unitI (k : ℕ) : Record k := Grid.wrapMap _ ⟨0,2^fractionBits k⟩
private def zeroR (k : ℕ) : Record k := Grid.wrapMap _ ⟨0,0⟩

private def encodeRecord (k : ℕ) (q : HermiteFraction × HermiteFraction) : Record k :=
  ⟨(walshGrainMulAdd q.1 (unitR k) (zeroR k)).re,
   (walshGrainMulAdd q.2 (unitI k) (zeroR k)).im⟩

private theorem rawEncode_mark (q : HermiteFraction × HermiteFraction) :
    rawEncode (encodeAt k q,encodeAtImag k q) = Dusk.mark (encodeRecord k q) := by
  unfold rawEncode encodeAt encodeAtImag
  rw [walshGrainMulAdd_mark, walshGrainMulAdd_mark]
  rfl

private def degreePair (hs : (sh mask j).level = 1) (second : Bool)
    (n : Fin (N mask j)) (xs : List SolvedColumn) : HermiteFraction × HermiteFraction :=
    if h : ∃ p : Check (k := k) × Fin (M mask j), scheduledCheckSlot mask j hs p.1 (site mask j p.2) = n then
      let p := Classical.choose h
      (scheduledSolvedDegree mask j second false p.1 p.2 xs, scheduledSolvedDegree mask j second true p.1 p.2 xs)
    else (zeroFraction,zeroFraction)

def scheduledInverseBank (hs : (sh mask j).level = 1) (second : Bool) (xs : I → List SolvedColumn) : State (I := I) mask j :=
  fun i n => encodeRecord k (degreePair mask j hs second n (xs i))

private theorem degreePair_at (hs : (sh mask j).level = 1) (second : Bool)
    (xs : List SolvedColumn) (l : Check (k := k)) (a : Fin (M mask j)) :
    degreePair mask j hs second (scheduledCheckSlot mask j hs l (site mask j a)) xs =
      (scheduledSolvedDegree mask j second false l a xs, scheduledSolvedDegree mask j second true l a xs) := by
  let f (p : Check (k := k) × Fin (M mask j)) := scheduledCheckSlot mask j hs p.1 (site mask j p.2)
  have h : ∃ p, f p = f (l,a) := ⟨(l,a),rfl⟩
  have he : Classical.choose h = (l,a) := checkSlot_injective mask j hs (Classical.choose_spec h)
  unfold degreePair
  rw [dite_eq_left h, he]

theorem scheduledInverseBank_readback (hs : (sh mask j).level = 1) (second : Bool)
    (xs : I → List SolvedColumn) (i : I) (l : Check (k := k)) (a : Fin (M mask j)) :
    scheduledInverseBank mask j hs second xs i (scheduledCheckSlot mask j hs l (site mask j a)) =
    encodeRecord k
      (scheduledSolvedDegree mask j second false l a (xs i), scheduledSolvedDegree mask j second true l a (xs i)) := by
  unfold scheduledInverseBank
  rw [degreePair_at]

private theorem inverseBank_run (hs : (sh mask j).level = 1) (second : Bool) (xs : I → List SolvedColumn) :
    ∃ T S, BoundedTask T S (fun i => send (xs i)) (fun i => send (walshPieceProgBank (scheduledInverseBank mask j hs second xs i))) := by
  let rows (i : I) := List.ofFn fun n => scheduledInverseInput mask j hs second n (xs i)
  have prep := (BoundedTask.of_time (Toom.easy_ofFn _ (inverseInput_easy mask j hs second))).on xs
  obtain ⟨t,s,encode⟩ := rawEncode_run
  let W (i : I) := (rows i).foldr (fun p acc => s p + acc) 0
  have bound (i : I) (r : Enc) (h : r ∈ rows i) : s r ≤ W i := by
    unfold W
    generalize rows i = l at h ⊢
    induction l with
    | nil => simp at h
    | cons p ps ih =>
      rcases List.mem_cons.mp h with h | h
      · subst p; simp
      · exact (ih h).trans (Nat.le_add_left ..)
  have run := boundedRowMap rows rawEncode t s W (encode.on
      (fun p : (i : I) × Fin (rows i).length => (rows p.1)[p.2.val])) bound
  refine ⟨_,_, (prep.compose run).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  apply congrArg send
  simp only [rows, walshPieceProgBank, List.map_ofFn, Function.comp_def, scheduledInverseBank]
  apply congrArg List.ofFn
  funext n
  exact rawEncode_mark (degreePair mask j hs second n (xs i))  

/-- Same normalized children as the forward conversion, in chronological axis order.
The level-one normalized Walsh matrix is self-inverse, so no extra scale is applied. -/
def scheduledInverse (hs : (sh mask j).level = 1) (x : State (I := I) mask j) : Pass 1 x :=
  convert mask j hs (lanes k) x

theorem scheduledInverse_calls (hs : (sh mask j).level = 1) (x : State (I := I) mask j) :
    (scheduledInverse mask j hs x).code.calls = (scheduledCheckLedger k).map (fun _ => (1,0)) :=
  convert_calls mask j hs _ _

theorem scheduledInverse_action (hs : (sh mask j).level = 1) (x : State (I := I) mask j)
    (i : I) (v : Vector (N mask j)) (a : (Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff))
    (w : WalshFilmLabel k) (l : Check (k := k)) :
    let p := fun z => scheduledCheckSlot mask j hs l (a,w,z)
    (scheduledInverse mask j hs x).action i v ∘ p =
      complexPlan _ (fullConversion (List.finRange (A k))) *ᵥ (v ∘ p) := by
  intro p
  have h := convert_projected mask j hs (lanes k) (Finset.nodup_toList _) x i v a (w,l)
  have hm : (w,l) ∈ lanes k := by simp [lanes]
  dsimp only at h
  rw [ite_eq_left hm, axes_plan, axes_order_independent] at h
  exact h

/-- The ideal single-row kernel of each inverse pass is the normalized
Walsh matrix, not an unnormalized character sum. -/
theorem scheduledInverse_matrix (A h : ℕ) :
    complexPlan h (fullConversion (List.finRange A)) = (walshMatrix A h).map (Rat.castHom ℂ) := by
  unfold complexPlan
  rw [fullConversion_correct A h]
  congr 1

theorem scheduledInverse_involutive (A h : ℕ) :
    complexPlan h (fullConversion (List.finRange A)) * complexPlan h (fullConversion (List.finRange A)) = 1 := by
  let e := Rat.castHom ℂ
  rw [scheduledInverse_matrix, ← Matrix.map_mul (f := e), walshMatrix_mul_self, Matrix.map_one] <;> simp [e]

/-- Append both physical inverse passes to the actual whole-bank solve. The
first inverse output is parked while the second is scattered and converted. -/
theorem scheduledPredictor_inverseAll (hs : (sh mask j).level = 1)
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
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send ((walshPieceProgBank ((p.code.trajectory i).final),
          walshPieceProgBank ((q.code.trajectory i).final)),walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i))) := by
  obtain ⟨num,_,_,fold,solve⟩ := scheduledPredictor_solveAll mask j hs cost fit routes saved
  let u := scheduledChecks mask j hs (scaledBank mask j (slotScale mask j hs) num)
  let v := scheduledChecks mask j hs saved
  let data (i : I) := (walshPieceProgBank ((u.code.trajectory i).final),
    walshPieceProgBank ((v.code.trajectory i).final))
  let xs (i : I) := scheduledSolvedColumns mask j hs (data i)
  let p := scheduledInverse mask j hs (scheduledInverseBank mask j hs false xs)
  let q := scheduledInverse mask j hs (scheduledInverseBank mask j hs true xs)
  obtain ⟨_,_,a⟩ := inverseBank_run mask j hs false xs
  obtain ⟨_,_,b⟩ := inverseBank_run mask j hs true xs
  have ap : BoundedTask p.ticks p.room _ (fun i => send (walshPieceProgBank (p.out i))) := ⟨_,p.code.runs⟩
  have bq : BoundedTask q.ticks q.room _ (fun i => send (walshPieceProgBank (q.out i))) := ⟨_,q.code.runs⟩
  have D : Easy (fun z : List SolvedColumn => (z,z)) := Easy.identity.pair Easy.identity
  have dup := ((BoundedTask.of_time D).on xs).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i => send_prod (xs i,xs i))
  have run := (dup.compose ((a.compose ap).left (fun i => send (xs i)))).compose
    ((b.compose bq).right (fun i => send (walshPieceProgBank (p.out i))))
  let w i := walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i)
  let out i := (walshPieceProgBank (p.out i),walshPieceProgBank (q.out i))
  have preserved := (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => (send_prod (out i)).symm)).left (fun i => send (w i))
  refine ⟨num,_,_,fold, by simp only [scheduledInverse_calls,List.map_append],
    solve.compose (preserved.conform (fun _ => rfl) (fun _ => rfl) (fun i => send_prod (xs i,w i)) ?_)⟩
  intro i
  simp only [WalshOpenPiece.trajectory_final]
  exact (send_prod (out i,w i)).symm

#print axioms scheduledSolvedDegree_source
#print axioms scheduledInverseBank_readback
#print axioms scheduledInverse_involutive
#print axioms scheduledInverse_action
#print axioms scheduledInverse_calls
#print axioms scheduledPredictor_inverseAll
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

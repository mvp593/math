/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshWeightedSingleDegree
import AdaptiveWalshLocalCheckSolve

namespace AdaptiveTape
set_option maxHeartbeats 1500000
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode FixedPoint KernelPass TapeDeck
open private packedBank from AdaptiveWalshMomentSweep
open private asRecord from AdaptiveWalshMomentPacket

private abbrev Columns := List Dusk.Pair × List Dusk.Pair

private def pushMarks (p : (Dusk.Pair × Dusk.Pair) × Columns) : Columns :=
  (p.1.1 :: p.2.1, p.1.2 :: p.2.2)

private theorem pushMarks_easy : Easy pushMarks := by
  have c : Easy (fun p : Dusk.Pair × List Dusk.Pair => p.1 :: p.2) := Easy.cons
  have l : Easy (fun p : (Dusk.Pair × Dusk.Pair) × Columns => (p.1.1,p.2.1)) := by fun_prop
  have r : Easy (fun p : (Dusk.Pair × Dusk.Pair) × Columns => (p.1.2,p.2.2)) := by fun_prop
  exact (l.compose c).pair (r.compose c)

private def accumulate {D : Type*} (mark : D → Dusk.Pair × Dusk.Pair)
    (ds : List D) (acc : Columns) : Columns :=
  (((ds.map fun d => (mark d).1).reverse ++ acc.1),
   ((ds.map fun d => (mark d).2).reverse ++ acc.2))

private theorem accumulate_cons {D : Type*} (mark : D → Dusk.Pair × Dusk.Pair)
    (d : D) (ds : List D) (acc : Columns) :
    accumulate mark (d :: ds) acc = accumulate mark ds (pushMarks (mark d,acc)) := by
  simp [accumulate, pushMarks, List.append_assoc]

/-- Compile a static ordered schedule. Every cell reuses the same immutable
input; its live output is only a pair of local marks. The prefix is carried
on tape, not duplicated into a forest of degree jobs. -/
private theorem replay {I D A : Type*} [Codec A]
    (src : I → A) (mark : I → D → Dusk.Pair × Dusk.Pair)
    (t p : D → I × Columns → ℕ)
    (cell : ∀ d, BoundedTask (t d) (p d) (fun q => send (src q.1,q.2))
      (fun q => send (src q.1,pushMarks (mark q.1 d,q.2))))
    (ds : List D) :
    BoundedTask
      (fun q : I × Columns => size (src q.1,accumulate (mark q.1) ds q.2) +
        ((ds.scanl (fun c d => pushMarks (mark q.1 d,c)) q.2).zip ds).foldl
          (fun b cd => b + t cd.2 (q.1,cd.1)) 0)
      (fun q : I × Columns => max (2 * size (src q.1,accumulate (mark q.1) ds q.2))
        (((ds.scanl (fun c d => pushMarks (mark q.1 d,c)) q.2).zip ds).foldl
          (fun b cd => max b (p cd.2 (q.1,cd.1))) 0))
      (fun q => send (src q.1,q.2))
      (fun q => send (src q.1,accumulate (mark q.1) ds q.2)) := by
  have sum (xs : List (Columns × D)) (q : I) (b : ℕ) :
      xs.foldl (fun b cd => b + t cd.2 (q,cd.1)) b =
        b + xs.foldl (fun b cd => b + t cd.2 (q,cd.1)) 0 := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (0 + _)]; omega
  have peak (xs : List (Columns × D)) (q : I) (b : ℕ) :
      xs.foldl (fun b cd => max b (p cd.2 (q,cd.1))) b =
        max b (xs.foldl (fun b cd => max b (p cd.2 (q,cd.1))) 0) := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (max 0 _)]; simp [max_assoc]
  induction ds with
  | nil =>
    refine ((BoundedTask.of_time (Easy.identity : Easy (fun p : A × Columns => p))).on
      (fun q : I × Columns => (src q.1,q.2))).conform (fun q => by simp [accumulate])
      (fun q => by simp [accumulate, two_mul, Tree.count, size]) (fun _ => rfl) (fun q => by simp [accumulate])
  | cons d ds ih =>
    let next (q : I × Columns) := (q.1,pushMarks (mark q.1 d,q.2))
    refine ((cell d).compose (ih.on next)).conform ?_ ?_ (fun _ => rfl) ?_
    · intro q
      simp only [List.scanl_cons, List.zip_cons_cons, List.foldl_cons, Nat.zero_add,
        next]
      rw [accumulate_cons, sum _ _ (t d q)]
      omega
    · intro q
      simp only [List.scanl_cons, List.zip_cons_cons, List.foldl_cons, Nat.zero_le,
        max_eq_right, next]
      rw [accumulate_cons, peak _ _ (p d q)]
      ac_rfl
    · intro q
      rw [accumulate_cons]

/-- Stage one job at a time from the immutable source. Time pays for staging
and for an actual call on every degree. Peak accounts for the parked source
and current prefix alongside each staged job and the call's own peak. -/
private theorem replayCell {I A B : Type*} [Codec A] [Codec B]
    (src : I → A) (stage : A → B) (prep : Easy stage)
    (mark : I → Dusk.Pair × Dusk.Pair) (t p : I → ℕ)
    (call : BoundedTask t p (fun i => send (stage (src i))) (fun i => send (mark i))) :
    let input (q : I × Columns) := (src q.1,q.2)
    let collect (q : I × Columns) := (mark q.1,input q)
    BoundedTask (fun q => size (input q) + t q.1 + size (collect q))
      (fun q => max (max (2 * size (input q)) (p q.1 + size (input q))) (2 * size (collect q)))
      (fun q => send (src q.1,q.2))
      (fun q => send (src q.1,pushMarks (mark q.1,q.2))) := by
  intro input collect
  have dup : Easy (fun z : A × Columns => (stage z.1,z)) :=
    (Easy.fst.compose prep).pair Easy.identity
  let close (z : (Dusk.Pair × Dusk.Pair) × (A × Columns)) : A × Columns :=
    (z.2.1, pushMarks (z.1,z.2.2))
  have gather : Easy (fun z : (Dusk.Pair × Dusk.Pair) × (A × Columns) => (z.1,z.2.2)) := by
    fun_prop
  have park : Easy (fun z : (Dusk.Pair × Dusk.Pair) × (A × Columns) => z.2.1) := by
    fun_prop
  have done : Easy close := park.pair (gather.compose pushMarks_easy)
  have run := (((BoundedTask.of_time dup).on input).compose
    ((call.on Prod.fst).left (fun q => send (input q)))).compose
    ((BoundedTask.of_time done).on collect)
  exact run.conform (fun _ => rfl) (fun _ => by simp only [two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve

/-- The immutable source contains the two layouts of the original shift slab,
plus one terminal control block. It contains no converted rows. -/
def walshTerminalReplaySource {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s) (n : ℕ) :=
  let axes := List.finRange (a+1)
  let N := walshTerminalCommonSpan (W := W) s axes
  let b := N * (n / N)
  (walshWeightedSlabColumns width x b N, packedBank (walshPlainSlabSamples width x b N),
    walshTerminalBlockControls (W := W) s axes N, tally N, tally (n-b))

private abbrev ReplaySource := List WalshMomentSlice × List WalshMomentSlice ×
  List WalshTerminalGeometry × Tally × Tally

private def stagePair (k d : ℕ) (z : ReplaySource) :=
  ((((z.1,tally d),z.2.2.1),z.2.2.2.2),
   ((((z.2.2.2.1,tally (componentBits k+1)),
       ((tally k,tally d),z.2.1)),z.2.2.1),z.2.2.2.2))

private theorem stagePair_easy (k d : ℕ) : Easy (stagePair k d) := by
  unfold stagePair
  fun_prop (disch := exact Easy.const _)

private theorem mark_asRecord {s : Shape} {k : ℕ} (width : s.w = componentBits k)
    (g : Dusk.Grain s.w) : Dusk.mark (asRecord width g) = Dusk.mark g := by
  cases s
  cases width
  rfl

/-- At one requested address, in increasing degree order run the actual
selected terminal pair and retain only its two marks in the local columns.
The static degree schedule is specialized to `k`; address and original slab
contents may vary with the task index. No bank of staged jobs is serialized.
`prefixes` is a cost-accounting index, not tape data. The sum charges every
selected-pair recomputation with staging and collection, whereas the maximum
charges just one staged call together with the parked source and prefix. -/
theorem walshTerminalDegreeReplaySolve {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ i, (s i).level = 1) (width : ∀ i, (s i).w = componentBits k)
    (x : ∀ i, Fin (walshShiftCount k) → Data (s i))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ i, W^(s i).level ∣ (s i).pref)
    (hsrc : ∀ i j, ‖nodeValues (a+1) (fractionBits k) (s i) (x i j)‖ ≤ (2:ℝ)^(17*k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (n : ∀ i, Fin (laneCount a W (s i))) (part : Bool) :
    let axes := List.finRange (a+1)
    let weighted (i : I) (d : Fin (walshRepairChecks k)) :=
      walshPairedRowField a W (s i) (width i) (x i) sign (walshScaledScale k d.val) d.val
    let plain (i : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i)
    (∀ i d, walshTerminalBlockGood hw parent (s i) (weighted i d) axes) →
    (∀ i d, walshTerminalBlockGood hw parent (s i) (plain i d) axes) →
    let key : ℕ × Word := (k,List.ofFn fun j => sign j == 1)
    let hdr := (generatedWalshRepairHeader key,walshCheckCounters k)
    let src (i : I) := walshTerminalReplaySource (a := a) (W := W) (width i) (x i) (n i).val
    let mark (i : I) (d : Fin (walshRepairChecks k)) :=
      (Dusk.mark (Reached.applyAxes hw parent (s i) axes (weighted i d) (n i).val),
       Dusk.mark (Reached.applyAxes hw parent (s i) axes (plain i d) (n i).val))
    let ds := List.finRange (walshRepairChecks k)
    let empty : Columns := ([],[])
    let acc (i : I) := accumulate (mark i) ds empty
    let prefixes (i : I) := (ds.scanl (fun c d => pushMarks (mark i d,c)) empty).zip ds
    let cols (i : I) : Columns := ((acc i).1.reverse,(acc i).2.reverse)
    let solveInput (i : I) := (generatedWalshRepairHeader key,(walshCheckCounters k, cols i))
    ∃ t p : Fin (walshRepairChecks k) → I → ℕ, ∃ C e : ℕ,
    let parked (i : I) (c : Columns) := (src i,c)
    let collecting (i : I) (d : Fin (walshRepairChecks k)) (c : Columns) := (mark i d,parked i c)
    let T (i : I) (cd : Columns × Fin (walshRepairChecks k)) :=
      size (parked i cd.1) + t cd.2 i + size (collecting i cd.2 cd.1)
    let P (i : I) (cd : Columns × Fin (walshRepairChecks k)) :=
      max (max (2 * size (parked i cd.1)) (p cd.2 i + size (parked i cd.1)))
        (2 * size (collecting i cd.2 cd.1))
    let S (i : I) := C * (walshRepairRowsScale key + size (solveInput i).2 + 1)^e
    (∀ d, BoundedTask (t d) (p d) (fun i => send (stagePair k d.val (src i)))
      (fun i => send (mark i d))) ∧
    BoundedTask
      (fun i => size (src i,hdr) +
        (size (src i,acc i) + (prefixes i).foldl (fun b cd => b + T i cd) 0) +
        (size ((src i,acc i),hdr) + S i))
      (fun i => max (max (2 * size (src i,hdr))
        (max (2 * size (src i,acc i)) ((prefixes i).foldl (fun b cd => max b (P i cd)) 0) + size hdr))
        (max (2 * size ((src i,acc i),hdr)) (size (solveInput i) + S i)))
      (fun i => send (src i,hdr))
      (fun i => send (walshInverseSolverOutput part hw parent (width i) (x i) sign (n i).val)) := by
  intro axes weighted plain goodW goodP key hdr src mark ds empty acc prefixes cols solveInput
  have step (d : Fin (walshRepairChecks k)) : ∃ t p : I → ℕ,
      BoundedTask t p (fun i => send (stagePair k d.val (src i))) (fun i => send (mark i d)) := by
    obtain ⟨t,p,run⟩ := walshSelectedTerminalPair hw parent s hone width x sign hlog hd hsrc hcrit
      (fun _ => d) (fun i => (n i).val) (fun i => (n i).isLt)
      (fun i => goodW i d) (fun i => goodP i d)
    exact ⟨t,p,run⟩
  choose t p selected using step
  obtain ⟨C,e,solve⟩ := walshLocalCheckSolve_bounded part
  refine ⟨t,p,C,e,?_⟩
  intro parked collecting T P S
  refine ⟨selected,?_⟩
  have cell (d : Fin (walshRepairChecks k)) :=
    replayCell src (stagePair k d.val) (stagePair_easy k d.val) (fun i => mark i d) (t d) (p d) (selected d)
  have scan := ((replay src mark (fun d q => T q.1 (q.2,d)) (fun d q => P q.1 (q.2,d))
    cell ds).on (fun i => (i,empty))).left (fun _ => send hdr)
  let init (z : ReplaySource × (PackedRepairHeader × WalshCheckCounters)) := ((z.1,empty),z.2)
  have start : Easy init := by unfold init empty; fun_prop (disch := exact Easy.const _)
  let finish (z : (ReplaySource × Columns) × (PackedRepairHeader × WalshCheckCounters)) :=
    (z.2.1,(z.2.2,(z.1.2.1.reverse,z.1.2.2.reverse)))
  have lw : Easy (fun z : (ReplaySource × Columns) × (PackedRepairHeader × WalshCheckCounters) => z.1.2.1) := by fun_prop
  have lp : Easy (fun z : (ReplaySource × Columns) × (PackedRepairHeader × WalshCheckCounters) => z.1.2.2) := by fun_prop
  have rearrange : Easy finish := by
    unfold finish
    exact (by fun_prop : Easy (fun z : (ReplaySource × Columns) ×
      (PackedRepairHeader × WalshCheckCounters) => z.2.1)).pair
      ((by fun_prop : Easy (fun z : (ReplaySource × Columns) ×
        (PackedRepairHeader × WalshCheckCounters) => z.2.2)).pair
        ((lw.compose Easy.reverse).pair (lp.compose Easy.reverse)))
  let job (i : I) := (key,(walshCheckCounters k, cols i))
  have run := (((BoundedTask.of_time start).on (fun i => (src i,hdr))).compose scan).compose
    (((BoundedTask.of_time rearrange).on (fun i => ((src i,acc i),hdr))).compose (solve.on job))
  refine run.conform (fun _ => rfl) (fun _ => by simp only [two_mul]; rfl) (fun _ => rfl) ?_
  intro i
  apply congrArg send
  have exactCols : cols i =
      (walshLocalMarkColumn (width i) (fun d => Reached.applyAxes hw parent (s i) axes (weighted i d)) (n i),
       walshLocalMarkColumn (width i) (perDegreeConvertedRow hw (parent := parent) (width i) (x i)) (n i)) := by
    simp only [cols, acc, accumulate, empty, List.append_nil, List.reverse_reverse, ds,
      List.finRange, List.map_ofFn, Function.comp_def, walshLocalMarkColumn, mark_asRecord]
    rfl
  have pos : 0 < (s i).level := by rw [hone i]; decide
  unfold job
  rw [exactCols]
  exact walshLocalCheckSolve_eq_inverseSolverOutput part pos hw parent (width i) (x i) sign (n i)

#print axioms walshTerminalDegreeReplaySolve
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

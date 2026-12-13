/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshDegreeReplaySolve
import AdaptiveWalshTerminalStream
import ChartBatch

namespace AdaptiveTape
set_option maxHeartbeats 1500000
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode FixedPoint KernelPass TapeDeck
open private packedBank from AdaptiveWalshMomentSweep
open private asRecord from AdaptiveWalshMomentPacket
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve

private abbrev Marks := List Dusk.Pair
private abbrev Col := Marks × Marks
private abbrev Answers := List HermiteFraction × List HermiteFraction
private abbrev Header := PackedRepairHeader × WalshCheckCounters
private abbrev Source := List WalshMomentSlice × List WalshMomentSlice ×
  List WalshTerminalGeometry × Tally

/-- A schedule is static, but the tape state is not. Sequential composition
charges the sum of step times and the maximum (not sum) of their peaks. -/
def walshReplaySchedule {D I A : Type*} (step : I → D → A → A)
    (time peak : I → D → A → ℕ) (i : I) (st : A) : List D → A × ℕ × ℕ
  | [] => (st,0,0)
  | d :: ds =>
    let r := walshReplaySchedule step time peak i (step i d st) ds
    (r.1,time i d st + r.2.1,max (peak i d st) r.2.2)

private theorem schedule_state {D I A : Type*} (step : I → D → A → A)
    (time peak : I → D → A → ℕ) (i : I) (st : A) (ds : List D) :
    (walshReplaySchedule step time peak i st ds).1 = ds.foldl (fun c d => step i d c) st := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih => exact ih _

private def stage (k d : ℕ) (z : Source) :=
  (((z.1,tally d),z.2.2.1),
    (((z.2.2.2,tally (componentBits k+1)),((tally k,tally d),z.2.1)),z.2.2.1))

private theorem stage_easy (k d : ℕ) : Easy (stage k d) := by
  unfold stage
  fun_prop (disch := exact Easy.const _)

private def subslab (off len : ℕ) (xs : Marks) : Marks :=
  (cutLists (tally len,(cutLists (tally off,xs)).2)).1

private theorem subslab_easy (off len : ℕ) : Easy (subslab off len) := by
  have h : Easy (fun xs : Marks => (tally off,xs)) := (Easy.const _).pair Easy.identity
  exact (((Easy.const (tally len)).pair (easy_cut h).sndCompose).compose
    (easy_cut Easy.identity)).fstCompose

private theorem subslab_bank {s : Shape} (y : Data s) (b N off len : ℕ)
    (h : off+len ≤ N) :
    subslab off len (walshTerminalBlockBank y b N) =
      List.ofFn (fun j : Fin len => Dusk.mark (y (b+off+j.val))) := by
  simp only [subslab, cutLists, tally_length, walshTerminalBlockBank]
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show len ≤ N-off by omega)]
  · intro j hj hj'
    simp [Nat.add_comm, Nat.add_left_comm]

private def blankMark : Dusk.Pair := ([],[])
private def blankCol : Col := ([],[])

private theorem zipFair_ofFn {A B : Type} [Codec A] [Codec B] (a : A) (b : B)
    {n : ℕ} (f : Fin n → A) (g : Fin n → B) :
    zipFair a b (List.ofFn f,List.ofFn g) = List.ofFn (fun j => (f j,g j)) := by
  have h : (List.ofFn f).length = (List.ofFn g).length := by simp
  simp only [zipFair, cutLists, ruler_length, zipSafe, List.zip_append h]
  rw [← show ((List.ofFn f).zip (List.ofFn g)).length = (List.ofFn f).length by simp [h],
    List.take_append_length]
  apply List.ext_getElem <;> simp

private def zipRow (z : Col) := zipFair blankMark blankMark z
private def pushCol (z : (Dusk.Pair × Dusk.Pair) × Col) : Col :=
  (z.1.1 :: z.2.1,z.1.2 :: z.2.2)

private theorem pushCol_easy : Easy pushCol := by
  exact ((by fun_prop : Easy (fun z : (Dusk.Pair × Dusk.Pair) × Col => (z.1.1,z.2.1))).compose
    Easy.cons).pair ((by fun_prop : Easy (fun z : (Dusk.Pair × Dusk.Pair) × Col =>
      (z.1.2,z.2.2))).compose Easy.cons)

private def collect (off len : ℕ) (z : Col × List Col) : List Col :=
  (zipFair (blankMark,blankMark) blankCol
    (zipRow (subslab off len z.1.1,subslab off len z.1.2),z.2)).map pushCol

private theorem collect_easy (off len : ℕ) : Easy (collect off len) := by
  have zip : Easy zipRow := easy_zip _ _
  have w : Easy (fun z : Col × List Col => z.1.1) := by fun_prop
  have p : Easy (fun z : Col × List Col => z.1.2) := by fun_prop
  unfold collect
  exact ((((w.compose (subslab_easy off len)).pair (p.compose (subslab_easy off len))).compose
    zip).pair Easy.snd).compose ((easy_zip _ _).compose pushCol_easy.mapping)

private theorem collect_bank {s : Shape} (y z : Data s) (b N off len : ℕ)
    (h : off+len ≤ N) (c : Fin len → Col) :
    collect off len ((walshTerminalBlockBank y b N,walshTerminalBlockBank z b N),List.ofFn c) =
      List.ofFn (fun j => pushCol ((Dusk.mark (y (b+off+j.val)),Dusk.mark (z (b+off+j.val))),c j)) := by
  simp only [collect, zipRow, subslab_bank _ _ _ _ _ h, zipFair_ofFn, List.map_ofFn,
    Function.comp_def]

private def reverseCol (z : Col) : Col := (z.1.reverse,z.2.reverse)
private theorem reverseCol_easy : Easy reverseCol :=
  (Easy.fst.compose Easy.reverse).pair (Easy.snd.compose Easy.reverse)

private def solverPrep (z : Header × Col) := (z.1.1,(z.1.2,reverseCol z.2))
private theorem solverPrep_easy : Easy solverPrep := by
  exact (by fun_prop : Easy (fun z : Header × Col => z.1.1)).pair
    ((by fun_prop : Easy (fun z : Header × Col => z.1.2)).pair (Easy.snd.compose reverseCol_easy))

private theorem runDegree {I : Type} (src : I → Source) (bank : I → Col)
    (k d off len : ℕ) (t p : I → ℕ)
    (call : BoundedTask t p (fun i => send (stage k d (src i))) (fun i => send (bank i))) :
    let z (q : I × List Col) := (src q.1,q.2)
    let join (q : I × List Col) := (bank q.1,z q)
    BoundedTask (fun q => size (z q) + t q.1 + size (join q))
      (fun q => max (max (2 * size (z q)) (p q.1 + size (z q))) (2 * size (join q)))
      (fun q => send (z q)) (fun q => send (src q.1,collect off len (bank q.1,q.2))) := by
  intro z join
  have st : Easy (fun q : Source × List Col => (stage k d q.1,q)) :=
    (Easy.fst.compose (stage_easy k d)).pair Easy.identity
  have park : Easy (fun q : Col × (Source × List Col) => q.2.1) := by fun_prop
  have cols : Easy (fun q : Col × (Source × List Col) => (q.1,q.2.2)) := by fun_prop
  have close := park.pair (cols.compose (collect_easy off len))
  exact ((((BoundedTask.of_time st).on z).compose
    ((call.on Prod.fst).left (fun q => send (z q)))).compose
    ((BoundedTask.of_time close).on join)).conform
      (fun _ => rfl) (fun _ => by simp only [two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

/-- The two original layouts, terminal controls and span. No address field
and no converted rows are serialized in the reusable source. -/
def walshBlockReplaySource {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s) (n : ℕ) : Source :=
  let z := walshTerminalReplaySource (a := a) (W := W) width x n
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1)

/-- Two full converted rows, produced once for this degree. The common
block address is used only to describe the immutable input, not to pick a cell. -/
private theorem pairBank {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ i, (s i).level = 1) (width : ∀ i, (s i).w = componentBits k)
    (x : ∀ i, Fin (walshShiftCount k) → Data (s i))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ i, W^(s i).level ∣ (s i).pref)
    (hsrc : ∀ i j, ‖nodeValues (a+1) (fractionBits k) (s i) (x i j)‖ ≤ (2:ℝ)^(17*k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (n : ∀ i, Fin (laneCount a W (s i))) (d : Fin (walshRepairChecks k)) :
    let axes := List.finRange (a+1)
    let Wrow (i : I) := walshPairedRowField a W (s i) (width i) (x i) sign (walshScaledScale k d.val) d.val
    let Prow (i : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i) d
    (∀ i, walshTerminalBlockGood hw parent (s i) (Wrow i) axes) →
    (∀ i, walshTerminalBlockGood hw parent (s i) (Prow i) axes) →
    let src (i : I) := walshBlockReplaySource (a := a) (W := W) (width i) (x i) (n i).val
    let N (i : I) := walshTerminalCommonSpan (W := W) (s i) axes
    let b (i : I) := N i * ((n i).val / N i)
    ∃ t p : I → ℕ, BoundedTask t p (fun i => send (stage k d.val (src i)))
      (fun i => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s i) axes (Wrow i)) (b i) (N i),
        walshTerminalBlockBank (Reached.applyAxes hw parent (s i) axes (Prow i)) (b i) (N i))) := by
  intro axes Wrow Prow goodW goodP src N b
  obtain ⟨_,_,w⟩ := walshWeightedSelectedTerminalBlock hw parent s hone width x sign hlog hd hsrc
    (fun _ => d) (fun i => (n i).val) (fun i => (n i).isLt) goodW
  obtain ⟨_,_,_,_,_,_,_,p⟩ := walshPlainSelectedTerminalBlock hw parent s hone width x hcrit
    (fun _ => d) (fun i => (n i).val) (fun i => (n i).isLt) goodP
  exact ⟨_,_,(w.left (fun i => send (stage k d.val (src i)).2)).compose
    (p.right (fun i => send (walshTerminalBlockBank
      (Reached.applyAxes hw parent (s i) axes (Wrow i)) (b i) (N i))))⟩

private def solverInput (key : ℕ × Word) (c : Col) :=
  (generatedWalshRepairHeader key,(walshCheckCounters key.1,reverseCol c))

private def solveCol (part : Bool) (key : ℕ × Word) (c : Col) : Answers :=
  walshLocalCheckSolve part (key,(walshCheckCounters key.1,reverseCol c))

private theorem solverInput_easy (key : ℕ × Word) : Easy (solverInput key) :=
  ((Easy.const (generatedWalshRepairHeader key,walshCheckCounters key.1)).pair Easy.identity).compose
    solverPrep_easy

private theorem fold_max_ge (xs : List ℕ) (b : ℕ) : b ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons a xs ih => exact (Nat.le_max_left b a).trans (ih _)

private theorem solveSlab (part : Bool) (key : ℕ × Word) :
    ∃ t p : List Col → ℕ, BoundedTask t p
      (fun c => send ((generatedWalshRepairHeader key,walshCheckCounters key.1),c))
      (fun c => send (c.map (solveCol part key))) := by
  obtain ⟨C,e,call⟩ := walshLocalCheckSolve_bounded part
  let t (c : Col) := C*(walshRepairRowsScale key + size (solverInput key c).2 + 1)^e
  let p (c : Col) := size (solverInput key c) + t c
  have run := boundedRowMapEncoded (fun c : List Col => c) (solverInput key) (solveCol part key)
    t p (fun cs => (cs.map p).foldl max 0)
    (call.on (fun q : (cs : List Col) × Fin cs.length => (key,(walshCheckCounters key.1,reverseCol q.1[q.2.val]))))
    (by
      intro cs c hc
      have room (xs : List ℕ) (v b : ℕ) (hv : v ∈ xs) : v ≤ xs.foldl max b := by
        induction xs generalizing b with
        | nil => simp at hv
        | cons a xs ih =>
          simp only [List.mem_cons, List.foldl_cons] at hv ⊢
          rcases hv with he | hm
          · rw [he]; exact (Nat.le_max_right _ _).trans (fold_max_ge ..)
          · exact ih _ hm
      exact room _ _ _ (List.mem_map_of_mem (f := p) hc))
  have prep : Easy (fun z : Header × List Col => z.2.map (solverInput key)) :=
    Easy.snd.compose (solverInput_easy key).mapping
  exact ⟨_,_,((BoundedTask.of_time prep).on
    (fun c : List Col => ((generatedWalshRepairHeader key,walshCheckCounters key.1),c))).compose run⟩

private theorem fold_columns {D : Type*} {len : ℕ} (marks : D → Fin len → Dusk.Pair × Dusk.Pair)
    (step : D → List Col → List Col)
    (h : ∀ d (c : Fin len → Col), step d (List.ofFn c) =
      List.ofFn (fun j => pushCol (marks d j,c j))) (ds : List D) (c : Fin len → Col) :
    ds.foldl (fun c d => step d c) (List.ofFn c) =
      List.ofFn (fun j => ((ds.map (fun d => (marks d j).1)).reverse ++ (c j).1,
        (ds.map (fun d => (marks d j).2)).reverse ++ (c j).2)) := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,h,ih]
    simp [pushCol,List.append_assoc]

private theorem mark_record {s : Shape} {k : ℕ} (w : s.w = componentBits k) (g : Dusk.Grain s.w) :
    Dusk.mark (asRecord w g) = Dusk.mark g := by cases s; cases w; rfl

/-- Compile a contiguous address subslab of an aligned block. One converted
pair per degree visits all requested addresses; only that pair and the
subslab's degree prefixes are resident during the degree scan. The source
and header are preserved for use by a subsequent subslab. -/
theorem walshBlockReplaySubslab {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ i, (s i).level = 1) (width : ∀ i, (s i).w = componentBits k)
    (x : ∀ i, Fin (walshShiftCount k) → Data (s i))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ i, W^(s i).level ∣ (s i).pref)
    (hsrc : ∀ i j, ‖nodeValues (a+1) (fractionBits k) (s i) (x i j)‖ ≤ (2:ℝ)^(17*k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 + 6 * walshShiftDegree k ^ 2 ≤ k)
    (n : ∀ i, Fin (laneCount a W (s i))) (part : Bool) :
    let axes := List.finRange (a+1)
    let N (i : I) := walshTerminalCommonSpan (W := W) (s i) axes
    let b (i : I) := N i * ((n i).val / N i)
    let y (i : I) (d : Fin (walshRepairChecks k)) :=
      walshPairedRowField a W (s i) (width i) (x i) sign (walshScaledScale k d.val) d.val
    let z (i : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i)
    (∀ i d, walshTerminalBlockGood hw parent (s i) (y i d) axes) →
    (∀ i d, walshTerminalBlockGood hw parent (s i) (z i d) axes) →
    let src (i : I) := walshBlockReplaySource (a := a) (W := W) (width i) (x i) (n i).val
    let key : ℕ × Word := (k,List.ofFn fun j => sign j == 1)
    let hdr := (generatedWalshRepairHeader key,walshCheckCounters k)
    let bank (i : I) (d : Fin (walshRepairChecks k)) :=
      (walshTerminalBlockBank (Reached.applyAxes hw parent (s i) axes (y i d)) (b i) (N i),
       walshTerminalBlockBank (Reached.applyAxes hw parent (s i) axes (z i d)) (b i) (N i))
    ∃ t p : Fin (walshRepairChecks k) → I → ℕ, ∃ st sp : List Col → ℕ,
    ∀ off len : ℕ, (∀ i, off+len ≤ N i) →
    let empty : List Col := List.ofFn (fun _ : Fin len => blankCol)
    let parked (i : I) (c : List Col) := (src i,c)
    let joined (i : I) (d : Fin (walshRepairChecks k)) (c : List Col) := (bank i d,parked i c)
    let r (i : I) := walshReplaySchedule
      (fun i d c => collect off len (bank i d,c))
      (fun i d c => size (parked i c) + t d i + size (joined i d c))
      (fun i d c => max (max (2 * size (parked i c)) (p d i + size (parked i c)))
        (2 * size (joined i d c))) i empty (List.finRange (walshRepairChecks k))
    let arrange (i : I) := ((parked i (r i).1),hdr)
    BoundedTask
      (fun i => (size (src i,hdr) + ((r i).2.1 + size (parked i (r i).1))) +
        (size (arrange i) + st (r i).1))
      (fun i => max (max (2 * size (src i,hdr))
        (max (r i).2.2 (2 * size (parked i (r i).1)) + size hdr))
        (max (2 * size (arrange i)) (sp (r i).1 + size (src i,hdr))))
      (fun i => send (src i,hdr))
      (fun i => send (List.ofFn (fun j : Fin len =>
        walshInverseSolverOutput part hw parent (width i) (x i) sign (b i+off+j.val)),(src i,hdr))) := by
  intro axes N b y z goodW goodP src key hdr bank
  have run (d : Fin (walshRepairChecks k)) :=
    pairBank hw parent s hone width x sign hlog hd hsrc hcrit n d (fun i => goodW i d) (fun i => goodP i d)
  choose t p bankRun using run
  obtain ⟨st,sp,solve⟩ := solveSlab part key
  refine ⟨t,p,st,sp,?_⟩
  intro off len fit empty parked joined r arrange
  have cell (d : Fin (walshRepairChecks k)) :=
    runDegree src (fun i => bank i d) k d.val off len (t d) (p d) (bankRun d)
  -- The cell family consumes the semantic parked state, not arbitrary sources.
  let T (i : I) (d : Fin (walshRepairChecks k)) (c : List Col) :=
    size (parked i c) + t d i + size (joined i d c)
  let P (i : I) (d : Fin (walshRepairChecks k)) (c : List Col) :=
    max (max (2 * size (parked i c)) (p d i + size (parked i c))) (2 * size (joined i d c))
  let f (i : I) (d : Fin (walshRepairChecks k)) (c : List Col) := collect off len (bank i d,c)
  have scan (ds : List (Fin (walshRepairChecks k))) :
      let R (q : I × List Col) := walshReplaySchedule f T P q.1 q.2 ds
      BoundedTask (fun q => (R q).2.1 + size (parked q.1 (R q).1))
        (fun q => max (R q).2.2 (2 * size (parked q.1 (R q).1)))
        (fun q => send (parked q.1 q.2)) (fun q => send (parked q.1 (R q).1)) := by
    induction ds with
    | nil =>
      exact ((BoundedTask.of_time (Easy.identity : Easy (fun q : Source × List Col => q))).on
        (fun q : I × List Col => parked q.1 q.2)).conform (fun _ => by simp [walshReplaySchedule])
        (fun _ => by simp [walshReplaySchedule, two_mul, size]) (fun _ => rfl) (fun _ => rfl)
    | cons d ds ih =>
      let R (q : I × List Col) := walshReplaySchedule f T P q.1 (f q.1 d q.2) ds
      refine ((cell d).compose (ih.on (fun q : I × List Col => (q.1,f q.1 d q.2)))).conform
        ?_ ?_ (fun _ => rfl) (fun _ => rfl)
      · intro q
        change T q.1 d q.2 + ((R q).2.1 + size (parked q.1 (R q).1)) =
          T q.1 d q.2 + (R q).2.1 + size (parked q.1 (R q).1)
        omega
      · intro q
        change max (P q.1 d q.2) (max (R q).2.2 (2 * size (parked q.1 (R q).1))) =
          max (max (P q.1 d q.2) (R q).2.2) (2 * size (parked q.1 (R q).1))
        exact (max_assoc _ _ _).symm
  have init : Easy (fun q : Source × Header => ((q.1,empty),q.2)) := by
    fun_prop (disch := exact Easy.const _)
  have prep : Easy (fun q : (Source × List Col) × Header => ((q.2,q.1.2),(q.1.1,q.2))) := by
    fun_prop
  have run := (((BoundedTask.of_time init).on (fun i => (src i,hdr))).compose
    (((scan (List.finRange (walshRepairChecks k))).on (fun i => (i,empty))).left (fun _ => send hdr))).compose
    (((BoundedTask.of_time prep).on arrange).compose
      ((solve.on (fun i => (r i).1)).left (fun i => send (src i,hdr))))
  refine run.conform (fun _ => rfl) (fun _ => by simp only [two_mul]; rfl) (fun _ => rfl) ?_
  intro i
  change send ((r i).1.map (solveCol part key),(src i,hdr)) = _
  apply congrArg send
  apply congrArg (fun ans => (ans,(src i,hdr)))
  let marks (d : Fin (walshRepairChecks k)) (j : Fin len) :=
    (Dusk.mark (Reached.applyAxes hw parent (s i) axes (y i d) (b i+off+j.val)),
     Dusk.mark (Reached.applyAxes hw parent (s i) axes (z i d) (b i+off+j.val)))
  have cols := fold_columns marks (f i) (fun d c => collect_bank _ _ _ _ _ _ (fit i) c)
    (List.finRange (walshRepairChecks k)) (fun _ => blankCol)
  change ((walshReplaySchedule f T P i empty _).1.map (solveCol part key)) = _
  rw [schedule_state, cols, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change solveCol part key _ = _
  let m : Fin (laneCount a W (s i)) := ⟨b i+off+j.val, by
    have hb := (walshTerminalBlock_at (W := W) (s i) (hone i) axes (n i).val (n i).isLt).2.2
    have hf := fit i
    have hj := j.isLt
    change b i + N i ≤ _ at hb
    omega⟩
  have hc : reverseCol (((List.finRange (walshRepairChecks k)).map (fun d => (marks d j).1)).reverse ++ blankCol.1,
      ((List.finRange (walshRepairChecks k)).map (fun d => (marks d j).2)).reverse ++ blankCol.2) =
      (walshLocalMarkColumn (width i) (fun d => Reached.applyAxes hw parent (s i) axes (y i d)) m,
       walshLocalMarkColumn (width i) (perDegreeConvertedRow hw (parent := parent) (width i) (x i)) m) := by
    simp only [reverseCol, blankCol, List.append_nil, List.reverse_reverse, List.finRange,
      List.map_ofFn, Function.comp_def, walshLocalMarkColumn, mark_record]
    rfl
  unfold solveCol
  rw [hc]
  exact walshLocalCheckSolve_eq_inverseSolverOutput part (by rw [hone i]; decide)
    hw parent (width i) (x i) sign m


/-- Consecutive subslabs starting at this offset, including a short last slab
if desired. This schedule is fixed by the caller, not serialized. -/
def walshReplaySlabs (off : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | len :: rest => (off,len) :: walshReplaySlabs (off+len) rest

private theorem slab_fit (off : ℕ) (widths : List ℕ) (q : ℕ × ℕ)
    (h : q ∈ walshReplaySlabs off widths) : q.1 + q.2 ≤ off + widths.sum := by
  induction widths generalizing off with
  | nil => simp [walshReplaySlabs] at h
  | cons len rest ih =>
    simp only [walshReplaySlabs,List.mem_cons] at h
    rcases h with rfl | h
    · simp [List.sum_cons]
    · have h' := ih _ h
      simp only [List.sum_cons]; omega

private theorem slab_output {A : Type*} (f : ℕ → A) (off : ℕ) (widths : List ℕ) :
    ((walshReplaySlabs off widths).map (fun q => List.ofFn (fun j : Fin q.2 => f (q.1+j.val)))).flatten =
      List.ofFn (fun j : Fin widths.sum => f (off+j.val)) := by
  induction widths generalizing off with
  | nil => rfl
  | cons len rest ih =>
    simp only [walshReplaySlabs,List.map_cons,List.flatten_cons,ih,List.sum_cons,List.ofFn_add]
    simp [Nat.add_assoc]

private theorem slabFold {A : Type*} (f : ℕ × ℕ → List A) (ds : List (ℕ × ℕ)) (xs : List A) :
    ds.foldl (fun c d => c ++ f d) xs = xs ++ (ds.map f).flatten := by
  induction ds generalizing xs with
  | nil => simp
  | cons d ds ih => simp [ih,List.append_assoc]

set_option maxHeartbeats 3500000 in
/-- With a static partition of the block span, emit its entire solver output
in ascending address order. Between slabs, only the immutable source/header
and the output prefix survive. The outer peak is the maximum over slabs,
with the output prefix charged separately from local conversion/solver work. -/
theorem walshBlockReplaySweep {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ i, (s i).level = 1) (width : ∀ i, (s i).w = componentBits k)
    (x : ∀ i, Fin (walshShiftCount k) → Data (s i))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ i, W^(s i).level ∣ (s i).pref)
    (hsrc : ∀ i j, ‖nodeValues (a+1) (fractionBits k) (s i) (x i j)‖ ≤ (2:ℝ)^(17*k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 + 6 * walshShiftDegree k ^ 2 ≤ k)
    (n : ∀ i, Fin (laneCount a W (s i))) (part : Bool) :
    let axes := List.finRange (a+1)
    let N (i : I) := walshTerminalCommonSpan (W := W) (s i) axes
    let b (i : I) := N i * ((n i).val / N i)
    let y (i : I) (d : Fin (walshRepairChecks k)) :=
      walshPairedRowField a W (s i) (width i) (x i) sign (walshScaledScale k d.val) d.val
    let z (i : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i)
    (∀ i d, walshTerminalBlockGood hw parent (s i) (y i d) axes) →
    (∀ i d, walshTerminalBlockGood hw parent (s i) (z i d) axes) →
    ∀ widths : List ℕ, (∀ i, widths.sum = N i) →
    let src (i : I) := walshBlockReplaySource (a := a) (W := W) (width i) (x i) (n i).val
    let key : ℕ × Word := (k,List.ofFn fun j => sign j == 1)
    let seed (i : I) := (src i,(generatedWalshRepairHeader key,walshCheckCounters k))
    let result (i : I) (q : ℕ × ℕ) := List.ofFn (fun j : Fin q.2 =>
      walshInverseSolverOutput part hw parent (width i) (x i) sign (b i+q.1+j.val))
    ∃ T P : (ℕ × ℕ) → I → ℕ,
    let ds := walshReplaySlabs 0 widths
    let r (i : I) := walshReplaySchedule
      (fun i q (doneRows : List Answers) => doneRows ++ result i q)
      (fun i q doneRows => T q i + size ((result i q,seed i),doneRows))
      (fun i q doneRows => max (P q i + size doneRows) (2 * size ((result i q,seed i),doneRows))) i [] ds
    (∀ q ∈ ds, BoundedTask (T q) (P q) (fun i => send (seed i))
      (fun i => send (result i q,seed i))) ∧
    BoundedTask (fun i => size (seed i) + ((r i).2.1 + size (seed i,(r i).1)) + size (seed i,(r i).1))
      (fun i => max (2 * size (seed i)) (max (r i).2.2 (2 * size (seed i,(r i).1))))
      (fun i => send (seed i))
      (fun i => send (List.ofFn (fun j : Fin widths.sum =>
        walshInverseSolverOutput part hw parent (width i) (x i) sign (b i+j.val)))) := by
  intro axes N b y z goodW goodP widths fit src key seed result
  obtain ⟨t,p,st,sp,batch⟩ := walshBlockReplaySubslab hw parent s hone width x sign hlog hd hsrc hcrit
    n part goodW goodP
  let ds := walshReplaySlabs 0 widths
  have run (q : ℕ × ℕ) (hq : q ∈ ds) := batch q.1 q.2 (fun i => by
    have hb := slab_fit 0 widths q hq
    simpa [fit i] using hb)
  have get (q : ℕ × ℕ) : ∃ T P : I → ℕ, q ∈ ds → BoundedTask T P
      (fun i => send (seed i)) (fun i => send (result i q,seed i)) := by
    classical
    by_cases h : q ∈ ds
    · exact ⟨_,_,fun _ => run q h⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose T P cell using get
  refine ⟨T,P,?_⟩
  intro _ r
  refine ⟨cell,?_⟩
  let U (i : I) (q : ℕ × ℕ) (c : List Answers) := T q i + size ((result i q,seed i),c)
  let V (i : I) (q : ℕ × ℕ) (c : List Answers) :=
    max (P q i + size c) (2 * size ((result i q,seed i),c))
  let f (i : I) (q : ℕ × ℕ) (c : List Answers) := c ++ result i q
  have close : Easy (fun z : (List Answers × (Source × Header)) × List Answers =>
      (z.1.2,z.2 ++ z.1.1)) := by
    exact (by fun_prop : Easy (fun z : (List Answers × (Source × Header)) × List Answers => z.1.2)).pair
      ((by fun_prop : Easy (fun z : (List Answers × (Source × Header)) × List Answers => (z.2,z.1.1))).compose
        Easy.append)
  have scan (qs : List (ℕ × ℕ)) (hqs : ∀ q ∈ qs, q ∈ ds) :
      let R (q : I × List Answers) := walshReplaySchedule f U V q.1 q.2 qs
      BoundedTask (fun q => (R q).2.1 + size (seed q.1,(R q).1))
        (fun q => max (R q).2.2 (2 * size (seed q.1,(R q).1)))
        (fun q => send (seed q.1,q.2)) (fun q => send (seed q.1,(R q).1)) := by
    induction qs with
    | nil =>
      exact ((BoundedTask.of_time (Easy.identity : Easy (fun z : (Source × Header) × List Answers => z))).on
        (fun q : I × List Answers => (seed q.1,q.2))).conform (fun _ => by simp [walshReplaySchedule])
        (fun _ => by simp [walshReplaySchedule, two_mul, size]) (fun _ => rfl) (fun _ => rfl)
    | cons d qs ih =>
      have front := (((cell d (hqs d (by simp))).on (Prod.fst : I × List Answers → I)).left
        (fun q => send q.2)).compose ((BoundedTask.of_time close).on
          (fun q : I × List Answers => ((result q.1 d,seed q.1),q.2)))
      let R (q : I × List Answers) := walshReplaySchedule f U V q.1 (f q.1 d q.2) qs
      refine (front.compose ((ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq))).on
        (fun q : I × List Answers => (q.1,f q.1 d q.2)))).conform ?_ ?_ (fun _ => rfl) (fun _ => rfl)
      · intro q
        change U q.1 d q.2 + ((R q).2.1 + size (seed q.1,(R q).1)) =
          U q.1 d q.2 + (R q).2.1 + size (seed q.1,(R q).1)
        exact (Nat.add_assoc ..).symm
      · intro q
        let a := size ((result q.1 d,seed q.1),q.2)
        let c := 2 * size (seed q.1,(R q).1)
        change max (max (P d q.1 + size q.2) (a+a)) (max (R q).2.2 c) =
          max (max (V q.1 d q.2) (R q).2.2) c
        rw [← two_mul]
        exact (max_assoc ..).symm
  have init : Easy (fun z : Source × Header => (z,([] : List Answers))) :=
    Easy.identity.pair (Easy.const [])
  have run := (((BoundedTask.of_time init).on seed).compose ((scan ds (fun _ h => h)).on
    (fun i => (i,[])))).compose ((BoundedTask.of_time
      (Easy.snd : Easy (Prod.snd : (Source × Header) × List Answers → List Answers))).on
      (fun i => (seed i,(r i).1)))
  refine run.conform (fun _ => rfl) ?_ (fun _ => rfl) ?_
  · intro i
    let a := size (seed i)
    let c := size (seed i,(r i).1)
    change max (max (a+a) (max (r i).2.2 (2*c))) (c+c) = max (2*a) (max (r i).2.2 (2*c))
    rw [← two_mul, ← two_mul, max_assoc, max_assoc, max_self]
  · intro i
    apply congrArg send
    change (walshReplaySchedule f U V i [] ds).1 = _
    rw [schedule_state, show (fun c d => f i d c) = (fun c d => c ++ result i d) from rfl, slabFold]
    simp only [List.nil_append]
    let F (z : ℕ) := walshInverseSolverOutput part hw parent (width i) (x i) sign z
    have ho := slab_output (fun z => F (b i+z)) 0 widths
    simp only [Nat.zero_add, ← Nat.add_assoc] at ho
    exact ho

#print axioms walshBlockReplaySubslab
#print axioms walshBlockReplaySweep
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

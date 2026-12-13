/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreePhaseTape
import OAI.Computability.NearSquareRoot.PrecisionGridPassSpace
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeIndex
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeCall
import OAI.Computability.IntegerMultiplication.Carry.Remainder

namespace AdaptiveTape.FreeMiddleRoute
set_option synthInstance.maxSize 512
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalsh PhysicalWalshNode
open OAI.Computability.IntegerMultiplication Code Space
open OAI.Computability.IntegerMultiplication.Bits (Word)
open private phaseCell_poly from AdaptiveWalshFreePhaseTape
open private fieldWord from AdaptiveWalshTapeQuadraticPhase

abbrev LiveWire := PhysicalWalshGrid.Header × Header.Wire

private def active (H : LiveWire) := H.1.2.2
private def counterWidth (H : LiveWire) := (active H ++ ruler H.2.2.1) ++ ruler H.2.2.2
private def initial (H : LiveWire) : Word := fill false (counterWidth H)
private def advance (H : LiveWire) (n : Word) : Word := Bits.resize (counterWidth H, Bits.add (n,[true]))
private def activeWord (H : LiveWire) (n : Word) : Word :=
  Bits.resize (active H, (Carry.nat_div (n,H.2.2.2)).1)

private def headSlot (p : Tally × Word) := (cutLists p).1
private def tailSlots (p : Tally × Word) := (p.1,(cutLists p).2)
private def decodeColumns : (a : ℕ) → Tally × Word → List (KernelSelectorAlign.Column a)
  | 0, p => headSlot p
  | a+1, p => zipFair false (KernelSelectorAlign.ofFn a (fun _ => false))
      (headSlot p, decodeColumns a (tailSlots p))

private theorem decodeColumns_easy (a : ℕ) : Easy (decodeColumns a) := by
  induction a with
  | zero => exact (easy_cut Easy.identity).fstCompose
  | succ a ih =>
    exact (((easy_cut Easy.identity).fstCompose.pair
      ((Easy.fst.pair (easy_cut Easy.identity).sndCompose).compose ih)).compose (easy_zip _ _))

private theorem zipFair_eq {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X) (r : List Y) (h : l.length = r.length) : zipFair x y (l,r) = l.zip r := by
  have eq : ∀ (l : List X) (r : List Y), l.length = r.length → ∀ u v,
      ((l ++ u).zip (r ++ v)).take l.length = l.zip r := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro r hr u v; cases r <;> simp_all
  simpa only [zipFair, zipSafe, cutLists, ruler_length] using eq l r h (List.replicate r.length x) (List.replicate l.length y)

private theorem decodeColumns_eq (a : ℕ) (t : Tally) (w : Word)
    (h : w.length = (a+1)*t.length) :
    decodeColumns a (t,w) = KernelSelectorAlign.decode a t.length w := by
  induction a generalizing w with
  | zero => rfl
  | succ a ih =>
    have hw : (w.drop t.length).length = (a+1)*t.length := by
      rw [List.length_drop, h, Nat.succ_mul, Nat.add_sub_cancel]
    simp only [decodeColumns, tailSlots, headSlot, cutLists, KernelSelectorAlign.decode]
    rw [ih _ hw, zipFair_eq]
    rw [KernelSelectorAlign.decode_length _ _ _ hw, List.length_take, h, Nat.succ_mul]
    omega

private def columnWord (a : ℕ) (c : KernelSelectorAlign.Column a) : Word :=
  List.ofFn (KernelSelectorAlign.get a c)

private theorem columnWord_easy (a : ℕ) : Easy (columnWord a) := by
  exact Easy.finite _

private theorem columnWords_single {a : ℕ} (l : List (Column (a+1))) :
    (KernelScaleStream.singleColumns l).map (columnWord a) = walshSignColumns l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have eq (j : Fin 2) : columnWord a (KernelScaleStream.split a c j) = fieldWord (letterAt c j) := by
      simp only [columnWord, KernelScaleStream.split, KernelSelectorAlign.get_ofFn, fieldWord, letterAt]
      congr 1
    change columnWord a (KernelScaleStream.split a c 0) :: columnWord a (KernelScaleStream.split a c 1) :: _ =
      fieldWord (letterAt c 0) :: fieldWord (letterAt c 1) :: _
    rw [eq, eq]
    exact congrArg (fun tail => fieldWord (letterAt c 0) :: fieldWord (letterAt c 1) :: tail) ih

private def exposures (a : ℕ) (p : Tally × Word) : List Word :=
  (decodeColumns a (p.1, p.2.reverse)).map (columnWord a)

private theorem exposures_easy (a : ℕ) : Easy (exposures a) :=
  (Easy.fst.pair (Easy.snd.compose Easy.reverse)).compose
    ((decodeColumns_easy a).compose (columnWord_easy a).mapping)

private theorem exposures_eq (a h n : ℕ) :
    exposures a (tally (2*h), Bits.phrase ((a+1)*(2*h)) n) =
      walshSignColumns (List.ofFn (KernelScaleLayout.address a h n)) := by
  unfold exposures
  rw [decodeColumns_eq _ _ _ (by simp [Bits.phrase_length]), tally_length, ← columnWords_single]
  rw [KernelScaleLayout.address, KernelScaleLayout.singleColumns_join]
  exact KernelSelectorAlign.decode_length _ _ _ (by simp [Bits.phrase_length])

private theorem init_easy : Easy initial := by unfold initial counterWidth active; fun_prop
private theorem advance_easy : Easy (fun p : LiveWire × Word => advance p.1 p.2) := by
  unfold advance counterWidth active; fun_prop
private theorem activeWord_poly : Poly (fun p : LiveWire × Word => activeWord p.1 p.2) := by
  have div : Poly (fun p : LiveWire × Word => Carry.nat_div (p.2,p.1.2.2.2)) := by fun_prop
  have get : Easy (fun p : LiveWire × Word => active p.1) := by unfold active; fun_prop
  exact (get.poly.pair div.fstCompose).compose (Bits.easy_resize Easy.identity).poly

private theorem active_eq (a W : ℕ) (s : Shape) :
    active ((work a W).header s) = tally ((a+1)*(2*((a+1)^(s.level-1)))) := rfl

private theorem counterCapacity (a W : ℕ) (s : Shape) (hs : 0 < s.level) :
    groups W s * PhysicalWalshNode.inner (a+1) s < 2^(counterWidth ((work a W).header s)).length := by
  have hp := Bits.value_lt (Header.binary s.pref)
  have hq := Bits.value_lt (Header.binary s.suff)
  rw [Header.binary_value] at hp hq
  have hg : groups W s ≤ s.pref := max_le s.pref_pos (Nat.div_le_self ..)
  rw [FlatWalshNode.inner_eq a s hs]
  simp only [counterWidth, List.length_append, ruler_length, active_eq, tally_length, pow_add]
  change _ < 2^_ * 2^(Header.binary s.pref).length * 2^(Header.binary s.suff).length
  rw [← Nat.mul_assoc, Nat.mul_comm (groups W s)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left (hg.trans_lt hp) (show 0 < FlatWalshNode.axisSize a s by positivity))))
    (Nat.mul_lt_mul_of_pos_left hq (by positivity))

private theorem initial_eq (H : LiveWire) : initial H = Bits.phrase (counterWidth H).length 0 := by
  apply Bits.word_inject
  · simp [initial, fill_eq, Bits.phrase_length]
  · simp [initial, fill_eq, Bits.value_phrase (show 0 < 2^(counterWidth H).length by positivity)]

private theorem advance_eq (H : LiveWire) (n : ℕ) (hn : n+1 < 2^(counterWidth H).length) :
    advance H (Bits.phrase (counterWidth H).length n) = Bits.phrase (counterWidth H).length (n+1) := by
  have e : counterWidth H = tally (counterWidth H).length := (by apply List.ext_getElem <;> simp)
  unfold advance
  nth_rw 1 [e]
  apply Bits.word_inject
  · rw [← Bits.sized, Bits.sized_length, Bits.phrase_length]
  · rw [← Bits.sized, Bits.sized_low, Bits.add_val, Bits.value_phrase (by omega), Bits.value_phrase hn]
    change (n+1) % _ = _
    exact Nat.mod_eq_of_lt hn

private theorem activeWord_eq (a W : ℕ) (s : Shape) (n : ℕ)
    (hn : n < 2^(counterWidth ((work a W).header s)).length) :
    activeWord ((work a W).header s) (Bits.phrase (counterWidth ((work a W).header s)).length n) =
      Bits.phrase ((a+1)*(2*((a+1)^(s.level-1)))) (n / s.suff % FlatWalshNode.axisSize a s) := by
  unfold activeWord
  rw [active_eq]
  apply Bits.word_inject
  · rw [← Bits.sized, Bits.sized_length, Bits.phrase_length]
  · rw [← Bits.sized, Bits.sized_low, (Carry.division_rules _ _).1,
        Bits.value_phrase hn, show ((work a W).header s).2.2.2 = Header.binary s.suff from rfl,
        Header.binary_value, Bits.value_phrase (Nat.mod_lt _ (by positivity))]

private theorem address_eq (a W : ℕ) (s : Shape) (hs : 0 < s.level)
    (i : Fin (groups W s * PhysicalWalshNode.inner (a+1) s)) :
    KernelScaleLayout.address a ((a+1)^(s.level-1)) (i.val / s.suff % FlatWalshNode.axisSize a s) =
      (FlatWalshNode.laneChart a W s hs i).2 := by
  have e := FlatWalshNode.coord_rowPos a W s (FlatWalshNode.laneChart a W s hs i).1.1
    (FlatWalshNode.laneChart a W s hs i).2 (FlatWalshNode.laneChart a W s hs i).1.2
  rw [← FlatWalshNode.laneChart_symm_val a W s hs, Equiv.symm_apply_apply] at e
  exact e


open Strip

abbrev LiveSetup := (LiveWire × Tally) × PhaseBank
abbrev LiveState := Word × List HermiteFraction

private def inputAt (a : ℕ) (d : LiveSetup) (n : Word) (q : HermiteFraction) : PhaseBank × PhaseCell :=
  (d.2, (exposures a (d.1.2, activeWord d.1.1 n), q))

private theorem inputAt_poly (a : ℕ) : Poly (fun p : ((LiveSetup × Word) × HermiteFraction) =>
    inputAt a p.1.1 p.1.2 p.2) := by
  have cfg : Easy (fun p : ((LiveSetup × Word) × HermiteFraction) => (p.1.1.1.1,p.1.2)) := by fun_prop
  have t : Easy (fun p : ((LiveSetup × Word) × HermiteFraction) => p.1.1.1.2) := by fun_prop
  have b : Easy (fun p : ((LiveSetup × Word) × HermiteFraction) => p.1.1.2) := by fun_prop
  exact b.poly.pair (((t.poly.pair (cfg.poly.compose activeWord_poly)).compose (exposures_easy a).poly).pair Easy.snd.poly)

private def step (a : ℕ) (d : LiveSetup) (q : HermiteFraction) (st : LiveState) : LiveState :=
  (advance d.1.1 st.1, phaseCell (inputAt a d st.1 q) :: st.2)

private abbrev Cursor := LiveSetup × Word
private abbrev StepInput := HermiteFraction × (Cursor × List HermiteFraction)

/-- Expose the query and cursor as a local frame; leave the output prefix untouched. -/
private theorem exposeCell {I : Type} (q c z : I → Tree) :
    Task (fun i => (q i).count) (fun i => .fork (q i) (.fork (c i) (z i)))
      (fun i => .fork (.fork (q i) (c i)) (z i)) := by
  open Prog in
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join
    (splitRoot 0 (fun _ => .pass) ((move 1 0 2).join ((pack 0).join (pack 0))))), 100, ?_⟩
  intro i env r
  have out := fits_pack (.fork (q i) (c i)) (z i) r 0 env
  have join := fits_pack (q i) (c i) (pile 0 (z i) r) 0 env
  have x := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) (q i) env
    (pile 0 (.fork (c i) (z i)) r)
  have y := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (q i) env
    (pile 0 (c i) (pile 0 (z i) r))
  rw [pile_comm 1 _ _ 0 _ (by decide)] at x
  rw [pile_comm 1 _ _ 0 _ (by decide), pile_comm 1 _ _ 0 _ (by decide)] at y
  have h := fits_pair (c := fun _ => Prog.pass) (y.join (join.join out))
  have all := fits_pair (c := fun _ => Prog.pass) (x.join h)
  apply all.mono
  dsimp
  omega

/-- Attach one computed cell to the output prefix by a constructor push. -/
private theorem emitCell {I : Type} (c q z : I → Tree) :
    Task (fun i => (c i).count) (fun i => .fork (.fork (c i) (q i)) (z i))
      (fun i => .fork (c i) (.fork (q i) (z i))) := by
  open Prog in
  refine ⟨splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((pack 0).join ((move 1 0 2).join (pack 0))))), 100, ?_⟩
  intro i env r
  have x := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) (c i) env
    (pile 0 (q i) (pile 0 (z i) r))
  have y := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (c i) env
    (pile 0 (.fork (q i) (z i)) r)
  have mid := fits_pack (q i) (z i) (pile 1 (c i) r) 0 env

  rw [pile_comm 1 _ _ 0 _ (by decide), pile_comm 1 _ _ 0 _ (by decide)] at x
  rw [pile_comm 1 _ _ 0 _ (by decide)] at y
  exact (fits_pair (fits_pair (x.join (mid.join (y.join (fits_pack _ _ _ _ _)))))).mono
    (by dsimp; omega)


set_option maxHeartbeats 1500000 in
private theorem step_task (a : ℕ) : ∃ t s : StepInput → ℕ,
    BoundedTask t s send (fun p => send ((p.2.1.1, advance p.2.1.1.1.1 p.2.1.2),
      phaseCell (inputAt a p.2.1.1 p.2.1.2 p.1) :: p.2.2)) := by
  let args (p : HermiteFraction × Cursor) := ((p.2.1,p.2.2),p.1)
  have ar : Easy args := by unfold args; fun_prop
  have run := ar.poly.compose ((inputAt_poly a).compose phaseCell_poly)
  have hdr : Easy (fun p : HermiteFraction × Cursor => p.2.1) := by fun_prop
  have nxt : Easy (fun p : HermiteFraction × Cursor => (p.2.1.1.1,p.2.2)) := by fun_prop
  let c (p : HermiteFraction × Cursor) := (p.2.1,advance p.2.1.1.1 p.2.2)
  have run := (hdr.pair (nxt.compose advance_easy)).poly.pair run
  obtain ⟨_,⟨e,C,hC⟩,hr⟩ := run
  let q (p : HermiteFraction × Cursor) := phaseCell (inputAt a p.2.1 p.2.2 p.1)
  let small (p : StepInput) := (p.1,p.2.1)
  let parked (p : StepInput) := send p.2.2
  have h := (BoundedTask.of_time (hr.mono hC)).on small
  have first := BoundedTask.of_time (exposeCell (fun p : StepInput => send p.1) (fun p => send p.2.1) parked)
  have last := BoundedTask.of_time (emitCell (fun p : StepInput => send (c (small p)))
    (fun p => send (q (small p))) parked)
  exact ⟨_,_,(first.compose (h.left parked)).compose last⟩

private def slotHeader (a : ℕ) (s : Shape) : Tally := tally (2*((a+1)^(s.level-1)))

private theorem slot_task (a : ℕ) : ∃ t r : Shape → ℕ,
    BoundedTask t r (fun s => send (Header.wire (a+1) s)) (fun s => send (slotHeader a s)) := by
  have h := Header.childBits (a+1) (by omega)
  obtain ⟨t,_,run⟩ := h
  exact ⟨_,_,BoundedTask.of_time run⟩

private theorem fold_eq (a : ℕ) (d : LiveSetup) (q : List HermiteFraction) (n : ℕ)
    (zs : List HermiteFraction) (cap : n + q.length < 2^(counterWidth d.1.1).length) :
    q.foldl (fun st x => step a d x st) (Bits.phrase (counterWidth d.1.1).length n, zs) =
      (Bits.phrase (counterWidth d.1.1).length (n+q.length),
       (List.ofFn (fun j : Fin q.length => phaseCell (inputAt a d
         (Bits.phrase (counterWidth d.1.1).length (n+j.val)) q[j.val]))).reverse ++ zs) := by
  induction q generalizing n zs with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons]
    have changeStep : step a d q (Bits.phrase (counterWidth d.1.1).length n,zs) =
      (Bits.phrase (counterWidth d.1.1).length (n+1),
        phaseCell (inputAt a d (Bits.phrase (counterWidth d.1.1).length n) q) :: zs) := by
      unfold step
      rw [advance_eq _ _ (by simp at cap; omega)]
    rw [changeStep, ih (n+1) _ (by simp at cap; omega)]
    rw [List.ofFn_succ]
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.getElem_cons_zero, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 2 <;> try omega
    apply congrArg List.reverse
    apply congrArg List.ofFn
    funext j
    rw [show n + 1 + j.val = n + (j.val + 1) by omega]


private abbrev ScanInput := LiveSetup × List HermiteFraction
private def scanState (a : ℕ) (p : ScanInput) (j : ℕ) :=
  let st := (p.2.take j).foldl (fun st x => step a p.1 x st) (initial p.1.1.1, [])
  ((p.1,st.1),st.2)
private def scanNode (p : ScanInput) (j : ℕ) : HermiteFraction := p.2[j]?.getD default
private def scanArg (a : ℕ) (p : ScanInput) (j : ℕ) : StepInput := (scanNode p j, scanState a p j)
private def peak (n : ℕ) (f : ℕ → ℕ) := (List.range n).foldr (fun j b => max (f j) b) 0
private theorem le_peak {n j : ℕ} (h : j < n) (f : ℕ → ℕ) : f j ≤ peak n f := by
  have mem : j ∈ List.range n := List.mem_range.mpr h
  unfold peak
  generalize List.range n = l at mem ⊢
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Nat.le_max_left ..
    · exact (ih hm).trans (Nat.le_max_right ..)

private theorem scan_forest (p : ScanInput) :
    Task.forest (fun j => send (scanNode p j)) (List.range p.2.length) = send p.2 := by
  rw [← Task.forest_map, Task.forest_send]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [scanNode, h₂]

set_option maxHeartbeats 1200000 in
private theorem scan_task (a : ℕ) : ∃ (t s : StepInput → ℕ),
    BoundedTask
      (fun p : ScanInput => (∑ j ∈ Finset.range p.2.length, (t (scanArg a p j) + size (scanNode p j) + 1)) + 1)
      (fun p : ScanInput => max (size p.2) (max (peak (p.2.length+1) (fun j => size (scanState a p j)))
        (peak p.2.length (fun j => s (scanArg a p j)))))
      (fun p : ScanInput => send (p.2,((p.1,initial p.1.1.1),([] : List HermiteFraction))))
      (fun p : ScanInput => send (scanState a p p.2.length)) := by
  obtain ⟨t,s,run⟩ := step_task a
  refine ⟨t,s,?_⟩
  let vol (p : ScanInput) := max (size p.2) (max (peak (p.2.length+1) (fun j => size (scanState a p j)))
        (peak p.2.length (fun j => s (scanArg a p j))))
  have hs : BoundedTask (fun z : (p : ScanInput) × Fin p.2.length => t (scanArg a z.1 z.2))
      (fun z => s (scanArg a z.1 z.2))
      (fun z => .fork (send (scanNode z.1 z.2)) (send (scanState a z.1 z.2)))
      (fun z => send (scanState a z.1 (z.2.val+1))) := by
    refine (run.on (fun z : (p : ScanInput) × Fin p.2.length => scanArg a z.1 z.2)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro ⟨p,j⟩
    have eq : scanNode p j = p.2[j.val] := by simp [scanNode,j.isLt]
    unfold scanArg
    rw [eq]
    simp only [scanState, List.take_succ_eq_append_getElem j.isLt, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
  have fold := BoundedTask.indexedPasses (fun p : ScanInput => p.2.length)
    (fun p j => send (scanNode p j)) (fun p j => send (scanState a p j))
    (fun p j => t (scanArg a p j)) (fun p j => s (scanArg a p j)) vol hs
    (fun p => by rw [scan_forest]; exact Nat.le_max_left ..)
    (fun p j hj => (le_peak (Nat.lt_succ_of_le hj) (fun j => size (scanState a p j))).trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..)))
    (fun p j hj => (le_peak hj (fun j => s (scanArg a p j))).trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..)))
  exact fold.conform (fun _ => rfl) (fun _ => rfl) (fun p => by rw [scan_forest]; rfl) (fun _ => rfl)


private def fullInput (a W : ℕ) (p : Shape × PhaseBank × List HermiteFraction) : ScanInput :=
  ((((work a W).header p.1, slotHeader a p.1),p.2.1),p.2.2)

set_option maxHeartbeats 1000000 in
/-- The fraction lane itself drives the scan. The only address state is one
fixed-width binary ordinal; no per-record address data are supplied. -/
theorem livePhase_bounded (a W : ℕ) : ∃ T S : (Shape × PhaseBank × List HermiteFraction) → ℕ,
    BoundedTask T S
      (fun p => send (((work a W).header p.1,p.2.1),p.2.2))
      (fun p => send ((scanState a (fullInput a W p) p.2.2.length).2.reverse)) := by
  let I := Shape × PhaseBank × List HermiteFraction
  obtain ⟨_,_,slot⟩ := slot_task a
  obtain ⟨_,_,scan⟩ := scan_task a
  let cfg (p : I) : LiveWire × PhaseBank := ((work a W).header p.1,p.2.1)
  let side (p : I) := (cfg p,p.2.2)
  let prep (p : (LiveWire × PhaseBank) × List HermiteFraction) : Header.Wire × (LiveWire × PhaseBank) × List HermiteFraction :=
    (p.1.1.2, p)
  have pe : Easy prep := by unfold prep; fun_prop
  have prepRun := (BoundedTask.of_time pe).on (fun p : I => (cfg p,p.2.2))
  have first : BoundedTask _ _ (fun p : I => send (cfg p,p.2.2))
      (fun p : I => send (Header.wire (a+1) p.1,side p)) :=
    prepRun.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have slotRun := (slot.on (fun p : I => p.1)).left (fun p => send (side p))
  let form (p : Tally × ((LiveWire × PhaseBank) × List HermiteFraction)) :
      List HermiteFraction × (Cursor × List HermiteFraction) :=
    (p.2.2, ((((p.2.1.1,p.1),p.2.1.2), initial p.2.1.1),[]))
  have fe : Easy form := by
    have e : Easy (fun p : Tally × ((LiveWire × PhaseBank) × List HermiteFraction) => initial p.2.1.1) :=
      (show Easy (fun p : Tally × ((LiveWire × PhaseBank) × List HermiteFraction) => p.2.1.1) from by fun_prop).compose init_easy
    unfold form
    fun_prop
  have middle := (BoundedTask.of_time fe).on (fun p : I => (slotHeader a p.1,side p))
  let rev (p : Cursor × List HermiteFraction) := p.2.reverse
  have re : Easy rev := by unfold rev; fun_prop
  have done := (BoundedTask.of_time re).on (fun p : I => scanState a (fullInput a W p) p.2.2.length)
  exact ⟨_,_,(((first.compose slotRun).compose middle).compose (scan.on (fullInput a W))).compose done⟩

/-- Both physical letters are emitted for each tensor column, and each letter
is in matrix slot order. The live ordinal is synchronized with the query. -/
theorem livePhase_eq (a W : ℕ) (s : Shape) (hs : 0 < s.level) (bank : PhaseBank)
    (q : Fin (groups W s * PhysicalWalshNode.inner (a+1) s) → HermiteFraction) :
    (scanState a (fullInput a W (s,bank,List.ofFn q)) (List.ofFn q).length).2.reverse =
      List.ofFn (fun i => phaseCell (bank,
        (walshSignColumns (List.ofFn (FlatWalshNode.laneChart a W s hs i).2), q i))) := by
  let p := fullInput a W (s,bank,List.ofFn q)
  change (scanState a p p.2.length).2.reverse = _
  unfold scanState
  rw [List.take_length, initial_eq, fold_eq]
  · simp only [List.append_nil, List.reverse_reverse]
    apply List.ext_getElem
    · simp [p, fullInput]
    · intro j hj hk
      simp only [List.getElem_ofFn, Nat.zero_add]
      have hj' : j < groups W s * PhysicalWalshNode.inner (a+1) s := by simpa using hk
      have cap := hj'.trans (counterCapacity a W s hs)
      have h := address_eq a W s hs ⟨j,hj'⟩
      unfold p fullInput inputAt
      dsimp only
      rw [activeWord_eq a W s j cap]
      change phaseCell (bank, (exposures a (tally (2*((a+1)^(s.level-1))), _), _)) = _
      rw [exposures_eq, h]
      simp only [List.getElem_ofFn]
  · simpa [p, fullInput] using counterCapacity a W s hs

#print axioms livePhase_bounded
#print axioms livePhase_eq
end AdaptiveTape.FreeMiddleRoute
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlatAddressSign
import AdaptiveWalshWireProducersCoeffs
import OAI.Computability.NearSquareRoot.KernelBinaryQueryRational

/-! Read the actual binary-query signature of a paired frequency address.
The two halves of each column are multiplied entrywise. The auxiliary
products contribute to every query; the distinguished product contributes
only to its own query. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open scoped BigOperators
open private fieldWord tapeDotParity tapeDotParity_poly tapeDotParity_correct
  from AdaptiveWalshTapeQuadraticPhase
open private countTrueTally countTrueTally_poly ofFn_true_count from AdaptiveWalshTapeExceptional

abbrev WalshSpectralRulers := Tally × Tally × Tally

/-- The rulers give the half width, number of distinguished slots, and
zero-based distinguished slot for this query. -/
def walshSpectralColumn (p : WalshSpectralRulers × Word) : Bool :=
  let xy := cutLists (p.1.1,p.2)
  let tail := fun w : Word => (cutLists (p.1.2.1,w)).2
  let select := fun w : Word => ((cutLists (p.1.2.2,w)).2).headD false
  (select xy.1 && select xy.2) ^^ tapeDotParity (tail xy.1,tail xy.2)

private theorem walshSpectralColumn_poly : Poly walshSpectralColumn := by
  have split : Easy (fun p : WalshSpectralRulers × Word => cutLists (p.1.1,p.2)) :=
    easy_cut (by fun_prop)
  have column (side : Word × Word → Word) (hs : Easy side) :
      Easy (fun p : WalshSpectralRulers × Word => side (cutLists (p.1.1,p.2))) :=
    split.compose hs
  have splitAt (side : Word × Word → Word) (hs : Easy side) (r : WalshSpectralRulers → Tally)
      (hr : Easy r) : Easy (fun p : WalshSpectralRulers × Word =>
        (cutLists (r p.1,side (cutLists (p.1.1,p.2)))).2) :=
    (easy_cut ((Easy.fst.compose hr).pair (column side hs))).compose Easy.snd
  have left := (splitAt Prod.fst Easy.fst (fun r => r.2.2) (by fun_prop)).compose (Iter.leader false)
  have right := (splitAt Prod.snd Easy.snd (fun r => r.2.2) (by fun_prop)).compose (Iter.leader false)
  have aux := ((splitAt Prod.fst Easy.fst (fun r => r.2.1) (by fun_prop)).pair
    (splitAt Prod.snd Easy.snd (fun r => r.2.1) (by fun_prop))).poly.compose tapeDotParity_poly
  have distinguished := (left.pair right).compose (Easy.finite (fun q : Bool × Bool => q.1 && q.2))
  exact (distinguished.poly.pair aux).compose (Easy.finite (fun q : Bool × Bool => q.1 ^^ q.2)).poly

private theorem halves_left {m u : ℕ} (x : KernelPass.Bits (BinaryQuery.Arity m u))
    (i : BinaryQuery.Index m u) : (BinaryQuery.halves m u x).1 i = x (Fin.castAdd (m+u)
      (BinaryQuery.indexEquiv m u i)) := rfl

private theorem halves_right {m u : ℕ} (x : KernelPass.Bits (BinaryQuery.Arity m u))
    (i : BinaryQuery.Index m u) : (BinaryQuery.halves m u x).2 i = x (Fin.natAdd (m+u)
      (BinaryQuery.indexEquiv m u i)) := rfl

private theorem fieldWord_halves {m u : ℕ} (x : KernelPass.Bits (BinaryQuery.Arity m u)) :
    cutLists (tally (m+u),fieldWord x) =
      (fieldWord (fun i => x (Fin.castAdd (m+u) i)),
       fieldWord (fun i => x (Fin.natAdd (m+u) i))) := by
  have eq : fieldWord x = fieldWord (fun i => x (Fin.castAdd (m+u) i)) ++
      fieldWord (fun i => x (Fin.natAdd (m+u) i)) := by
    unfold fieldWord
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := fun i => x i == 1)).symm
  rw [cutLists, tally_length, eq]
  simp [fieldWord]

theorem walshSpectralColumn_eq {m u : ℕ} (j : Fin m)
    (x : KernelPass.Bits (BinaryQuery.Arity m u)) :
    walshSpectralColumn ((tally (m+u),tally m,tally j.val),fieldWord x) =
      (BinaryQuery.exponent j (BinaryQuery.halves m u x) == 1) := by
  have suffix (f : Fin (m+u) → ZMod 2) : (cutLists (tally m,fieldWord f)).2 =
      fieldWord (fun i => f (Fin.natAdd m i)) := by
    have eq : fieldWord f = fieldWord (fun i => f (Fin.castAdd u i)) ++
        fieldWord (fun i => f (Fin.natAdd m i)) := by
      unfold fieldWord
      rw [← List.ofFn_fin_append]
      exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := fun i => f i == 1)).symm
    rw [cutLists,tally_length,eq]
    simp [fieldWord]
  have selected (f : Fin (m+u) → ZMod 2) :
      ((cutLists (tally j.val,fieldWord f)).2).headD false = (f (Fin.castAdd u j) == 1) := by
    rw [cutLists,tally_length,List.headD_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_drop]
    simp only [Nat.add_zero, fieldWord, List.getElem?_ofFn,
      dite_eq_left (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m u)), Option.getD_some]
    rfl
  have sign (a b c : ZMod 2) : (((a == 1) && (b == 1)) ^^ (c == 1)) = (a*b+c == 1) := by
    decide +revert
  unfold walshSpectralColumn
  rw [fieldWord_halves]
  dsimp only
  rw [selected,selected,suffix,suffix,tapeDotParity_correct,
    sign,BinaryQuery.exponent_local]
  simp [halves_left, halves_right, BinaryQuery.indexEquiv, dotProduct]

/-- One runtime query over all the paired address columns (in column order). -/
def walshSpectralBit (p : WalshSpectralRulers × List Word) : Bool :=
  (Carry.half (countTrueTally (polyPush walshSpectralColumn p))).2

theorem walshSpectralBit_poly : Poly walshSpectralBit :=
  (Poly.push ([],[],[]) [] walshSpectralColumn_poly).compose
    (countTrueTally_poly.compose (Carry.halfCost.compose Easy.snd).poly)

theorem walshSpectralBit_eq {m u h : ℕ} (j : Fin m)
    (x : Addr (BinaryQuery.Arity m u) h) :
    walshSpectralBit ((tally (m+u),tally m,tally j.val),walshSignColumns (List.ofFn x)) =
      ((∑ c, BinaryQuery.test m u (x c) j) == 1) := by
  have aux (cols : List (Column (BinaryQuery.Arity m u))) :
      (polyPush walshSpectralColumn ((tally (m+u),tally m,tally j.val),walshSignColumns cols)) =
        cols.flatMap fun c => [BinaryQuery.exponent j (BinaryQuery.halves m u (letterAt c 0)) == 1,
          BinaryQuery.exponent j (BinaryQuery.halves m u (letterAt c 1)) == 1] := by
    induction cols with
    | nil => rfl
    | cons c cs ih =>
      simpa only [polyPush,walshSignColumns,List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        walshSpectralColumn_eq] using congrArg (fun l =>
          (BinaryQuery.exponent j (BinaryQuery.halves m u (letterAt c 0)) == 1) ::
          (BinaryQuery.exponent j (BinaryQuery.halves m u (letterAt c 1)) == 1) :: l) ih
  have count (cols : List (Column (BinaryQuery.Arity m u))) :
      (((countTrueTally (polyPush walshSpectralColumn ((tally (m+u),tally m,tally j.val),
        walshSignColumns cols))).length : ℕ) : ZMod 2) =
        (cols.map fun c => BinaryQuery.test m u c j).sum := by
    rw [aux]
    induction cols with
    | nil => simp [countTrueTally]
    | cons c cs ih =>
      have addBit (b : ZMod 2) (w : Word) :
          ((countTrueTally ((b == 1)::w)).length : ZMod 2) =
            b + (countTrueTally w).length := by
        have zero : ((0 : ZMod 2) == 1) = false := by decide
        rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) b with rfl | rfl
        · simp [countTrueTally, zero]
        · simp [countTrueTally, Nat.cast_succ, add_comm]
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,addBit,ih,List.map_cons,List.sum_cons,
        BinaryQuery.test,Fin.sum_univ_two,add_assoc]
  have parity (t : Tally) : (Carry.half t).2 = (((t.length : ℕ) : ZMod 2) == 1) := by
    rw [Carry.half_v]
    have val : (((t.length : ℕ) : ZMod 2)).val = t.length % 2 := ZMod.val_natCast _ _
    have eq (b : ZMod 2) : digit (b == 1) = b.val := by decide +revert
    apply (show Function.Injective digit by decide)
    rw [Carry.parity_d,eq,val]
  rw [walshSpectralBit,parity,count,List.map_ofFn,List.sum_ofFn]
  rfl

open private tallyRange tallyRange_poly from AdaptiveWalshWireProducersCoeffs
open private signSlots signSlots_rect signSlots_transpose from AdaptiveWalshPhysicalSign
open private flatSignAddress flatSignAddress_ordinal from AdaptiveWalshFlatAddressSign

/-- The runtime half width and query count are followed by the transposed
paired columns. Enumerate exactly the distinguished slots, in order. -/
def walshSpectralWord (p : (Tally × Tally) × List Word) : Word :=
  polyPush (fun q : ((Tally × Tally) × List Word) × Tally =>
    walshSpectralBit ((q.1.1.1,q.1.1.2,q.2),q.1.2)) (p,tallyRange p.1.2)

theorem walshSpectralWord_poly : Poly walshSpectralWord := by
  have range : Poly (fun p : (Tally × Tally) × List Word => tallyRange p.1.2) :=
    ((Easy.fst.compose Easy.snd).poly).compose tallyRange_poly
  have prep : Easy (fun q : ((Tally × Tally) × List Word) × Tally =>
    ((q.1.1.1,q.1.1.2,q.2),q.1.2)) := by fun_prop
  exact (Easy.identity.poly.pair range).compose
    (Poly.push (([],[]),[]) [] (prep.poly.compose walshSpectralBit_poly))

theorem walshSpectralWord_eq {m u h : ℕ} (x : Addr (BinaryQuery.Arity m u) h) :
    walshSpectralWord ((tally (m+u),tally m),walshSignColumns (List.ofFn x)) =
      List.ofFn (fun j : Fin m => (∑ c, BinaryQuery.test m u (x c) j) == 1) := by
  rw [walshSpectralWord, tallyRange_eq, tally_length, polyPush, List.map_map]
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_ofFn]
    exact walshSpectralBit_eq ⟨j, by simpa using hj₂⟩ x

private def spectralColumnWord (p : (Tally × Tally) × Word) : Word :=
  polyPush (fun q : ((Tally × Tally) × Word) × Tally =>
    walshSpectralColumn ((q.1.1.1,q.1.1.2,q.2),q.1.2)) (p,tallyRange p.1.2)

private theorem spectralColumnWord_poly : Poly spectralColumnWord := by
  have range := ((Easy.fst.compose Easy.snd : Easy (fun p : (Tally × Tally) × Word => p.1.2)).poly).compose
    tallyRange_poly
  have prep : Easy (fun q : ((Tally × Tally) × Word) × Tally =>
    ((q.1.1.1,q.1.1.2,q.2),q.1.2)) := by fun_prop
  exact (Easy.identity.poly.pair range).compose
    (Poly.push (([],[]),[]) [] (prep.poly.compose walshSpectralColumn_poly))

private theorem spectralColumnWord_length (p : (Tally × Tally) × Word) :
    (spectralColumnWord p).length = p.1.2.length := by
  simp [spectralColumnWord, polyPush, tallyRange_eq]

private theorem spectralColumnWord_eq {m u : ℕ} (x : KernelPass.Bits (BinaryQuery.Arity m u)) :
    spectralColumnWord ((tally (m+u),tally m),fieldWord x) =
      fieldWord (fun j => BinaryQuery.exponent j (BinaryQuery.halves m u x)) := by
  rw [spectralColumnWord, tallyRange_eq, tally_length, polyPush, List.map_map]
  apply List.ext_getElem
  · simp [fieldWord]
  · intro j hj₁ hj₂
    simp only [fieldWord, List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_ofFn]
    exact walshSpectralColumn_eq ⟨j, by simpa [fieldWord] using hj₂⟩ x

private def spectralXor : Bool × Bool → Bool := fun p => p.1 ^^ p.2

private def spectralWordStep (r : Tally × Tally) (col acc : Word) : Word :=
  (cutLists (r.2,lock spectralXor false false (spectralColumnWord (r,col),acc))).1

private theorem spectralWordStep_length (r : Tally × Tally) (col acc : Word) :
    (spectralWordStep r col acc).length ≤ r.2.length := by
  simp [spectralWordStep,cutLists]

private theorem spectralWordStep_eq {m u : ℕ} (x : KernelPass.Bits (BinaryQuery.Arity m u))
    (z : Fin m → ZMod 2) :
    spectralWordStep (tally (m+u),tally m) (fieldWord x) (fieldWord z) =
      fieldWord (fun j => z j + BinaryQuery.exponent j (BinaryQuery.halves m u x)) := by
  have parity (a b : ZMod 2) : (((a == 1) ^^ (b == 1))) = (b + a == 1) := by decide +revert
  rw [spectralWordStep,spectralColumnWord_eq]
  simp only [fieldWord,lock,List.ofFn_eq_map,fair,List.map_map,Function.comp_def,spectralXor,parity]
  simp [cutLists,tally_length]

private theorem spectralWordStep_nil (r : Tally × Tally) (col : Word) :
    spectralWordStep r col [] = spectralWordStep r col (fill false r.2) := by
  have zip (w : Word) : w.zip (List.replicate w.length false) = w.map (fun b => (b,false)) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [List.replicate_succ, ih]
  have lock_empty (w : Word) : lock spectralXor false false (w,[]) = w := by
    simp [lock,zipFair,zipSafe,cutLists,zip,spectralXor,Function.comp_def]
  have lock_fill (w : Word) : lock spectralXor false false (w,List.replicate w.length false) = w := by
    have q := fair id (fun _ : Bool => false) w false false
    simp only [List.map_id_fun,List.map_const'] at q
    change zipFair false false (w,List.replicate w.length false) = _ at q
    rw [lock,q,List.map_map]
    simp [spectralXor,Function.comp_def]
  simp [spectralWordStep,lock_empty,fill_eq,← spectralColumnWord_length (r,col),lock_fill]

private theorem spectralStep_poly : Poly (fun q : Word × ((Tally × Tally) × Word) =>
    (q.2.1,spectralWordStep q.2.1 q.1 q.2.2)) := by
  have col : Easy (fun q : Word × ((Tally × Tally) × Word) => (q.2.1,q.1)) := by fun_prop
  have acc : Easy (fun q : Word × ((Tally × Tally) × Word) => q.2.2) := by fun_prop
  have labels : Easy (fun q : Word × ((Tally × Tally) × Word) => q.2.1) := by fun_prop
  have clip : Easy (fun p : Tally × Word => (cutLists p).1) :=
    (easy_cut Easy.identity).compose Easy.fst
  exact labels.poly.pair (((labels.compose Easy.snd).poly.pair
    (((col.poly.compose spectralColumnWord_poly).pair acc.poly).compose
      (easy_lock spectralXor (Easy.finite _) false false).poly)).compose clip.poly)

/-- Scan the transposed address once, accumulating the entire sign vector in a
single bounded state. Its length is capped by the number of queries. -/
def walshSpectralWordScan (p : (Tally × Tally) × List Word) : Word :=
  p.2.foldl (fun acc col => spectralWordStep p.1 col acc) (fill false p.1.2)

theorem walshSpectralWordScan_eq {m u h : ℕ} (x : Addr (BinaryQuery.Arity m u) h) :
    walshSpectralWordScan ((tally (m+u),tally m),walshSignColumns (List.ofFn x)) =
      List.ofFn (fun j : Fin m => (∑ c, BinaryQuery.test m u (x c) j) == 1) := by
  let r := (tally (m+u), tally m)
  have go (cols : List (Column (BinaryQuery.Arity m u))) (z : Fin m → ZMod 2) :
      (walshSignColumns cols).foldl (fun acc col => spectralWordStep r col acc) (fieldWord z) =
        fieldWord (fun j => z j + (cols.map fun c => BinaryQuery.test m u c j).sum) := by
    induction cols generalizing z with
    | nil => simp [walshSignColumns]
    | cons c cs ih =>
      simp only [walshSignColumns,List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons]
      rw [spectralWordStep_eq,spectralWordStep_eq]
      change (walshSignColumns cs).foldl _ _ = _
      rw [ih]
      congr 1
      funext j
      simp [BinaryQuery.test,Fin.sum_univ_two,add_assoc]
  have seed : fill false r.2 = fieldWord (fun _ : Fin m => (0 : ZMod 2)) := by
    have zero : ((0 : ZMod 2) == 1) = false := by decide
    simp [r,fill_eq,fieldWord,zero]
  unfold walshSpectralWordScan
  rw [show (tally (m+u),tally m) = r from rfl,seed,go]
  simp [fieldWord,Function.comp_def,List.sum_ofFn]

open private largestColumn size_le_largestColumn from AdaptiveWalshTapeQuadraticBudget
open private interpolationForestRangeSend interpolationFoldAcc from AdaptiveInterpolationFold

private abbrev SpectralScanInput := (Tally × Tally) × List Word

private def spectralStateSize (r : Tally × Tally) : ℕ := size r + (2*r.2.length+1) + 1

private def spectralStepBase (p : SpectralScanInput) : ℕ :=
  largestColumn p.2 + spectralStateSize p.1 + 1

/-- Time and workspace are linear in the encoded columns plus a fee for
individual updates depending only on arity, not on the number of columns. -/
theorem walshSpectralWordScan_bounded :
    ∃ C d : ℕ,
      let fee (p : SpectralScanInput) := spectralStepBase p + C*(spectralStepBase p+1)^d + 2
      BoundedTask (fun p => size p + (p.2.length+1)*fee p + 3*spectralStateSize p.1)
        (fun p => 2*size p + fee p + 3*spectralStateSize p.1)
        (fun p => send p) (fun p => send (walshSpectralWordScan p)) := by
  obtain ⟨cost,⟨d,C,hcost⟩,run⟩ := spectralStep_poly
  refine ⟨C,d,?_⟩
  intro fee
  let r (p : List Word × (Tally × Tally)) := (p.2,p.1)
  let Step := Word × ((Tally × Tally) × Word)
  let time (q : Step) := C*(size q+1)^d
  let room (q : Step) := size q + time q
  have state (r : Tally × Tally) (acc : Word) (ha : acc.length ≤ r.2.length) :
      size (r,acc) ≤ spectralStateSize r := by
    rw [size_prod]
    change size r + size acc + 1 ≤ _
    rw [size_word]
    unfold spectralStateSize
    omega
  have prefixFits (r : Tally × Tally) (cols : List Word) :
      (cols.foldl (fun acc col => spectralWordStep r col acc) []).length ≤ r.2.length := by
    have go (acc : Word) (ha : acc.length ≤ r.2.length) :
        (cols.foldl (fun acc col => spectralWordStep r col acc) acc).length ≤ r.2.length := by
      induction cols generalizing acc with
      | nil => exact ha
      | cons c cs ih => exact ih _ (spectralWordStep_length r c acc)
    exact go [] (by simp)
  let vol (p : List Word × (Tally × Tally)) := size (r p) + fee (r p)
  have stepSize (p : List Word × (Tally × Tally)) (j : ℕ) (hj : j < p.1.length)
      (acc : Word) (ha : acc.length ≤ p.2.2.length) :
      size (p.1[j]?.getD default,(p.2,acc)) ≤ spectralStepBase (r p) := by
    rw [size_prod, List.getElem?_eq_getElem hj, Option.getD_some]
    exact Nat.add_le_add_right (Nat.add_le_add (size_le_largestColumn (List.getElem_mem hj))
      (state p.2 acc ha)) 1
  have stepTime (q : Step) (p : List Word × (Tally × Tally)) (hq : size q ≤ spectralStepBase (r p)) :
      time q ≤ C*(spectralStepBase (r p)+1)^d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hq) _)
  -- The seed depends on the query ruler, so use the constant-seed fold with
  -- an empty word and let the padded XOR insert the missing zeroes on demand.
  have consume : BoundedTask time room
      (fun q : Step => .fork (send q.1) (send (q.2.1,q.2.2)))
      (fun q => send (q.2.1,spectralWordStep q.2.1 q.1 q.2.2)) :=
    BoundedTask.of_time (run.mono hcost)
  have fold := sharedInterpolationFold_bounded time room ([] : Word) spectralWordStep consume vol
    (fun p => by
      rw [interpolationForestRangeSend]
      change size p.1 ≤ _
      simp only [vol,r,size_prod]
      omega)
    (fun p j _ => by
      change size (p.2, (p.1.take j).foldl (fun acc col => spectralWordStep p.2 col acc) []) ≤ _
      have hs := state p.2 _ (prefixFits p.2 (p.1.take j))
      dsimp only [vol,fee,spectralStepBase,r]
      omega)
    (fun p j hj => by
      have hs := stepSize p j hj _ (prefixFits p.2 (p.1.take j))
      have ht := stepTime _ p hs
      dsimp only [room,vol,fee]
      omega)
  have setup : Easy (fun p : SpectralScanInput => (p.2,(p.1,([] : Word)))) := by fun_prop
  let out (p : SpectralScanInput) := p.2.foldl (fun acc col => spectralWordStep p.1 col acc) []
  let finish (p : (Tally × Tally) × Word) := bif p.2.isEmpty then fill false p.1.2 else p.2
  have finishEasy : Easy finish := by
    have pick : Easy (fun p : (Tally × Tally) × Word =>
        Iter.pick true (p.2.map (fun _ => false), ([] : Tally))) := by
      exact (by fun_prop : Easy (fun p : (Tally × Tally) × Word =>
        (p.2.map (fun _ => false), ([] : Tally)))).compose (Iter.facile true)
    have e : (fun p : (Tally × Tally) × Word => p.2.isEmpty) =
        (fun p => Iter.pick true (p.2.map (fun _ => false), ([] : Tally))) := by
      funext p; cases p.2 <;> rfl
    have test : Easy (fun p : (Tally × Tally) × Word => p.2.isEmpty) := e ▸ pick
    have label : Easy (fun p : (Tally × Tally) × Word => p.1.2) := by fun_prop
    exact (test.pair Easy.identity).compose (Easy.ifst Easy.snd (easy_fill false label))
  have result (p : SpectralScanInput) : finish (p.1,out p) = walshSpectralWordScan p := by
    rcases p with ⟨r,cols⟩
    cases cols with
    | nil => rfl
    | cons c cs =>
      by_cases zero : r.2.length = 0
      · have empty := prefixFits r (c::cs)
        rw [zero, Nat.le_zero, List.length_eq_zero_iff] at empty
        have rr : r.2 = [] := List.length_eq_zero_iff.mp zero
        simp [finish,out,empty,walshSpectralWordScan,rr,fill]
      · have eq : out (r,c::cs) = walshSpectralWordScan (r,c::cs) := by
          simp only [out,walshSpectralWordScan,List.foldl_cons,spectralWordStep_nil]
        by_cases he : (out (r,c::cs)).isEmpty = true
        · exfalso
          have empty : out (r,c::cs) = [] := List.isEmpty_iff.mp he
          have pos : 0 < (out (r,c::cs)).length := by
            have len (col acc : Word) : (spectralWordStep r col acc).length = r.2.length := by
              simp [spectralWordStep,cutLists,lock,zipFair,zipSafe,spectralColumnWord_length]
            have go (l : List Word) (s : Word) (hs : s.length = r.2.length) :
                (l.foldl (fun acc col => spectralWordStep r col acc) s).length = r.2.length := by
              induction l generalizing s with
              | nil => exact hs
              | cons a l ih => exact ih _ (len a s)
            change 0 < (cs.foldl (fun acc col => spectralWordStep r col acc) (spectralWordStep r c [])).length
            rw [go _ _ (len _ _)]
            omega
          simp [empty] at pos
        · have hn : out (r,c::cs) ≠ [] := fun h => he (by simp [h])
          simpa [finish,hn] using eq
  have pass := ((BoundedTask.of_time setup).compose (fold.on fun p : SpectralScanInput => (p.2,p.1))).compose
    ((BoundedTask.of_time finishEasy).on fun p : SpectralScanInput => (p.1,out p))
  apply (pass.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (result p))).bound 4 4
  · intro p
    have stepBound (j : ℕ) (hj : j ∈ Finset.range p.2.length) :
        let col := (p.2[j]?.getD default : Word)
        let acc := (p.2.take j).foldl (fun acc col => spectralWordStep p.1 col acc) []
        time (col,(p.1,acc)) + size col + 1 ≤ fee p := by
      intro col acc
      have hs := stepSize (p.2,p.1) j (Finset.mem_range.mp hj) acc (prefixFits p.1 (p.2.take j))
      have ht := stepTime (col,(p.1,acc)) (p.2,p.1) hs
      change size (col,(p.1,acc)) ≤ spectralStepBase p at hs
      rw [size_prod] at hs
      change size col + size (p.1,acc) + 1 ≤ spectralStepBase p at hs
      change time (col,(p.1,acc)) ≤ C*(spectralStepBase p+1)^d at ht
      dsimp only [fee]
      omega
    have summed := Finset.sum_le_sum stepBound
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at summed
    have hout := state p.1 (out p) (prefixFits p.1 p.2)
    change size p + ((_ + 1) + size (p.1,out p)) + size (p.1,out p) + 1 ≤ _
    simp only [show ∀ w : Word, (send w).count = size w from fun _ => rfl]
    rw [Nat.add_mul]
    omega
  · intro p
    have hout := state p.1 (out p) (prefixFits p.1 p.2)
    change max (max (size p + size p) (max (size p + fee p)
      (size (p.1,out p) + size (p.1,out p))))
      (size (p.1,out p) + size (p.1,out p)) + 1 ≤ _
    simp only [← Nat.add_max_add_right, max_le_iff]
    omega

open private signSlots_eq signColumns_shape wordBankSize from AdaptiveWalshPhysicalSign
open private wordBank_size from AdaptiveWalshSlotTranspose
open private flatInputSize flatSignAddress_size from AdaptiveWalshFlatAddressSign

/-- Per-column charge, depending only on the two halves' total arity. -/
def walshSpectralFlatFee (C d A : ℕ) : ℕ :=
  let B := 10 * (A+1)
  B + C * (B+1)^d + 2

/-- A common clock and workspace allowance for parsing, transposing and
scanning one frequency address, affine in the slot width. -/
def walshSpectralFlatBudget (C d A f : ℕ) : ℕ :=
  let rect := 2*f+1 + wordBankSize A f + 1
  let cols := wordBankSize f A
  walshFlatAddressParseClock A f + flatInputSize A f + 4*(A+1)*(rect+1) + rect +
    3*(cols+4*(A+1)) + (f+1)*walshSpectralFlatFee C d A + 30*(A+1)

/-- Start with a flat MSF frequency ordinal and runtime rulers. The command
physically transposes the decoded slots and produces the full pinned query
signature; neither the decoded columns nor their sign bits are inputs. -/
theorem walshSpectralFlatWord_bounded :
    let I := (m : {m : ℕ // 0 < m}) × (u h : ℕ) × Fin (2 ^ (BinaryQuery.Arity m.val u * (2*h)))
    let A (i : I) := BinaryQuery.Arity i.1.val i.2.1
    let x (i : I) : Addr (A i) i.2.2.1 :=
      fun c a => KernelScaleLayout.address (A i - 1) i.2.2.1
        i.2.2.2.val c (Fin.cast (by have := i.1.property; dsimp [A, BinaryQuery.Arity]; omega) a)
    ∃ C d : ℕ,
      let B (i : I) := walshSpectralFlatBudget C d (A i) (2*i.2.2.1)
      BoundedTask B B
      (fun i => send (((tally (A i),tally (2*i.2.2.1)),
        (phrase (A i * (2*i.2.2.1)) i.2.2.2.val).reverse),
        (tally (i.1.val+i.2.1),tally i.1.val)))
      (fun i => send (List.ofFn fun j : Fin i.1.val => (∑ c, BinaryQuery.test i.1.val i.2.1 (x i c) j) == 1)) := by
  intro I A x
  have arity (i : I) : A i - 1 + 1 = A i := by
    have := i.1.property
    dsimp [A, BinaryQuery.Arity]
    omega
  let h (i : I) := i.2.2.1
  let y (i : I) := KernelScaleLayout.address (A i - 1) (h i) i.2.2.2.val
  let labels (i : I) := (tally (i.1.val+i.2.1),tally i.1.val)
  let rect (i : I) : {p : Tally × List Word // ∀ row ∈ p.2, row.length = p.1.length} :=
    ⟨(tally (2*h i),signSlots (y i)),signSlots_rect (y i)⟩
  let ix (i : I) : (a h : ℕ) × Addr (a+1) h := ⟨A i-1,h i,y i⟩
  have split := boundedTask_left (BoundedTask.of_time (walshFlatAddressSlots_task.on ix))
    (fun i => send (labels i))
  have transpose := boundedTask_left (BoundedTask.of_time (walshSlotTranspose_task.on rect))
    (fun i => send (labels i))
  have first := split.compose transpose
  have columns (i : I) : walshSlotTranspose (rect i).val = walshSignColumns (List.ofFn (x i)) := by
    rw [show (rect i).val = (tally (2*h i),signSlots (y i)) from rfl, signSlots_transpose]
    have castColumns {a b h : ℕ} (e : b = a) (z : Addr a h) :
        walshSignColumns (List.ofFn z) =
          walshSignColumns (List.ofFn (fun c j => z c (Fin.cast e j))) := by
      cases e
      rfl
    exact castColumns (arity i).symm (y i)
  have reorder : Easy (fun p : List Word × (Tally × Tally) => (p.2,p.1)) := Easy.exchange
  obtain ⟨C,d,scan⟩ := walshSpectralWordScan_bounded
  let mid (i : I) := (labels i,walshSignColumns (List.ofFn (x i)))
  have order := (BoundedTask.of_time reorder).on (fun i => ((mid i).2,(mid i).1))
  have body := order.compose (scan.on mid)
  have pass := first.compose (body.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      change send (walshSignColumns (List.ofFn (x i)), labels i) = _
      rw [← columns i,send_prod]) (fun _ => rfl))
  have budgets (i : I) :
      let f := 2*h i
      let a := A i
      let R := 2*f+1 + wordBankSize a f + 1
      let B := walshSpectralFlatBudget C d a f
      let F := spectralStepBase (mid i) + C*(spectralStepBase (mid i)+1)^d + 2
      (walshFlatAddressParseClock a f + 4*(a+1)*(R+1) +
        (size ((mid i).2,(mid i).1) + (size (mid i) + (f+1)*F + 3*spectralStateSize (labels i))) ≤ B) ∧
      (max (max (flatInputSize a f + walshFlatAddressParseClock a f + size (labels i))
        (R + 4*(a+1)*(R+1) + size (labels i)))
        (max (size ((mid i).2,(mid i).1) + size ((mid i).2,(mid i).1))
        (2*size (mid i) + F + 3*spectralStateSize (labels i))) ≤ B) := by
    dsimp only
    have ls : size (labels i) ≤ 4*(A i+1)-1 := by
      have hm : i.1.val ≤ i.1.val+i.2.1 := Nat.le_add_right _ _
      dsimp [labels, A, BinaryQuery.Arity]
      simp only [size_tally,tally_length]
      omega
    have st : spectralStateSize (labels i) ≤ 10*(A i+1) := by
      have hm : i.1.val ≤ i.1.val+i.2.1 := Nat.le_add_right _ _
      dsimp [spectralStateSize, labels, A, BinaryQuery.Arity]
      simp only [size_tally,tally_length]
      omega
    obtain ⟨_,cs,lc⟩ := signColumns_shape (y i)
    have cs' := cs.trans (congrArg (wordBankSize (2*h i)) (arity i))
    have lc' := lc.trans_eq (congrArg (fun a => 2*a+1) (arity i))
    rw [← signSlots_transpose,columns] at cs' lc'
    have sz : size (mid i) ≤ wordBankSize (2*h i) (A i) + 4*(A i+1) := by
      rw [size_prod]
      change size (labels i) + size (walshSignColumns (List.ofFn (x i))) + 1 ≤ _
      omega
    have sz' : size ((mid i).2,(mid i).1) = size (mid i) := by
      rw [size_prod ((mid i).2,(mid i).1),size_prod (mid i)]
      change size (mid i).2 + size (mid i).1 + 1 = size (mid i).1 + size (mid i).2 + 1
      omega
    have base : spectralStepBase (mid i) ≤ 10*(A i+1) := by
      have hm : i.1.val ≤ i.1.val+i.2.1 := Nat.le_add_right _ _
      change largestColumn (walshSignColumns (List.ofFn (x i))) + spectralStateSize (labels i) + 1 ≤ _
      dsimp [spectralStateSize,labels,A,BinaryQuery.Arity] at lc' ⊢
      simp only [size_prod,size_tally,tally_length] at *
      omega
    have fee : spectralStepBase (mid i) + C*(spectralStepBase (mid i)+1)^d + 2 ≤
        walshSpectralFlatFee C d (A i) :=
      Nat.add_le_add_right (Nat.add_le_add base (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ base) _))) _
    have ft := Nat.mul_le_mul_left (2*h i+1) fee
    have fs := fee.trans (Nat.le_mul_of_pos_left _ (show 0 < 2*h i+1 by omega))
    rw [sz']
    simp only [walshSpectralFlatBudget,max_le_iff]
    omega
  have rectCount (i : I) : (rect i).val.2.length = A i := by
    change (signSlots (y i)).length = A i
    rw [signSlots_eq,List.length_ofFn,arity]
  have rectSize (i : I) : size (rect i).val = 2*(2*h i)+1 + wordBankSize (A i) (2*h i) + 1 := by
    have widths (r : Word) (hr : r ∈ (rect i).val.2) : r.length = 2*h i :=
      ((rect i).property r hr).trans (tally_length _)
    rw [size_prod,wordBank_size _ _ widths,rectCount]
    change size (tally (2*h i)) + _ + 1 = _
    rw [size_tally,tally_length]
    rfl
  have midCount (i : I) : (mid i).2.length = 2*h i := by
    have hc := (signColumns_shape (y i)).1
    rw [← signSlots_transpose,columns] at hc
    exact hc
  refine ⟨C,d,(pass.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) ?_ ?_⟩
  · intro i
    simpa only [ix,arity,rectCount,rectSize,midCount] using (budgets i).1
  · intro i
    have hs : size ((tally (A i-1+1),tally (2*h i)),flatSignAddress (y i)) =
        flatInputSize (A i) (2*h i) := by
      simp only [size_prod,size_tally,tally_length,flatSignAddress_size,arity,flatInputSize]
    change max (max (size ((tally (A i-1+1),tally (2*h i)),flatSignAddress (y i)) + _ + _)
      (size (rect i).val + _ + _)) _ ≤ _
    rw [hs]
    have hb := (budgets i).2
    have count {Y : Type} [Codec Y] (p : Y) : (send p).count = size p := rfl
    simpa only [ix,arity,rectCount,rectSize,count] using hb
  · intro i
    rw [send_prod]
    change Tree.fork (send ((tally (A i-1+1),tally (2*h i)),flatSignAddress (y i)))
      (send (labels i)) = _
    have bound : i.2.2.2.val < 2 ^ ((A i-1+1)*(2*h i)) := by
      rw [arity]
      exact i.2.2.2.isLt
    rw [flatSignAddress_ordinal (A i-1) (h i) ⟨_,bound⟩]
    change Tree.fork (send ((tally (A i-1+1),tally (2*h i)),
      (phrase ((A i-1+1)*(2*h i)) i.2.2.2.val).reverse)) (send (labels i)) = _
    rw [arity]
    rfl
  · intro i
    exact congrArg send (walshSpectralWordScan_eq (x i))

#print axioms walshSpectralColumn_eq
#print axioms walshSpectralBit_poly
#print axioms walshSpectralBit_eq
#print axioms walshSpectralWord_poly
#print axioms walshSpectralWord_eq
#print axioms walshSpectralWordScan_eq
#print axioms walshSpectralWordScan_bounded
#print axioms walshSpectralFlatWord_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

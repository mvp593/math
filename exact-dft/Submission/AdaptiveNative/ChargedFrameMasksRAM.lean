/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.LinearAuxiliaryMatrixRAM
import Submission.AdaptiveNative.LinearAuxiliaryEndpointRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Build the charged active chart from the physical label

The label frame compiler returns one pair of physical bits per matrix entry.
Packing along each input dimension yields both active-frame matrices directly.
The second matrix is the Gram covector of the native dual frame. -/
namespace AdaptiveDFT.ChargedFrameMasksRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames AdaptiveProductChart
open LinearAuxiliaryMatrixRAM (Mat Vec masks pack seq pair tabulate)
noncomputable section

abbrev Bits := Ty.a w
abbrev Frame := Ty.a (Ty.a (p w w))
abbrev Row := p Frame w
abbrev Entry := p Row w
abbrev d (L a : ℕ) := L*a+1+1
private def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
private def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
private def len {s t : Ty} (f : Prog false s (Ty.a t)) := f.comp (.atom .len)
private def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
private def entry (r : Bool) : Prog false Entry w :=
  let col := get (fst (.atom .fst)) (.atom .snd)
  let lane := get col (snd (.atom .fst))
  if r then snd lane else fst lane
private def row (r : Bool) : Prog false Row w :=
  let k := len (.atom .fst)
  snd ((k.fork (.tab k (entry r))).comp LinearChartDescriptorRAM.encode)
private def packed (r : Bool) : Prog false Frame Bits := .tab (.atom .len) (row r)
def generate : Prog false Preparation.Input (p Bits Bits) :=
  Preparation.compile.comp ((packed false).fork (packed true))

def matrix {L a : ℕ} (ha : Even a) (v : Anchors L a) (r : Bool) : Mat (d L a) :=
  let e := AdaptiveLabelFrames.RAM.layout L a
  let z := label v
  fun i j => if r then gram (dual ha z (unit (e j))) (e i) else primal z (gram z) (unit (e j)) (e i)
private def dense {k : ℕ} (A B : Mat k) : Tape (Tape (ℕ×ℕ)) := ⟨k,fun j => ⟨k,fun i => ((A i j).val,(B i j).val)⟩⟩
private def bits {k : ℕ} (u : Vec k) : Tape ℕ := ⟨k,fun i => (u i).val⟩
private theorem word_eq {k : ℕ} (u : Vec k) : LinearChartDescriptorRAM.word (bits u) k=pack u := by
  have h (t : ℕ) : LinearChartDescriptorRAM.word (bits u) t=∑ j : Fin t, (bits u).look j 0*2^j.val := by
    induction t with
    | zero => simp [LinearChartDescriptorRAM.word]
    | succ t ih => rw [LinearChartDescriptorRAM.word,ih,Fin.sum_univ_castSucc]; simp [mul_comm]
  rw [h,pack,Binary.bits_loc]
  apply sum_congr rfl; intro i _; rw [Tape.look_of_lt _ _ i.isLt]; rfl

theorem packed_ok {k : ℕ} (A B : Mat k) (r : Bool) (cap : ℕ) (hc : 2^k+k+5≤cap) :
    (run (packed r) (dense A B)).OK (masks (if r then B else A)) (110*(k+1)^2) cap := by
  have hpos := Nat.two_pow_pos k
  let D := dense A B
  let M := if r then B else A
  have hn : (run (.atom .len : Prog false Frame w) D).OK k 1 cap := Bill.word_ok (show k≤cap by omega)
  have hrow (i : ℕ) (hi : i<k) : (run (row r) (D,i)).OK ((masks M).look i 0) (95*(k+1)) cap := by
    let v : Fin k := ⟨i,hi⟩
    let x : Row.T := (D,i)
    let u := M v
    have hsize : (run (len (.atom .fst) : Prog false Row w) x).OK k 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,x,D,dense,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      omega
    have he (j : ℕ) (hj : j<k) : (run (entry r) (x,j)).OK ((bits u).look j 0) 25 cap := by
      let l : Fin k := ⟨j,hj⟩
      let col := D.pos l
      have hcol : D.look j (Tape.empty _)=col := Tape.look_of_lt _ _ hj
      have hpair : col.look i (0,0)=((A v l).val,(B v l).val) := Tape.look_of_lt _ _ hi
      rw [Tape.look_of_lt _ _ hj]
      cases r <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [entry,x,fst,snd,get,Bill.one,Bill.pay,Bill.pass,Code.run,Atom.run,Ty.blank,hcol,hpair,u,M,bits,v,l]
    have ht := tabulate (len (.atom .fst)) (entry r) x k 3 25 cap _ (by omega) hsize he
    have htape : Tape.tab k (fun j => (bits u).look j 0)=bits u := by
      apply Tape.ext_look (by rfl) 0; intro j hj; change j<k at hj; rw [Tape.look_tab,ite_eq_left hj]
    rw [htape] at ht
    have hb : LinearChartDescriptorRAM.Binary (bits u) := by intro j hj; rw [Tape.look_of_lt _ _ hj]; exact (u _).val_lt
    have hword := seq (pair hsize ht) ((LinearChartDescriptorRAM.encode_ok (bits u) hb k le_rfl).mono le_rfl (by omega : 2^k+3≤cap))
    have hres := seq hword (g:=.atom .snd) (Bill.one_ok _ cap)
    rw [word_eq] at hres
    rw [Tape.look_of_lt _ _ hi]
    exact hres.mono (by omega) le_rfl
  have ht := tabulate (.atom .len) (row r) D k 1 (95*(k+1)) cap _ (by omega) hn hrow
  have h : Tape.tab k (fun i => (masks M).look i 0)=masks M := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<k at hi; rw [Tape.look_tab,ite_eq_left hi]
  rw [h] at ht
  exact ht.mono (by ring_nf; omega) le_rfl

def Work (L a : ℕ) := 480*(d L a+L+1)+480*(d L a+1)^2+10
def Cap (L a : ℕ) := Preparation.wordBound a L + 2^(d L a)+d L a+8
theorem generate_ok {L a : ℕ} (ha : Even a) (v : Anchors L a) :
    (run generate (a,Preparation.letters v)).OK (masks (matrix ha v false),masks (matrix ha v true)) (Work L a) (Cap L a) := by
  have hpos := Nat.two_pow_pos (d L a)
  let A := matrix ha v false
  let B := matrix ha v true
  have hcap : 2^(d L a)+d L a+5≤Cap L a := by unfold Cap; omega
  have hsrc := (Preparation.compile_ok ha v).mono le_rfl (show Preparation.wordBound a L≤Cap L a by unfold Cap; omega)
  exact (seq hsrc (pair (packed_ok A B false _ hcap) (packed_ok A B true _ hcap))).mono
    (by unfold Work d; omega) le_rfl

abbrev ActiveInput := p Preparation.Input w
/-- Compile the active-only one-digit chirped chart. The second input word
is the active half's radix, already present in the ambient dimensions. -/
def core : Prog false ActiveInput MiddleGaugeTableRAM.Gauge :=
  let dims := (Code.atom (.lit 1)).fork (.atom .snd)
  ((dims.fork ((.atom .fst : Prog false ActiveInput Preparation.Input).comp generate)).fork (.atom (.lit 1))).comp
    (LinearAuxiliaryEndpointRAM.compile true)
def coreTable {L a : ℕ} (ha : Even a) (v : Anchors L a) :=
  LinearAuxiliaryEndpointRAM.table true 0 1 (matrix ha v false) (matrix ha v true)
theorem core_ok {L a : ℕ} (ha : Even a) (v : Anchors L a) :
    (run core ((a,Preparation.letters v),2^(d L a))).OK (coreTable ha v)
      (Work L a+LinearAuxiliaryEndpointRAM.Work 0 (d L a) 1+12)
      (max (Cap L a) (LinearAuxiliaryEndpointRAM.Cap 0 (d L a) 1)) := by
  have hpos := Nat.two_pow_pos (d L a)
  let P := max (Cap L a) (LinearAuxiliaryEndpointRAM.Cap 0 (d L a) 1)
  let u : ActiveInput.T := ((a,Preparation.letters v),2^(d L a))
  have hp : 1≤P := by have := Nat.le_max_left (Cap L a) (LinearAuxiliaryEndpointRAM.Cap 0 (d L a) 1); dsimp [Cap,P] at *; omega
  have hgen := seq (s:=ActiveInput) (x:=u) (f:=.atom .fst) (Bill.one_ok (a,Preparation.letters v) P)
    ((generate_ok ha v).mono le_rfl (Nat.le_max_left _ _))
  have hdims := pair (s:=ActiveInput) (x:=u) (f:=.atom (.lit 1)) (Bill.word_ok hp) (g:=.atom .snd) (Bill.one_ok (2^(d L a)) P)
  have hone : (run (.atom (.lit 1) : Prog false ActiveInput w) u).OK 1 1 P := Bill.word_ok hp
  have hcore := (LinearAuxiliaryEndpointRAM.compile_ok true 0 1 (matrix ha v false) (matrix ha v true) (by dsimp [d]; omega)).mono le_rfl (Nat.le_max_right (Cap L a) _)
  exact (seq (pair (pair hdims hgen) hone) hcore).mono (by omega) le_rfl

#print axioms core_ok
end
end AdaptiveDFT.ChargedFrameMasksRAM
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

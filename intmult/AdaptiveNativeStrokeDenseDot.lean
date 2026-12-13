/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLinearRows
import OAI.Computability.IntegerMultiplication.Code.Iter

namespace AdaptiveTape.StrokeMinor.LinearRows
open NativeSite.AstraMint NativeLiveFrame.Radices NativeLabelWire
open OAI.Computability.IntegerMultiplication Code Bits Carry
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev Factors := List (Tally × Tally)
abbrev Banks := List Buffer

def zeroSeed (xs : Banks) : Buffer := (xs.headD []).map (fun _ => [born 0])

theorem zeroSeed_easy : Easy zeroSeed := by
  have h : Easy (fun xs : Banks => xs.headD []) := by fun_prop
  exact h.compose (Easy.mapping (show Easy (fun _ : List Word => [born 0]) by fun_prop))

theorem zeroSeed_eq {p n len : ℕ} [NeZero p] (x : Fin n → Fin len → ZMod p) (hn : 0 < n) :
    zeroSeed (List.ofFn fun j => residueBuffer (x j)) = residueBuffer (0 : Fin len → ZMod p) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold zeroSeed
    rw [List.ofFn_succ,List.headD_cons]
    unfold residueBuffer
    rw [List.map_ofFn]
    simp only [Function.comp_def,Pi.zero_apply,ZMod.val_zero]

private theorem zipFn {A B : Type} {n : ℕ} (x : Fin n → A) (y : Fin n → B) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn (fun j => (x j,y j)) := by
  apply List.ext_getElem
  · simp
  · intro i h k; simp [List.getElem_ofFn]

/-- Combine the compact coefficient stream with the actual register bank;
the additive seed is manufactured from the first row, not an input. -/
theorem denseDot {I : Type} {R N m p len n : I → ℕ} [∀ i, NeZero (p i)]
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (hn : ∀ i, 0 < n i) (width : Dom R n)
    (coeff : ∀ i, Fin (n i) → ZMod (p i)) (term : ∀ i, Fin (n i) → Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => (List.ofFn (fun j => (tally (p i),tally (coeff i j).val)),
      List.ofFn (fun j => residueBuffer (term i j))))
      (fun i => residueBuffer (∑ j, coeff i j • term i j)) := by
  let a := fun i => List.ofFn (fun j => (tally (p i),tally (coeff i j).val))
  let b := fun i => List.ofFn (fun j => residueBuffer (term i j))
  have run := weighted hp hodd hpm hm hlen hn width coeff term (fun _ => 0)
  let left := fun z : Tally × Tally × Buffer => (z.1,z.2.1)
  let right := fun z : Tally × Tally × Buffer => z.2.2
  have proj : Easy (fun z : List (Tally × Tally × Buffer) × Buffer =>
      (z.1.map left,z.1.map right)) :=
    (Easy.fst.compose (Easy.mapping (show Easy left by unfold left; fun_prop))).pair
      (Easy.fst.compose (Easy.mapping (show Easy right by unfold right; fun_prop)))
  have fit : Fits R N (fun i => (a i,b i)) := by
    simpa only [List.map_ofFn,Function.comp_def,left,right,a,b] using run.start.easy proj
  have zipped : Fast R N (fun i => (a i,b i)) (fun i => (a i).zip (b i)) :=
    Fast.task fit fit (Code.zip_spec.on (fun i => ⟨(a i,b i),by simp [a,b]⟩))
  let pair := fun q : (Tally × Tally) × Buffer => (q.1.1,q.1.2,q.2)
  have prep := (zipped.thenDo (Fast.easy zipped.finish
    (Easy.mapping (show Easy pair by unfold pair; fun_prop)))).pair
    (Fast.easy fit (Easy.snd.compose zeroSeed_easy))
  have pre := prep.eq (y' := fun i => (List.ofFn (fun j => (tally (p i),tally (coeff i j).val,
      residueBuffer (term i j))),residueBuffer (0 : Fin (len i) → ZMod (p i)))) (by
    intro i
    simp only [a,b,zipFn,List.map_ofFn,zeroSeed_eq (term i) (hn i),Function.comp_def,pair])
  exact (pre.thenDo run).eq (fun i => by simp)

#print axioms denseDot
end
end AdaptiveTape.StrokeMinor.LinearRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

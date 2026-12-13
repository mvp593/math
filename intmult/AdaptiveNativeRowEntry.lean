/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowLoop
import AdaptiveNativeRowMono
import AdaptiveNativeRowWord
import AdaptiveNativeMatrixEntry

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice NativeSite NativeLarge NativeFieldZmod Polynomial
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {p b : ℕ} [Fact p.Prime]

abbrev EntryArgs := (Tally × Tally × Row) × Tally × Tally × Tally

def entryT (q : EntryArgs) : Word :=
  rowWord (q.1.2.1,atT (remT (q.1.1,q.1.2.1,q.1.2.2,
    monoT (q.1.1,addTally (q.2.1,q.2.2.2))),q.2.2.1))

theorem entryT_poly : Poly entryT := by
  have hi := (by fun_prop : Poly (fun q : EntryArgs => (q.2.1,q.2.2.2))).compose addTally_poly
  have hm := ((by fun_prop : Poly (fun q : EntryArgs => q.1.1)).pair hi).compose monoT_poly
  have hr := ((by fun_prop : Poly (fun q : EntryArgs => q.1.1)).pair
    ((by fun_prop : Poly (fun q : EntryArgs => q.1.2.1)).pair
      ((by fun_prop : Poly (fun q : EntryArgs => q.1.2.2)).pair hm))).compose remT_poly
  have ha := (hr.pair (by fun_prop : Poly (fun q : EntryArgs => q.2.2.1))).compose atT_poly
  exact ((by fun_prop : Poly (fun q : EntryArgs => q.1.2.1)).pair ha).compose rowWord_poly

theorem entryT_correct (hb : 0 < b) (i : Fin b) (j k : Fin (phaseRadixAt p b)) :
    entryT ((tally (2*b+1),tally p,enc (2*b+1) (cyclotomic (strippedRadix p b) (ZMod p))),
      tally i.val,tally j.val,tally k.val) =
    zmodWord (phaseMatrix (p := p) (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k) := by
  have hp : p.Prime := Fact.out
  have hl := ((phaseRadixAt_spec hp) b hb).2
  have hg : (cyclotomic (strippedRadix p b) (ZMod p)).natDegree < 2*b+1 := by
    rw [natDegree_cyclotomic]
    change phaseRadixAt p b < 2*b+1
    omega
  have hf : ((X : (ZMod p)[X]) ^ (i.val + k.val)).natDegree < 2*b+1 := by
    rw [natDegree_X_pow]
    omega
  have he := entry_correct (p := p) hb i j k
  rw [← he]
  unfold entry
  rw [stripIter_self_eq_strippedRadix hp hb,cyclotomicBuilt_eq]
  simp only [entryT,addTally_tally,monoT_enc (p := p),remT_enc _ hg hf]
  rw [show ∀ f : (ZMod p)[X], f.natDegree < 2*b+1 →
      atT (enc (2*b+1) f,tally j.val) = tally (f.coeff j.val).val from
      fun f h => atT_readback f h]
  · rw [rowWord_eq_zmodWord p _ (ZMod.val_lt _),ZMod.natCast_zmod_val]
  · exact (natDegree_iterateLeadingTerm_le _ _ _).trans_lt hf

#print axioms entryT_poly
#print axioms entryT_correct
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

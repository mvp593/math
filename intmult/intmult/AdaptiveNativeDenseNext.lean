/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDensePerm
import AdaptiveNativeRowSelect
import AdaptiveNativeRowDivide
import AdaptiveNativeRowDegree
import AdaptiveNativeDenseTable

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p : ℕ} [Fact p.Prime]

abbrev TableArg := Tally × Tally × List Row

def properT (q : TableArg) :=
  prodT mulRow (q.1,q.2.1,oneT (q.1,q.2.1),selectT (tableLenT q.2.2,q.2.2))

theorem properT_poly : Poly properT := by
  have hn : Poly (fun q : TableArg => q.1) := by fun_prop
  have hp : Poly (fun q : TableArg => q.2.1) := by fun_prop
  have ht : Poly (fun q : TableArg => q.2.2) := by fun_prop
  have hs := ((ht.compose tableLenT_poly).pair ht).compose selectT_poly
  exact (hn.pair (hp.pair (((hn.pair hp).compose oneT_poly).pair hs))).compose multiply_poly

theorem properT_enc (n k : ℕ) :
    properT (tally n,tally p,(cycloTable (p := p) k).map (enc n)) =
    enc n (properDivisorProduct (cycloTable (p := p) k) (k+1)) := by
  simp only [properT,tableLenT_cycloTable,properDivisorProduct]
  apply multiply_list_perm
  rw [List.map_map]
  exact selectT_perm (cycloTable_length k).symm

/-- Start the table at [1,X−1] so every divisor used in long division has
positive degree. Clip each output before feeding it back. -/
def nextT (q : TableArg) : Row :=
  clipT (q.1,q.2.1,divT (q.1,q.2.1,properT q,powSubT (q.1,q.2.1,tableLenT q.2.2)))

theorem nextT_poly : Poly nextT := by
  have hn : Poly (fun q : TableArg => q.1) := by fun_prop
  have hp : Poly (fun q : TableArg => q.2.1) := by fun_prop
  have ht := (by fun_prop : Poly (fun q : TableArg => q.2.2)).compose tableLenT_poly
  have hf := (hn.pair (hp.pair ht)).compose powSubT_poly
  have hd := (hn.pair (hp.pair (properT_poly.pair hf))).compose divT_poly
  exact (hn.pair (hp.pair hd)).compose clipT_poly

theorem nextT_enc {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hn : k+1 < n) :
    nextT (tally n,tally p,(cycloTable (p := p) k).map (enc n)) =
    enc n (cyclotomic (k+1) (ZMod p)) := by
  have hg := (natDegree_properDivisorProduct_built_le (p := p) (Nat.succ_pos k)).2.trans_lt hn
  have hf : (X^(k+1) - 1 : (ZMod p)[X]).natDegree < n := by
    apply (natDegree_sub_le _ _).trans_lt
    rw [natDegree_X_pow,natDegree_one]; omega
  have hd := properDivisorProduct_row_natDegree_pos (p := p) (h := k+1) (by omega)
  have h := divT_enc hg hf (properDivisorProduct_row_monic _) hd
  rw [← cyclotomicBuilt_eq_divByMonic (Nat.succ_pos k),cyclotomicBuilt_eq] at h
  change divT (tally n,tally p,enc n (properDivisorProduct (cycloTable k) (k+1)),
    enc n (X^(k+1) - 1 : (ZMod p)[X])) = enc n (cyclotomic (k+1) (ZMod p)) at h
  simp only [nextT,tableLenT_cycloTable,properT_enc,powSubT_enc (p := p) _ _ (Nat.succ_pos k),h,clipT_enc]

theorem buildRows_poly : Poly (tableT nextT) :=
  tableT_poly nextT_poly (fun _ _ _ => clipT_length _) (fun _ _ _ => clipT_entry_le _)

#print axioms buildRows_poly
#print axioms nextT_enc
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

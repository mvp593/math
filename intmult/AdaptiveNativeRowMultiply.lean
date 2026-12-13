/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowClip
import AdaptiveNativeRowProd
import AdaptiveNativeRowConv
import AdaptiveNativeRowDot
import AdaptiveNativeRowPow

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {p : ℕ} [Fact p.Prime]

/-- Clip even malformed input (including modulus zero) before the next fold. -/
def mulRow (q : Tally × Tally × Row × Row) := clipT (q.1,q.2.1,convT q)

theorem mulRow_poly : Poly mulRow :=
  ((by fun_prop : Poly (fun q : Tally × Tally × Row × Row => q.1)).pair
    ((by fun_prop : Poly (fun q : Tally × Tally × Row × Row => q.2.1)).pair convT_poly)).compose clipT_poly

theorem mulRow_enc (n : ℕ) (f g : (ZMod p)[X]) :
    mulRow (tally n,tally p,enc n f,enc n g) = enc n (f*g) := by
  have h : convT (tally n,tally p,enc n f,enc n g) = enc n (f*g) := by
    rw [convT_enc_ofFn]
    unfold enc
    congr 1
    funext i
    exact dot_coeff Fact.out f g i.val
  simp only [mulRow,h,clipT_enc]

theorem multiply_poly : Poly (prodT mulRow) :=
  prodT_poly mulRow_poly (fun _ _ _ _ => clipT_length _) (fun _ _ _ _ => clipT_entry_le _)

/-- All prefixes are computed modulo X^n. The coefficient identity up to
n does not require the partial products themselves to have small degree. -/
theorem multiply_enc (n : ℕ) (l : List (ZMod p)[X]) (a : (ZMod p)[X]) :
    prodT mulRow (tally n,tally p,enc n a,l.map (enc n)) = enc n (a * l.prod) := by
  unfold prodT
  induction l generalizing a with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons,List.foldl_cons,List.prod_cons,mulRow_enc,← mul_assoc]
    exact ih _

theorem multiply_list (n : ℕ) (l : List (ZMod p)[X]) :
    prodT mulRow (tally n,tally p,oneT (tally n,tally p),l.map (enc n)) = enc n l.prod := by
  rw [oneT_enc (p := p),multiply_enc,one_mul]

#print axioms multiply_poly
#print axioms multiply_list
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

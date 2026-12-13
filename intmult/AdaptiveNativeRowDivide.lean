/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowPair
import AdaptiveNativeRowQBound
import AdaptiveNativeRowDivRead
import AdaptiveNativeRowInit

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {p : ℕ} [Fact p.Prime]

theorem pairDivStep_poly : Poly pairDivStep :=
  ((by fun_prop : Poly (fun q : Tally × Row × Row × Row => (q.1,q.2.1,q.2.2.1))).compose
    nextRow_poly).pair quotUpdate_poly

def pairDivLoop (q : Tally × Tally × Row × Row × Row) :=
  (fun cur : Row × Row => pairDivStep (q.2.1,q.2.2.1,cur))^[q.1.length] q.2.2.2

theorem pairDivLoop_poly : Poly pairDivLoop := by
  refine rowPairLoop_poly pairDivStep_poly (fun pp d c => nextRow_length pp d c.1)
    (fun pp d c => quotUpdate_length (pp,d,c)) ?_
  rintro pp d ⟨r,a⟩ t (ht|ht)
  · exact (nextRow_bound pp d r t ht).trans (max_le_max_left _ (le_max_left _ _))
  · exact (quotUpdate_bound pp d r a t ht).trans (max_le_max_left _ (le_max_right _ _))

/-- n rounds with the quotient initialized to the zero polynomial. -/
def divT (q : Tally × Tally × Row × Row) :=
  (pairDivLoop (q.1,q.2.1,q.2.2.1,q.2.2.2,zeroT q.1)).2

theorem divT_poly : Poly divT := by
  have ha : Poly (fun q : Tally × Tally × Row × Row => q.1) := by fun_prop
  have hb : Poly (fun q : Tally × Tally × Row × Row => q.2.1) := by fun_prop
  have hc : Poly (fun q : Tally × Tally × Row × Row => q.2.2.1) := by fun_prop
  have hd : Poly (fun q : Tally × Tally × Row × Row => q.2.2.2) := by fun_prop
  exact ((ha.pair (hb.pair (hc.pair (hd.pair (ha.compose zeroT_poly))))).compose
    pairDivLoop_poly).compose Easy.snd.poly

theorem divT_enc {n : ℕ} {g f : (ZMod p)[X]} (hg : g.natDegree < n) (hf : f.natDegree < n)
    (hm : g.Monic) (hd : 0 < g.natDegree) :
    divT (tally n,tally p,enc n g,enc n f) = enc n (f /ₘ g) := by
  simp only [divT,pairDivLoop,tally_length,zeroT_tally_enc (p := p)]
  exact pairDivStep_iterate_snd_eq_enc_divByMonic hg hf hm hd

#print axioms divT_poly
#print axioms divT_enc
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

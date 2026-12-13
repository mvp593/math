/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintZip
import AdaptiveNativeAstraMintCall
import AdaptiveNativeStagePrime
import AdaptiveNativeRouteSwap
import AdaptiveNativeRouteAffine

/-! Canonical record arithmetic, applied by a single physical zip.
The collecting register and the routed query bank use the same ABI. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeFourier.Route NativeLiveFieldStep NativePairLoop.Path
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

structure Duo where
  R : ℕ
  n : ℕ
  p : ℕ
  prime : p.Prime
  odd : p % 2 = 1
  small : p ≤ 2 + R
  x : Fin n → ZMod p
  y : Fin n → ZMod p

namespace Duo
variable (a : Duo)
instance : Fact a.p.Prime := ⟨a.prime⟩

def input := (tally a.p,bornBank a.x,bornBank a.y)
def total := bornBank (a.x + a.y)
def query := bornBank (fun j => (a.x j - a.y j) / 2)

theorem primeCost : Dom R p := ((Dom.const _ 2).add (Dom.base _)).mono small

def record (v : (a : Duo) → Fin a.n → ZMod a.p) (j : Across n) := [born (v j.1 j.2).val]

theorem recordCost (v : (a : Duo) → Fin a.n → ZMod a.p) :
    Dom (fun j : Across n => j.1.R) (fun j => size (record v j)) := by
  have h : Dom (fun j : Across n => j.1.R) (fun j => size (born (v j.1 j.2).val)) := by
    apply domWord
    apply ((primeCost.map Sigma.fst).add (Dom.const _ 1)).mono
    intro j
    exact (AdaptiveNativeStagePrime.born_length_le_clog_add_one _).trans
      (Nat.succ_le_succ ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (ZMod.val_lt _).le))
  exact ((h.add (Dom.const _ 1)).add (Dom.const _ 1)).mono (by intro i; simp only [record,size_cons,size_nil]; omega)

theorem calculate (f : Word × Word × Word → Word) (hf : Poly f)
    (v : (a : Duo) → Fin a.n → ZMod a.p)
    (hv : ∀ a i, f (born a.p,born (a.x i).val,born (a.y i).val) = born (v a i).val) :
    Fast R n input (fun a => bornBank (v a)) := by
  have hx := recordCost x
  have hy := recordCost y
  have hp := domTally primeCost
  refine mapBoth (z := record v) hp hx hy ?_
  let r := localRegime hp (domPair hx hy)
  have h : r.Has (fun j => (tally j.1.p,record x j,record y j)) := Regime.self
  have a := (fpart h).ez easy_chart
  have b := (fpart (spart h)).ez (Iter.leader [])
  have c := (spart (spart h)).ez (Iter.leader [])
  convert single ((a.pair (b.pair c)).thenDo hf) using 1
  funext j; simp only [record,List.headD_cons,tally_length,hv]

theorem plus_task : Fast R n input total := by
  refine calculate _ (fpAdd_poly.compose polyCut) (fun a => a.x + a.y) ?_
  intro a i
  exact cut_fpAdd a.prime.pos (birthValue _) (by rw [birthValue,ZMod.natCast_zmod_val])
    (by rw [birthValue,ZMod.natCast_zmod_val])

theorem query_task : Fast R n input query := by
  refine calculate _ affineT_poly (fun a i => (a.x i - a.y i) / 2) ?_
  intro a i
  exact cut_fpMul_half a.prime.pos (birthValue _) (halfMint_cast_inv a.odd (birthValue _))
    (by rw [zmod_fpSub a.prime.pos (birthValue _),birthValue,birthValue,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val])

#print axioms plus_task
#print axioms query_task
end Duo
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

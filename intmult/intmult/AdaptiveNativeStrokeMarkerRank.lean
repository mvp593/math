/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMarkerFeed
import AdaptiveNativeStrokeIndexWire
import AdaptiveNativeStrokeRankLink

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication Code Carry
open StrokeIndexWire PrepareOrder35 RankLinkSlim37 FunctionOrder
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512

def hitBit (z : Marker × Marker) := if compareMarker z then tally 1 else tally 0

def seek (z : Marker × List Marker) := (trek scanStep (polyPush hitBit z,(),(false,[]))).2

theorem seek_poly : Poly seek := by
  have bit : Poly hitBit := compareMarker_poly.compose
    (Easy.finite (fun b : Bool => if b then tally 1 else tally 0)).poly
  have init : Poly (fun _ : Marker × List Marker => ((),false,([] : Tally))) := by fun_prop
  exact (((Poly.push default default bit).pair init).compose
    (polyTrek scanStep scanStep_poly 6 scanStep_size_le)).sndCompose

private theorem scanRank {A : Type} [DecidableEq A] {enc : A → Marker} (he : Function.Injective enc)
    (x : A) (xs : List A) (t : Tally) :
    (trek scanStep (polyPush hitBit (enc x,xs.map enc),(),(false,t))).2 = tally (rank xs x) ++ t := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih =>
    change (trek scanStep (polyPush hitBit (enc x,ys.map enc),(),
      scanStep ((),(false,t),hitBit (enc x,enc y)))).2 = _
    by_cases h : x = y
    · subst y
      rw [rank_cons_eq,show hitBit (enc x,enc x) = tally 1 by simp only [hitBit,compareMarker_iff,if_true]]
      change (trek scanStep (_,(),(true,t))).2 = _
      rw [trek_scanStep_frozen]; rfl
    · rw [rank_cons_ne h,show hitBit (enc x,enc y) = tally 0 by simp only [hitBit,compareMarker_iff,he.eq_iff,h,if_false]]
      change (trek scanStep (polyPush hitBit (enc x,ys.map enc),(),(false,()::t))).2 = _
      rw [ih]
      simp only [tally,List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]

theorem seek_eq {A : Type} [Fintype A] {xs : List A} (hx : xs.Perm Finset.univ.toList)
    {enc : A → Marker} (he : Function.Injective enc) (x : A) :
    seek (enc x,xs.map enc) = tally ((posEquiv hx).symm x).val := by
  classical
  unfold seek
  rw [scanRank he,List.append_nil,rank_eq_posEquiv_symm_val hx]

#print axioms seek_poly
#print axioms seek_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

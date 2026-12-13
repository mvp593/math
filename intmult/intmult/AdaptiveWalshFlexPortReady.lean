/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreePort
import AdaptiveWalshFlexCutAt
import AdaptiveWalshFlexBridgeAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private axes_split from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 490000
variable {X : Type} {r : Regime X} {k h c : X → ℕ}

theorem slots_at (dim : ∀ i, h i+c i = extentD (k i))
    (hh : r.Has (fun i => tally (h i))) (hc : r.Has (fun i => tally (c i)))
    (hm : r.Has (fun i => tally (p (k i)))) :
    LayoutAt r (n:=fun i => A (k i)) (h:=fun i => h i+h i) (c:=fun i => c i+c i)
      (s:=fun i => p (k i)+p (k i)) (fun i => freeSlots (k i) (h i) (c i) (dim i)) := by
  intro x
  have e (i : X) : A (k i) = (h i+h i)+(c i+c i+(p (k i)+p (k i))) := by
    have z : A (k i) = extentD (k i)+extentD (k i)+(p (k i)+p (k i)) :=
      (axes_eq _).symm.trans (axes_split _ _ _)
    have := dim i; omega
  rw [resize_iff (n:=fun i => A (k i)) (a:=fun i => (h i+h i)+(c i+c i+(p (k i)+p (k i)))) e x,
    parts_iff (n:=fun i => h i+h i) (m:=fun i => c i+c i+(p (k i)+p (k i))) _
      (tallySum hh hh) (tallySum (tallySum hc hc) (tallySum hm hm)),
    parts_iff (n:=fun i => c i+c i) (m:=fun i => p (k i)+p (k i)) _ (tallySum hc hc) (tallySum hm hm)]
  rfl

theorem port_at {P : X → Parent} (b : Environment r P) (out : Bool)
    (u : (i : X) → Cut (extentD (P i).k) (h i) (c i)) (dim : ∀ i, h i+c i = extentD (P i).k)
    (v : (i : X) → WalshFilmLabel (P i).k)
    (axis : ∀ i z, (u i z).2 = 0 → (geo (P i).k).form ((geo (P i).k).vector (v i)) z = 0)
    (j : (i : X) → Fin (p (P i).k+1))
    (hh : r.Has (fun i => tally (h i))) (hc : r.Has (fun i => tally (c i)))
    (hv : r.Has (fun i => Gather.key (v i))) (hj : r.Has (fun i => tally (j i).val))
    (a : CutAt r u) :
    EndAt r (n:=fun i => A (P i).k) (h:=fun i => h i+h i) (c:=fun i => c i+c i)
      (s:=fun i => p (P i).k+p (P i).k)
      (fun i => portEnd (k:=(P i).k) out (u i) (dim i) (v i) (axis i) (j i)) := by
  obtain ⟨hm,_,hd⟩ := sizes b
  have l := outside_at b (fun _ => 0) v (Regime.fixed (tally 0)) hv
  have t := outside_at b j v hj hv
  refine ⟨slots_at (k:=fun i => (P i).k) dim hh hc hm,?_,?_,?_⟩
  · exact regroup_at (m:=fun i => p (P i).k) (n:=fun i => A (P i).k) a hd hh hc hm
      (v:=fun i => outside (k:=(P i).k) 0 (v i)) l out
  · exact regroup_at (m:=fun i => p (P i).k) (n:=fun i => A (P i).k) a hd hh hc hm
      (v:=fun i => outside (k:=(P i).k) (j i) (v i)) t out
  · intro x y hx hy
    exact ⟨((l x).mp hx).1.1.dot ((l y).mp hy).2.1,((t x).mp hx).1.1.dot ((t y).mp hy).2.1⟩

#print axioms port_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

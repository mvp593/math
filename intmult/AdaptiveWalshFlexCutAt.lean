/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexKeysAt
import AdaptiveWalshFlexRegroup

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open private packPair from AdaptiveWalshChargedPlans
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {r : Regime X} {d h c m n : X → ℕ}

def CutAt (r : Regime X) {d h c : X → ℕ} (u : (i : X) → Cut (d i) (h i) (c i)) :=
  ∀ x : (i : X) → Bits (d i), VectorAt r x ↔
    VectorAt r (n:=h) (fun i => (u i (x i)).1) ∧ VectorAt r (n:=c) (fun i => (u i (x i)).2)

theorem CutAt.divide_at {u : (i : X) → Cut (d i) (h i) (c i)} (a : CutAt r u)
    (hd : r.Has (fun i => tally (d i))) (hh : r.Has (fun i => tally (h i)))
    (hc : r.Has (fun i => tally (c i))) :
    CutAt r (d:=fun i => d i+d i) (h:=fun i => h i+h i) (c:=fun i => c i+c i)
      (fun i => divide (u i)) := by
  intro x
  rw [parts_iff (n:=d) (m:=d) _ hd hd,a,a,parts_iff (n:=h) (m:=h) _ hh hh,
    parts_iff (n:=c) (m:=c) _ hc hc]
  simp only [divide,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,LinearEquiv.apply_symm_apply]
  exact and_and_and_comm

theorem flatten_at (x : (i : X) → Physical (d i) (m i)) (out : Bool)
    (hd : r.Has (fun i => tally (d i))) (hm : r.Has (fun i => tally (m i))) :
    PhysicalAt r x ↔ VectorAt r (n:=fun i => d i+d i) (fun i => (flatten _ _ out (x i)).1) ∧
      VectorAt r (n:=fun i => m i+m i) (fun i => (flatten _ _ out (x i)).2) := by
  rw [parts_iff (n:=d) (m:=d) _ hd hd,parts_iff (n:=m) (m:=m) _ hm hm]
  cases out <;> simp only [flatten,LinearEquiv.prodCongr_apply,pair,Bool.false_eq_true,ite_false,ite_true,
    packPair,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  · exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  · exact ⟨fun h => ⟨⟨h.2.1,h.1.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.1.1,h.2.2⟩⟩

theorem regroup_at {u : (i : X) → Cut (d i) (h i) (c i)} (a : CutAt r u)
    (hd : r.Has (fun i => tally (d i))) (hh : r.Has (fun i => tally (h i)))
    (hc : r.Has (fun i => tally (c i))) (hm : r.Has (fun i => tally (m i)))
    {v : (i : X) → Coordinates (n i) (d i) (m i)} (b : Available r v) (out : Bool) :
    LayoutAt r (n:=n) (h:=fun i => h i+h i) (c:=fun i => c i+c i) (s:=fun i => m i+m i)
      (fun i => (v i).trans (regroupFree (m i) out (u i))) := by
  intro x
  rw [b,flatten_at _ out hd hm,a.divide_at hd hh hc]
  exact and_assoc

#print axioms regroup_at
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

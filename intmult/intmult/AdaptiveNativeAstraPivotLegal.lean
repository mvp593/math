/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotInstall

/-! Every coordinate change in the pinned diagram is realized with a
linear number of individual slot calls. Local moves on all endpoint
incidences are genuinely uncharged two-gate scripts. -/
namespace AdaptiveTape.AstraPivot.Compiles
open Gate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ} {hp : 0 < p} {r : Key k hp} (j : Fin m)

theorem shear_ok (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Compiles ⇑(onPair j (Relative.shear g)) 0 := by
  let pull : Reserve p k n →+ Pair n := {
    toFun := fun x => -(g.symm (x,0)).2
    map_zero' := by change -(g.symm 0).2 = 0; simp
    map_add' := fun x y => by rw [show (x+y,(0:Pair n)) = (x,0)+(y,0) by simp,map_add]; simp [add_comm] }
  let post : Pair n →+ Reserve p k n := {
    toFun := fun x => (g (0,x)).1
    map_zero' := by change (g 0).1 = 0; simp
    map_add' := fun x y => by rw [show ((0:Reserve p k n),x+y) = (0,x)+(0,y) by simp,map_add]; rfl }
  exact ⟨[.post j post,.pull j pull],by funext x; simp [onPair,visit,Relative.shear,run,step,pull,post,sub_eq_add_neg],le_rfl⟩

def cap (p k : ℕ) := 15*Fintype.card (Axis p k)+1

structure Legal {c : ZMod n} (m : ℕ) (d : Diagram r c) : Prop where
  common : ∀ j : Fin m, Compiles ⇑(onPair j d.common) (cap p k)
  prep : ∀ i : Pt r, Compiles (m := m) ⇑(onBanks (d.prep i)) (cap p k)

variable [NeZero n] (c : ZMod n) (hc : c * p = 1)

include hc in
theorem legal_make (b : Pin r) : Legal m (b.make c hc) where
  common j := by
    have he : onPair j (b.make c hc).common = (onBanks (Relative.exchange b.project b.idem)).trans
        (onPair j (singleton hp c b.ref.side b.ref.lab)) := by
      rw [← onPair_banks j,onPair_trans]; rfl
    rw [he]
    exact ((banks (m := m) (b.exchanged (R := ZMod n))).thenDo
      (singleton_ok j hp c b.ref.side b.ref.lab)).weaken (by unfold cap; omega)
  prep i := (banks (m := m) (b.prepare i c hc)).weaken (by unfold cap; omega)

include hc in
theorem legal (r : Key k hp) : Legal m (Pin.diagram c r hc) := by
  classical
  unfold Pin.diagram
  split
  · exact legal_make _ _ _
  · rename_i h
    refine ⟨fun j => ?_,fun i => (h ⟨i⟩).elim⟩
    have he : onPair (M := Pair n) (O := Reserve p k n) j (Equiv.refl _) = Equiv.refl _ := by
      apply Equiv.ext; intro x; simp [onPair,visit]
    simp only [he]; exact idle.weaken (Nat.zero_le _)
end
#print axioms legal
#print axioms shear_ok
end AdaptiveTape.AstraPivot.Compiles
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

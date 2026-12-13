/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile

/-! Realize the only backwards dependency in the singleton chart:
install `m.1−m.2` into each marked early slot. Both opposite positions
are unparked, so no empty coordinates are assumed. -/
namespace AdaptiveTape.AstraPivot.Compiles
open Gate
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ} (j : Fin m)

def install (u : Reserve p k n) (x : Addr p k n m) : Addr p k n m :=
  (x.1 + ((x.2.1 j).1 - (x.2.1 j).2) • u,x.2)

theorem install_one (a : Axis p k) (c : ZMod n) : Compiles (install j (c • spike (R := ZMod n) a)) 4 := by
  refine ⟨[.across a,.feedPair j a c,.pair j,.feedPair j a (-c),.pair j,.across a],?_,le_rfl⟩
  funext x; apply Prod.ext
  · funext b; by_cases h : b = a <;> simp [run,step,Q,install,h,spike]
    ring
  · apply Prod.ext
    · simp [run,step,Q,install]
    · funext b; by_cases h : b = a <;> simp [run,step,Q,install,h,spike]

theorem install_all (u : Reserve p k n) : Compiles (install j u) (4*Fintype.card (Axis p k)) := by
  have h (s : Finset (Axis p k)) : Compiles (install j (∑ a ∈ s,u a • spike (R := ZMod n) a)) (4*s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,show install (p := p) (k := k) (n := n) j 0 = id by funext x; simp [install]]
      exact idle
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,mul_add,mul_one]
      rw [show install j (u a • spike (R := ZMod n) a + ∑ b ∈ s,u b • spike (R := ZMod n) b) =
        install j (u a • spike (R := ZMod n) a) ∘ install j (∑ b ∈ s,u b • spike (R := ZMod n) b) by
          funext x; simp only [install,Function.comp_apply,smul_add]; congr 1; abel]
      exact ih.thenDo (install_one j a _)
  have he : (∑ a, u a • spike (R := ZMod n) a : Reserve p k n) = u := by funext i; simp [Finset.sum_apply,spike,mul_ite]
  exact he ▸ h Finset.univ

theorem switch (b : Bool) : Compiles (p := p) (k := k) (n := n)
    (fun x => (x.1,Function.update x.2.1 j (turn b (x.2.1 j)),x.2.2)) 1 := by
  cases b
  · simp only [turn,Bool.cond_false,Function.update_eq_self,Prod.mk.eta]
    exact idle.weaken (by omega)
  · exact one (.pair j)

theorem singleton_ok (hp : 0 < p) (c : ZMod n) (s : Bool) (v : Lbl p k) :
    Compiles ⇑(onPair j (singleton hp c s v)) (4*Fintype.card (Axis p k)+1) := by
  let f := fun x : Addr p k n m => (x.1,Function.update x.2.1 j (turn s (x.2.1 j)),x.2.2)
  let g := step (Gate.pull j (readOut c v).toAddMonoidHom)
  have he : ⇑(onPair j (singleton hp c s v)) = g ∘ (install j (mark v) ∘ f) := by
    funext x
    change (x.1 + inject v (turn s (x.2.1 j)),
      Function.update x.2.1 j (turn s (x.2.1 j) + readOut c v x.1),x.2.2) = _
    have hd : install j (mark v) (f x) = (x.1 + inject v (turn s (x.2.1 j)),(f x).2) := by
      simp [install,f,inject]
    rw [Function.comp_apply,Function.comp_apply,hd]
    simp [g,step,f,readOut_self hp]
  rw [he]
  exact (((switch (p := p) (k := k) (n := n) j s).thenDo (install_all j (mark v))).thenDo
    (one (.pull j (readOut c v).toAddMonoidHom))).weaken (by simp [calls]; omega)
end
#print axioms singleton_ok
#print axioms install_all
end AdaptiveTape.AstraPivot.Compiles
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

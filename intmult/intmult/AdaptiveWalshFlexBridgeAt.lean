/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexKeysAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass Matrix
noncomputable section
set_option maxHeartbeats 520000
variable {X : Type} {r : Regime X} {n h c s : X → ℕ}

namespace FreeEnd
variable {n h c s : ℕ} (u : FreeEnd n h c s)

def costForm : Bilinear n :=
  let proj := LinearMap.fst (ZMod 2) (Bits h) (Bits c × Bits s)
  let freq := proj ∘ₗ u.slots.toLinearMap
  let deltaMap := (proj ∘ₗ (u.alt.toLinearMap - u.base.toLinearMap)) ∘ₗ u.wire.toLinearMap
  (dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ freq deltaMap +
    (u.altPhase + u.refPhase).compl₁₂ u.wire.toLinearMap u.wire.toLinearMap

theorem costForm_apply (x y : Bits n) : u.costForm x y =
    (u.slots x).1 ⬝ᵥ u.delta (u.wire y) +
      (u.altPhase (u.wire x) (u.wire y) + u.refPhase (u.wire x) (u.wire y)) := rfl

theorem diagonal (x : Bits n) : u.cost x = u.costForm x x := (u.costForm_apply x x).symm

def bridgeForm (v : FreeEnd n c h s) := v.costForm + u.costForm.compl₁₂
    (link v u).toLinearMap (link v u).toLinearMap

theorem bridgeForm_apply (v : FreeEnd n c h s) (x y : Bits n) :
    u.bridgeForm v x y = v.costForm x y + u.costForm (link v u x) (link v u y) := rfl

theorem bridge_diag (v : FreeEnd n c h s) (x : Bits n) :
    (bridge v u).phase x = u.bridgeForm v x x := by
  rw [bridgeForm_apply,← diagonal,← diagonal]; rfl
end FreeEnd

theorem EndAt.cost {u : (i : X) → FreeEnd (n i) (h i) (c i) (s i)} (a : EndAt r u)
    {x y : (i : X) → Bits (n i)} (hx : VectorAt r x) (hy : VectorAt r y) :
    BitAt r (fun i => (u i).costForm (x i) (y i)) := by
  have f := ((a.slots _).mp hx).1
  have p := (a.wire _).mp hx
  have q := (a.wire _).mp hy
  obtain ⟨b,d⟩ := a.phases _ _ p q
  have e (x y : ZMod 2) : x-y = x+y := by decide +revert
  simp only [FreeEnd.costForm_apply,ShearBlock.delta,dotProduct_sub,e]
  exact ((f.dot ((a.alt _).mp q).1).add (f.dot ((a.base _).mp q).1)).add (d.add b)

def EndReady (r : Regime X) {n h c s : X → ℕ} (u : (i : X) → FreeEnd (n i) (h i) (c i) (s i)) :=
  ∀ {I : Type} {t : Regime I} (j : I → X), Access t r j →
    EndAt t (n:=fun i => n (j i)) (h:=fun i => h (j i)) (c:=fun i => c (j i)) (s:=fun i => s (j i))
      (fun i => u (j i))

namespace EndReady
variable {u : (i : X) → FreeEnd (n i) (h i) (c i) (s i)} (a : EndReady r u)
include a

theorem front : SignedAt r (n:=n) (fun i => (u i).front) := by
  refine ⟨fun i => (u i).refPhase.compl₁₂ (u i).wire.toLinearMap (u i).wire.toLinearMap,fun _ _ => rfl,?_⟩
  intro I t j g x y hx hy
  have b := a j g
  have p := (b.wire _).mp hx
  exact ⟨p,(b.phases _ _ p ((b.wire _).mp hy)).1⟩

theorem back : SignedAt r (n:=n) (fun i => (u i).back) := by
  refine ⟨fun i => (u i).refPhase,fun _ _ => rfl,?_⟩
  intro I t j g x y hx hy
  have b := a j g
  refine ⟨(b.wire _).mpr ?_,(b.phases _ _ hx hy).1⟩
  simp only [FreeEnd.back,LinearEquiv.apply_symm_apply]; exact hx

theorem bridge {v : (i : X) → FreeEnd (n i) (c i) (h i) (s i)} (b : EndReady r v) :
    SignedAt r (n:=n) (fun i => FreeEnd.bridge (v i) (u i)) := by
  refine ⟨fun i => (u i).bridgeForm (v i),fun i => (u i).bridge_diag (v i),?_⟩
  intro I t j g x y hx hy
  have l := a j g
  have m := b j g
  have p := l.link m hx
  refine ⟨p,?_⟩
  simp only [FreeEnd.bridgeForm_apply]
  exact (m.cost hx hy).add (l.cost p (l.link m hy))

#print axioms front
#print axioms back
#print axioms bridge
end EndReady
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

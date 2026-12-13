/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictAxes

/-! Split each generated rectangle factor around its actual consecutive
recursive calls. Lists are in matrix order, so the right wing runs first. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p axes_eq from AdaptiveWalshSharedPencil
open private chargedPartialOps commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private columnWord sourcePlan_append plan_children from AdaptiveWalshFreeSourceFactor
open private axes_split centerIn centerOut from AdaptiveWalshChargedPlans
noncomputable section
set_option maxHeartbeats 800000

variable {a k : ℕ}

inductive Wing : List (SourceOp a) → Prop where
  | nil : Wing []
  | linear (e : Bits a ≃ₗ[ZMod 2] Bits a) : Wing ((columnWord e).map SourceOp.xor)
  | phase (φ : Bits a → ZMod 2) : Wing [.sign φ]
  | append {l r} : Wing l → Wing r → Wing (l ++ r)

theorem axes_append (l r : List (SourceOp a)) :
    sourceAxes (l ++ r) = sourceAxes r ++ sourceAxes l := by
  simp only [sourceAxes,List.reverse_append,List.filterMap_append]

theorem Wing.empty {l : List (SourceOp a)} (h : Wing l) : sourceAxes l = [] := by
  induction h with
  | nil | phase => rfl
  | linear => simp [sourceAxes,List.filterMap_map]
  | append _ _ h g => rw [axes_append,h,g]; rfl

def Split (l : List (SourceOp a)) : Prop :=
  ∃ out inp, Wing out ∧ Wing inp ∧ l = out ++ (sourceAxes l).reverse.map SourceOp.child ++ inp

theorem around {l r : List (SourceOp a)} (axes : List (Fin a)) (hl : Wing l) (hr : Wing r) :
    Split (l ++ axes.map SourceOp.child ++ r) := by
  refine ⟨l,r,hl,hr,?_⟩
  simp [axes_append,hl.empty,hr.empty,show sourceAxes (axes.map SourceOp.child) = axes.reverse by
    simp [sourceAxes,List.filterMap_map]]

theorem nothing : Split ([] : List (SourceOp a)) := ⟨[],[],.nil,.nil,rfl⟩

theorem Split.enclose {l m r : List (SourceOp a)} (h : Split m) (hl : Wing l) (hr : Wing r) :
    Split (l ++ m ++ r) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  refine ⟨l++u,v++r,.append hl hu,.append hv hr,?_⟩
  rw [axes_append,axes_append,hl.empty,hr.empty,List.nil_append,List.append_nil]
  exact (congrArg (fun t => l ++ t ++ r) e).trans (by simp only [List.append_assoc])

theorem Split.move {b : ℕ} (e : a = b) {l : List (SourceOp a)} (h : Split l) :
    Split (l.map (fun op => cast (congrArg SourceOp e) op)) := by subst b; simpa using h

private theorem partial_split {n r : ℕ} (e : a = n+r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) : Split (chargedPartialOps e out inp) := by
  subst a
  exact around _ (.linear _) (.linear _)

theorem common_split (k : ℕ) : Split (commonOpsAt k) := by
  apply Split.move (axes_eq k)
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  let φ := walshChargedCenterPhase m b (p k)
  exact (partial_split (axes_split m b (p k)) (centerOut m b (p k)) (centerIn m b (p k))).enclose
    (.phase φ) (.phase φ)

def srcOps (f : Rect k) (v : WalshFilmLabel k) : List (SourceOp (A k)) :=
  (generatedSource (p k) f v).map (fun op => cast (congrArg SourceOp (axes_eq k)) op)

def dstOps (f : Rect k) (v : WalshFilmLabel k) : List (SourceOp (A k)) :=
  (generatedTarget (p k) f v).map (fun op => cast (congrArg SourceOp (axes_eq k)) op)

theorem source_split (f : Rect k) (v : WalshFilmLabel k) : Split (srcOps f v) := by
  apply Split.move (axes_eq k)
  rw [generatedSource]
  split
  · unfold concreteSource
    dsimp only
    rw [List.append_assoc _ _ [_]]
    exact around _ (.linear _) (.append (.linear _) (.phase _))
  · exact nothing

theorem target_split (f : Rect k) (v : WalshFilmLabel k) : Split (dstOps f v) := by
  apply Split.move (axes_eq k)
  rw [generatedTarget]
  split
  · unfold concreteTarget
    dsimp only
    rw [← List.append_assoc,← List.append_assoc]
    exact around _ (.append (.phase _) (.linear _)) (.linear _)
  · exact nothing

structure Wings (l : List (SourceOp a)) where
  out : List (SourceOp a)
  inp : List (SourceOp a)
  left : Wing out
  right : Wing inp
  eq : l = out ++ (sourceAxes l).reverse.map SourceOp.child ++ inp

def Split.wings {l : List (SourceOp a)} (h : Split l) : Wings l :=
  ⟨_,_,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2.1,h.choose_spec.choose_spec.2.2⟩

theorem Wings.action {l : List (SourceOp a)} (w : Wings l) (h : ℕ) :
    complexPlan h (sourcePlan w.out) * complexPlan h (fullConversion (sourceAxes l).reverse) *
      complexPlan h (sourcePlan w.inp) = complexPlan h (sourcePlan l) := by
  conv => rhs; rw [w.eq]
  simp only [complexPlan,sourcePlan_append,plan_children,Matrix.map_mul]

#print axioms source_split
#print axioms target_split
#print axioms common_split
#print axioms Wings.action
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

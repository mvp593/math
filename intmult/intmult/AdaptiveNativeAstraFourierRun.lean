/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPaths
import AdaptiveNativeAstraFourierSwaps

/-! Native diagonal law, for the full **executable** pencil-order product.
Each term acts on the actual unspectral bank, including all spectator
indices. The spectral readouts are never used to define the predictor. -/
namespace AdaptiveTape.NativeFourier.Pencil
open NativeMatch NativeCycle NativeSite NativeLarge NativePairLoop.Path
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 1200000
variable (a : Slice) (D : Swaps a.m a.S)

/-- Pull one routed copy at fixed prefix/clock. -/
def route (j : Fin a.m) : Module.End (ZMod a.p) (Data a) where
  toFun y z := let e := (finProdFinEquiv (m := outer a) (n := a.S)).symm z
               y (finProdFinEquiv (e.1,D.Q j e.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem route_at (j : Fin a.m) (y : Data a) (r : Fin (outer a)) (d : Fin a.S) :
    route a D j y (finProdFinEquiv (r,d)) = y (finProdFinEquiv (r,D.Q j d)) := by
  simp only [route,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

/-- Query zero supplies the input to the actual A₀ paths; a positive
query supplies the affine indicator, NOT the raw swapped stream. -/
def query : ℕ → Module.End (ZMod a.p) (Data a)
  | 0 => 1
  | j+1 => if h : j < a.m then (2 : ZMod a.p)⁻¹ • (1 - route a D ⟨j,h⟩) else 0

theorem query_at (j : Fin a.m) (y : Data a) (r : Fin (outer a)) (d : Fin a.S) :
    query a D (j.val+1) y (finProdFinEquiv (r,d)) =
      (y (finProdFinEquiv (r,d)) - y (finProdFinEquiv (r,D.Q j d))) / 2 := by
  erw [query,dite_eq_left j.isLt,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
    Pi.smul_apply,Pi.sub_apply,route_at,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem observe_route (j : Fin a.m) (d : Fin a.S) (y : Data a) :
    watch a (D.read d) (route a D j y) = (-1 : ZMod a.p) ^ (D.sign d j).val • watch a (D.read d) y := by
  change observe (outer a) (D.read d) (route a D j y) =
    (-1 : ZMod a.p) ^ (D.sign d j).val • observe (outer a) (D.read d) y
  funext z
  obtain ⟨⟨r,e⟩,rfl⟩ := finProdFinEquiv.surjective z
  erw [observe_at,Pi.smul_apply,observe_at,smul_eq_mul]
  have he : stripe (route a D j y) r = stripe y r ∘ D.Q j := funext (route_at a D j y r)
  rw [he,D.read_query]

theorem observe_query (q : ℕ) (hq : q < a.m+1) (d : Fin a.S) (y : Data a) :
    watch a (D.read d) (query a D q y) =
      Formula.termVal (affineQuery (signField (K := ZMod a.p) (D.sign d))) q • watch a (D.read d) y := by
  cases q with
  | zero => simp [query,Formula.termVal]
  | succ j =>
    have h := Nat.lt_of_succ_lt_succ hq
    have e := signField_pos (K := ZMod a.p) (D.sign d) ⟨j,h⟩
    simp only [Formula.termVal,Nat.succ_ne_zero,ite_false,affineQuery_apply,e]
    rw [query,dite_eq_left h,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
      map_smul,map_sub,observe_route,div_eq_mul_inv,mul_comm, mul_smul,sub_smul,one_smul]

/-- A stage aggregates exactly the m+1 query outputs on the same bank. -/
def stage (w s : ℕ) : Module.End (ZMod a.p) (Data a) :=
  ∑ q ∈ Finset.range (a.m+1), coeff a w s q * query a D q

theorem stage_apply (w s : ℕ) (y : Data a) :
    stage a D w s y = ∑ q ∈ Finset.range (a.m+1),
      evalPaths (tokAct (M := a.p) a.layout.compiler.emit w) (query a D q y) (a.tree.paths s q) := by
  rw [stage,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem observe_stage (w s : ℕ) (hs : s < a.tree.stageLen) (d : Fin a.S) (y : Data a) :
    watch a (D.read d) (stage a D w s y) =
    NativeMatch.action a.layout.compiler w a.m (affineQuery (signField (K := ZMod a.p) (D.sign d)))
      a.tree s (watch a (D.read d) y) := by
  rw [stage,LinearMap.sum_apply,map_sum,NativeMatch.action,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q h => ?_
  have hq := Finset.mem_range.mp h
  rw [Module.End.mul_apply, observe_coeff _ _ _ _ hs hq, observe_query _ _ _ hq, map_smul,
    LinearMap.smul_apply]
  rfl

/-- Execution order is increasing s (hence the reversed product). -/
def run (w : ℕ) : Module.End (ZMod a.p) (Data a) :=
  ((List.range a.tree.stageLen).map (stage a D w)).reverse.prod

def value (sign : Fin a.m → ZMod 2) : ℤ :=
  binaryPredictorValue ((a.start : ZMod 2) - ∑ j, a.β j)
    (shiftedCount sign a.β) a.start (largeG a.m)

theorem observe_run (w : ℕ) (two : (2 : ZMod a.p) ≠ 0) (d : Fin a.S) (y : Data a) :
    watch a (D.read d) (run a D w y) = (value a (D.sign d) : ZMod a.p) • watch a (D.read d) y := by
  let F := NativeMatch.action a.layout.compiler w a.m
    (affineQuery (signField (K := ZMod a.p) (D.sign d))) a.tree
  have roll (l : List ℕ) (h : ∀ s ∈ l, s < a.tree.stageLen) (x : Data a) :
      watch a (D.read d) ((l.map (stage a D w)).reverse.prod x) =
        (l.map F).reverse.prod (watch a (D.read d) x) := by
    induction l generalizing x with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton,Module.End.mul_apply]
      rw [ih (fun t ht => h t (List.mem_cons_of_mem s ht)),observe_stage _ _ _ _ (h _ (by simp))]
  have hp : (physical a w (D.sign d)).reverse.prod =
      (value a (D.sign d) : ZMod a.p) • (1 : Module.End (ZMod a.p) (Data a)) := by
    have H := compiled_cycle a w (D.sign d) two [] (physical a w (D.sign d)) rfl
    rw [List.append_nil] at H
    exact H
  rw [run,roll _ (fun _ h => List.mem_range.mp h)]
  change (physical a w (D.sign d)).reverse.prod _ = _
  rw [hp,LinearMap.smul_apply,Module.End.one_apply]

theorem read_run (w : ℕ) (two : (2 : ZMod a.p) ≠ 0) (r : Fin (outer a)) (d : Fin a.S) (y : Data a) :
    D.read d (stripe (M := outer a) (run a D w y) r) =
      (value a (D.sign d) : ZMod a.p) * D.read d (stripe y r) := by
  have h := congrFun (observe_run a D w two d y) (finProdFinEquiv (r,d))
  change observe (outer a) (D.read d) (run a D w y) (finProdFinEquiv (r,d)) =
    (value a (D.sign d) : ZMod a.p) * observe (outer a) (D.read d) y (finProdFinEquiv (r,d)) at h
  erw [observe_at,observe_at] at h
  exact h

#print axioms stage_apply
#print axioms read_run
end
end AdaptiveTape.NativeFourier.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

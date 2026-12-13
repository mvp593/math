/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFilmRequestCount
import AdaptiveWalshFreeRequests
import AdaptiveWalshVisitTag

/-! Numeric child-axis words of the actual predictor, before rank erasure.
A factor's chart permutations and signs are skipped, not its prefix children.
In particular one `2j`-axis factor is a *single descending* list, not two
copies of a `j`-axis list. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open scoped Classical
open private p queries_eq axes_eq from AdaptiveWalshSharedPencil
open private chargedPartialOps commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private prefixAxes from AdaptiveWalshFreeSourceFactor
open private axes axes_split centerIn centerOut from AdaptiveWalshChargedPlans
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section

abbrev Rect (k : ℕ) := FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)
abbrev Lane (k : ℕ) := WalshFilmLabel k × Fin (walshShiftCount k)
abbrev Geom (k : ℕ) := walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)

def srcRank {k : ℕ} (f : Rect k) := Module.finrank (ZMod 2) ((Geom k).targetSpan f.val)
def dstRank {k : ℕ} (f : Rect k) :=
  Module.finrank (ZMod 2) (((Geom k).targetSpan f.val).orthogonalBilin (Geom k).form)

def down (t : Tally) := (Iter.lineup t).reverse

def axisWord {a : ℕ} (xs : List (SourceOp a)) := (sourceAxes xs).map fun i => tally i.val

private theorem axisWord_cast {a b : ℕ} (e : a = b) (xs : List (SourceOp a)) :
    axisWord (xs.map (fun op => cast (congrArg SourceOp e) op)) = axisWord xs := by
  subst b; simp

private theorem axisWord_append {a : ℕ} (xs ys : List (SourceOp a)) :
    axisWord (xs ++ ys) = axisWord ys ++ axisWord xs := by
  simp only [axisWord,sourceAxes,List.reverse_append,List.filterMap_append,List.map_append]

private theorem axisWord_xors {a : ℕ} (xs : List (Fin a × Fin a)) :
    axisWord (xs.map SourceOp.xor) = [] := by
  simp [axisWord,sourceAxes,List.filterMap_map]

private theorem axisWord_sign {a : ℕ} (φ : Bits a → ZMod 2) :
    axisWord [SourceOp.sign φ] = [] := rfl

private theorem axisWord_prefix {a n : ℕ} (h : n ≤ a) :
    axisWord ((prefixAxes a n h).map SourceOp.child) = down (tally n) := by
  simp [axisWord,sourceAxes,prefixAxes,down,List.ofFn_eq_map,Function.comp_def]

private theorem axisWord_partial {a n r : ℕ} (e : a = n+r)
    (out inp : Bits a ≃ₗ[ZMod 2] Bits n × Bits r) :
    axisWord (chargedPartialOps e out inp) = down (tally n) := by
  subst a
  simp only [chargedPartialOps,axisWord_append,axisWord_xors,List.nil_append,List.append_nil]
  exact axisWord_prefix (Nat.le_add_right n r)

theorem charged_axes (k : ℕ) : axisWord (commonOpsAt k) = down (tally (2 * (Geom k).D)) := by
  rw [commonOpsAt,axisWord_cast (axes_eq k),chargedCommonOps]
  let m := walshHalfLabels k
  let a := walshAlphabetExponent k
  let u := p k
  let chirp : SourceOp (axes m a u) := .sign (walshChargedCenterPhase m a u)
  change axisWord ([chirp] ++ (chargedPartialOps (axes_split m a u) (centerOut m a u) (centerIn m a u) ++ [chirp])) = _
  rw [axisWord_append,axisWord_append,show axisWord [chirp] = [] from rfl,axisWord_partial,List.nil_append,List.append_nil,two_mul]
  rfl

theorem source_axes {k : ℕ} (f : Rect k) (w : WalshFilmLabel k) :
    ((generatedSourceAxes f w).map fun a => tally a.val) =
      if w ∈ bitSources f.val then down (tally (2 * srcRank f)) else [] := by
  change axisWord _ = _
  rw [axisWord_cast (axes_eq k),generatedSource]
  split_ifs
  · unfold concreteSource
    dsimp only
    simp only [axisWord_append,axisWord_sign,axisWord_prefix,axisWord_xors,
      List.nil_append,List.append_nil,two_mul]; rfl
  · rfl

theorem target_axes {k : ℕ} (f : Rect k) (w : WalshFilmLabel k) :
    ((generatedTargetAxes f w).map fun a => tally a.val) =
      if w ∈ bitTargets f.val then down (tally (2 * dstRank f)) else [] := by
  change axisWord _ = _
  rw [axisWord_cast (axes_eq k),generatedTarget]
  split_ifs
  · unfold concreteTarget
    dsimp only
    simp only [axisWord_append,axisWord_sign,axisWord_prefix,axisWord_xors,
      List.nil_append,List.append_nil,two_mul]; rfl
  · rfl

private theorem tuple_zero {q : ℕ} (n : ℕ) (w : Fin n → Fin q) (h : ∀ i, (w i).val = 0) :
    (walshTupleIndex q n w).val = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w (Fin.last n)).val + q * (walshTupleIndex q n (fun i => w i.castSucc)).val = 0
    rw [h,ih _ (fun _ => h _),mul_zero,zero_add]

@[simp] theorem scratch_role (k : ℕ) (b : Fin (walshShiftCount k)) :
    (role (scratchLabel k) b).val = b.val := by
  have zero : (label k (scratchLabel k)).val = 0 := by
    apply tuple_zero
    intro i
    apply tuple_zero
    intro j
    rfl
  rw [role_val,zero,zero_mul,zero_add]

#print axioms charged_axes
#print axioms source_axes
#print axioms target_axes
#print axioms scratch_role
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSplitPost
import AdaptiveNativeStrokePostAxes

/-! Decomposition of a post on an arbitrary linear map into actual
single-digit, single-axis targeted gates, in rank order.

For `g : Pair (2^f) →ₗ[ZMod (2^f)] Reserve p k (2^f)`, let `addHom g`
be its underlying additive hom.  `StrokePostAxes` decomposes
`Gate.post j (addHom g)` over the rank-ordered axes
`StrokeScript.axes p k` into per-axis singleton posts `target a (addHom g)`;
that target is exactly `StrokeSplitPost.homAxis g a`, whose gate is
`StrokeSplitPost.targetedGate g a j`; and `StrokeSplitPost` splits each
targeted gate into the two single-digit gates
`gatePostLeft j a (coeffL g a)` (coefficient at `(1,0)`, reading only
`(x.2.1 j).1`) and `gateRight j a (coeffR g a)` (coefficient at `(0,1)`,
reading only `(x.2.1 j).2`), both at the single reserve axis `a`.

Flattening those pairs along the rank-ordered axes list (hence keeping
rank order: axis block for `axes[0]`, then `axes[1]`, ...) gives an actual
list `decomp j g` of `2 * width p k` single-digit, single-axis gates with

  `(Gate.post j (addHom g)).step x = Gate.run (decomp j g) x`,
  `Gate.trace (decomp j g) = []`,  `(decomp j g).length = 2 * width p k`.

All parameters `p k f m`, `j` and `g` vary; nothing is hardcoded. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePostDecomp
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokePostAxes
open AdaptiveTape.NativeSite.AstraMint.StrokeSplitPost
open AdaptiveTape.NativeSite.AstraMint.StrokePostLeft
open AdaptiveTape.NativeSite.AstraMint.StrokePostRight
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m : ℕ}
variable (g : Pair (2 ^ f) →ₗ[ZMod (2 ^ f)] Reserve p k (2 ^ f))

/-- The additive hom underlying an arbitrary linear map `g`. -/
def addHom : Pair (2 ^ f) →+ Reserve p k (2 ^ f) where
  toFun z := g z
  map_zero' := map_zero g
  map_add' := map_add g

theorem addHom_apply (z : Pair (2 ^ f)) : addHom g z = g z := rfl

/-- The two single-digit, single-axis gates for axis `a`: first the
`(1,0)`-coefficient left gate, then the `(0,1)`-coefficient right gate
(the order between them is immaterial, as in `StrokeSplitPost`). -/
def pairGates (j : Fin m) (a : AstraPivot.Axis p k) : List (Gate p k (2 ^ f) m) :=
  [gatePostLeft j a (coeffL g a), gateRight j a (coeffR g a)]

/-- The actual flattened list: per-axis pairs along the rank-ordered
axes `StrokeScript.axes p k`, so rank order is kept. -/
def decomp (j : Fin m) : List (Gate p k (2 ^ f) m) :=
  (StrokeScript.axes p k).flatMap (pairGates g j)

/-- The per-axis target of the additive post is the `homAxis` of the
linear map: both are `z ↦ (g z a) • spike a`. -/
theorem target_addHom_eq_homAxis (a : AstraPivot.Axis p k) :
    target a (addHom g) = homAxis g a :=
  AddMonoidHom.ext fun z => rfl

/-- The rank-ordered singleton posts of `StrokePostAxes` are exactly
the targeted gates of `StrokeSplitPost`. -/
theorem postAxes_eq_map_targeted (j : Fin m) :
    postAxes j (addHom g) =
      (StrokeScript.axes p k).map fun a => targetedGate g a j := by
  unfold postAxes
  congr 1

/-- Running targeted gates along a list of axes equals running the
flattened per-axis single-digit pairs (`Gate.run_append` plus the
split `targetedGate_step_eq_run` at each cons step). -/
theorem run_map_targeted_eq_run_flatMap (l : List (AstraPivot.Axis p k))
    (j : Fin m) (x : Addr p k (2 ^ f) m) :
    Gate.run (l.map fun a => targetedGate g a j) x =
      Gate.run (l.flatMap (pairGates g j)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have hstep := targetedGate_step_eq_run g a j x
    calc Gate.run ((targetedGate g a j) :: l.map fun a => targetedGate g a j) x
        = Gate.run (l.map fun a => targetedGate g a j)
            ((targetedGate g a j).step x) := rfl
      _ = Gate.run (l.map fun a => targetedGate g a j)
            (Gate.run (pairGates g j a) x) := by rw [hstep]; rfl
      _ = Gate.run (l.flatMap (pairGates g j)) (Gate.run (pairGates g j a) x) :=
          ih _
      _ = Gate.run (pairGates g j a ++ l.flatMap (pairGates g j)) x := by
          rw [Gate.run_append]
      _ = Gate.run ((a :: l).flatMap (pairGates g j)) x := rfl

/-- Main run theorem: the post on the arbitrary linear map `g` equals,
on actual addresses, `Gate.run` of the flattened single-digit,
single-axis targeted gates in rank order. -/
theorem post_step_eq_run_decomp (j : Fin m) (x : Addr p k (2 ^ f) m) :
    (Gate.post j (addHom g)).step x = Gate.run (decomp g j) x := by
  calc (Gate.post j (addHom g)).step x
      = Gate.run (postAxes j (addHom g)) x := post_eq_run_postAxes j (addHom g) x
    _ = Gate.run ((StrokeScript.axes p k).map fun a => targetedGate g a j) x := by
        rw [postAxes_eq_map_targeted]
    _ = Gate.run (decomp g j) x := run_map_targeted_eq_run_flatMap g _ j x

/-- Function-level corollary. -/
theorem post_step_eq_run_decomp_fun (j : Fin m) :
    (Gate.post j (addHom g)).step = fun x => Gate.run (decomp g j) x :=
  funext (post_step_eq_run_decomp g j)

/-- Every gate in a per-axis pair is call-free. -/
theorem pairGates_trace (j : Fin m) (a : AstraPivot.Axis p k) :
    Gate.trace (pairGates g j a) = [] := rfl

/-- Trace of the flattened decomposition over any axis list is nil:
every constituent gate is a `Gate.post`, hence uncharged. -/
theorem trace_flatMap_pairGates (l : List (AstraPivot.Axis p k)) (j : Fin m) :
    Gate.trace (l.flatMap (pairGates g j)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Gate.trace (pairGates g j a ++ l.flatMap (pairGates g j)) = []
    rw [Gate.trace_append, pairGates_trace, ih]
    rfl

/-- Trace theorem for the decomposition. -/
theorem decomp_trace (j : Fin m) : Gate.trace (decomp g j) = [] :=
  trace_flatMap_pairGates g _ j

theorem decomp_trace_length (j : Fin m) : (Gate.trace (decomp g j)).length = 0 := by
  rw [decomp_trace]; rfl

/-- Length of any per-axis pair flattening is twice the list length. -/
theorem flatMap_pairGates_length (l : List (AstraPivot.Axis p k)) (j : Fin m) :
    (l.flatMap (pairGates g j)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((pairGates g j a) ++ l.flatMap (pairGates g j)).length = _
    rw [List.length_append, ih]
    simp only [pairGates, List.length_cons, List.length_nil]
    ring

/-- Length theorem: the decomposition has exactly two single-digit
gates per reserve axis, in rank order. -/
theorem decomp_length (j : Fin m) :
    (decomp g j).length = 2 * StrokeScript.width p k := by
  unfold decomp
  rw [flatMap_pairGates_length, axes_length]

/-- Packaged as a `StrokeScript.Script` at zero tariff. -/
def script (j : Fin m) :
    StrokeScript.Script (Gate.post j (addHom g)).step 0 (2 * StrokeScript.width p k) :=
  ⟨decomp g j,
    funext fun x => (post_step_eq_run_decomp g j x).symm,
    by rw [decomp_trace_length],
    by rw [decomp_length]⟩

#print axioms post_step_eq_run_decomp
#print axioms post_step_eq_run_decomp_fun
#print axioms decomp_trace
#print axioms decomp_length
#print axioms script
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostDecomp
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

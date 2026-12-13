/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScript

/-! Rank-ordered per-axis decomposition of `Gate.post j g`.

Replaces the `Finset.univ.toList` fold of slim14/sign by the physical
tape order `StrokeScript.axes p k = List.ofFn (axisIndex p k).symm`.
For arbitrary additive `g : Pair (2^f) →+ Reserve p k (2^f)`, let
`target a g` be the hom `fun z => g z a • spike a`, keeping only axis
`a` of the output reserve.  The list `postAxes j g` runs the targeted
gates `Gate.post j (target a g)` in rank order, one per reserve axis.
Each targeted gate reads only the pair slot `x.2.1 j` (untouched by
targeted gates) and adds its spike contribution to the right reserve,
so list induction gives

  `run (postAxes j g) x = (x.1, x.2.1, x.2.2 + ∑ a ∈ axes, (g (x.2.1 j) a) • spike a)`,

and the rank-ordered list sum over all axes is `g (x.2.1 j)` pointwise,
hence the fold equals exactly `(Gate.post j g).step x`.  Every
`Gate.post` is uncharged, so the trace is nil, and the length is the
axis card `StrokeScript.width p k`.  All parameters `p k f m` vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePostAxes
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m : ℕ}

/-- The one-axis restriction of an arbitrary post hom: only axis `a`
of the right reserve is targeted, with coefficient `g z a`. -/
def target (a : AstraPivot.Axis p k) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    Pair (2^f) →+ Reserve p k (2^f) where
  toFun z := (g z a) • spike a
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [AddMonoidHom.map_add, Pi.add_apply, add_smul]

theorem target_apply (a : AstraPivot.Axis p k) (g : Pair (2^f) →+ Reserve p k (2^f))
    (z : Pair (2^f)) : target a g z = (g z a) • spike a := rfl

/-- The targeted gate acts on an actual address by updating only the
`a`-coordinate of the right reserve, by `g (x.2.1 j) a`. -/
theorem postTarget_step (j : Fin m) (a : AstraPivot.Axis p k)
    (g : Pair (2^f) →+ Reserve p k (2^f)) (x : Addr p k (2^f) m) :
    (Gate.post j (target a g)).step x =
      (x.1, x.2.1, Function.update x.2.2 a (x.2.2 a + g (x.2.1 j) a)) := by
  simp only [Gate.step, target_apply, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [spike, e]

/-- The spike expansion of a reserve element over the univ finset:
every reserve word is the sum of its one-axis spike multiples. -/
theorem reserve_eq_sum_spike (y : Reserve p k (2^f)) :
    (∑ a, (y a) • spike (R := ZMod (2^f)) a : Reserve p k (2^f)) = y := by
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spike]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    rw [if_neg (fun h => ha h.symm), mul_zero]
  · simp

/-- A nodup list's mapped sum is its sum over `toFinset`. -/
theorem list_sum_map_toFinset {ι β : Type*} [DecidableEq ι] [AddCommMonoid β]
    (l : List ι) (hnd : l.Nodup) (φ : ι → β) :
    (l.map φ).sum = ∑ a ∈ l.toFinset, φ a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.sum_cons, ih hl, List.toFinset_cons,
      Finset.sum_insert (by simpa using ha)]

/-- The rank-ordered axes list covers every axis exactly once. -/
theorem axes_toFinset : (StrokeScript.axes p k).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun a => by
    simpa using StrokeScript.full (p := p) (k := k) a

/-- The rank-ordered list sum of spike multiples is the reserve word. -/
theorem reserve_eq_list_sum_spike (y : Reserve p k (2^f)) :
    ((StrokeScript.axes p k).map fun a => (y a) • spike (R := ZMod (2^f)) a).sum = y := by
  rw [list_sum_map_toFinset _ (StrokeScript.unique p k), axes_toFinset]
  exact reserve_eq_sum_spike y

/-- The ordered list of targeted post gates, one per reserve axis, in
rank order `StrokeScript.axes p k` (no `Finset.toList`). -/
def postAxes (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    List (Gate p k (2^f) m) :=
  (StrokeScript.axes p k).map fun a => Gate.post j (target a g)

/-- Running targeted post gates along an arbitrary list of axes adds
the corresponding list sum of spike contributions to the right
reserve; the left reserve and the pair slots are untouched. -/
theorem run_map_postTarget (l : List (AstraPivot.Axis p k)) (j : Fin m)
    (g : Pair (2^f) →+ Reserve p k (2^f)) (x : Addr p k (2^f) m) :
    Gate.run (l.map fun a => Gate.post j (target a g)) x =
      (x.1, x.2.1, x.2.2 + (l.map fun a => (g (x.2.1 j) a) • spike a).sum) := by
  induction l generalizing x with
  | nil => simp [Gate.run]
  | cons a l ih =>
    have hstep : (Gate.post j (target a g)).step x =
        (x.1, x.2.1, x.2.2 + (g (x.2.1 j) a) • spike a) := rfl
    calc Gate.run (((Gate.post j (target a g)) :: l.map fun a => Gate.post j (target a g))) x
        = Gate.run (l.map fun a => Gate.post j (target a g))
            ((Gate.post j (target a g)).step x) := rfl
      _ = (x.1, x.2.1,
            x.2.2 + (g (x.2.1 j) a) • spike a +
              ((l.map fun a => (g (x.2.1 j) a) • spike a).sum)) := by
          rw [hstep, ih]
      _ = (x.1, x.2.1, x.2.2 + (((g (x.2.1 j) a) • spike a) ::
            (l.map fun a => (g (x.2.1 j) a) • spike a)).sum) := by
          simp only [List.sum_cons, add_assoc]

/-- Main theorem: `(Gate.post j g).step` equals, on actual addresses,
`Gate.run` of its per-axis singleton posts in rank order. -/
theorem post_eq_run_postAxes (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f))
    (x : Addr p k (2^f) m) :
    (Gate.post j g).step x = Gate.run (postAxes j g) x := by
  unfold postAxes
  rw [run_map_postTarget, reserve_eq_list_sum_spike]
  rfl

/-- Function-level corollary. -/
theorem post_step_eq_run_postAxes (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    (Gate.post j g).step = fun x => Gate.run (postAxes j g) x :=
  funext (post_eq_run_postAxes j g)

/-- Every `Gate.post` is uncharged, so the whole trace is nil. -/
theorem postAxes_trace (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    Gate.trace (postAxes j g) = [] := by
  have h : ∀ l : List (AstraPivot.Axis p k),
      Gate.trace (l.map fun a => Gate.post j (target a g)) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show Gate.trace ((Gate.post j (target a g)) :: l.map fun a => Gate.post j (target a g)) = []
      have htrace : Gate.trace ((Gate.post j (target a g)) ::
          l.map fun a => Gate.post j (target a g)) =
          (Gate.post j (target a g)).calls ++
            Gate.trace (l.map fun a => Gate.post j (target a g)) := rfl
      rw [htrace, ih]
      rfl
  exact h _

theorem postAxes_trace_length (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    (Gate.trace (postAxes j g)).length = 0 := by
  rw [postAxes_trace]; rfl

/-- The rank-ordered axes list has length the axis card. -/
theorem axes_length : (StrokeScript.axes p k).length = StrokeScript.width p k := by
  have h := Fintype.card_congr (AstraPivot.axisIndex p k)
  simp [StrokeScript.axes, StrokeScript.width, h]

/-- Length of the decomposition is exactly the axis card. -/
theorem postAxes_length (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    (postAxes j g).length = StrokeScript.width p k := by
  simp [postAxes, axes_length]

/-- Packaged as a `StrokeScript.Script` at zero tariff. -/
def script (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    StrokeScript.Script (Gate.post j g).step 0 (StrokeScript.width p k) :=
  ⟨postAxes j g,
    funext fun x => (post_eq_run_postAxes j g x).symm,
    by rw [postAxes_trace_length],
    by rw [postAxes_length]⟩

#print axioms postTarget_step
#print axioms reserve_eq_sum_spike
#print axioms reserve_eq_list_sum_spike
#print axioms post_eq_run_postAxes
#print axioms post_step_eq_run_postAxes
#print axioms postAxes_trace
#print axioms postAxes_length
#print axioms script
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostAxes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

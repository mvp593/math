/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShear
import AdaptiveNativeAstraPivotPosition

/-! # Decomposition of a `Gate.pull` into single-axis single-digit gates

For any additive hom `g : Reserve p k n →+ Pair n` (in particular
`StrokeShear.pullHom e` for a shear equiv `e`), the single gate
`Gate.pull j g` is decomposed into a list of pull gates each reading
exactly one reserve axis `a` and exactly one component (`false`/`true`)
of the pair value, with scalar coefficient `(g (spike a)).1` resp.
`(g (spike a)).2`.  Axes are ordered by their `Fin` range rank via
`axisIndex`, i.e. `(List.finRange (hammingReserve p k)).map
(axisIndex p k).symm`, not by `Finset.toList`.  All of `p k n m` vary;
no earlier reserve-only gather is reused (the target here is the pair
slot `j`, not a reserve coordinate). -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeGatherFold
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint.StrokeShear
open OAI.Computability.NearSquareRoot.Interchange

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k n m : ℕ}

/-- One component of a pair value: `false` keeps `.1`, `true` keeps `.2`. -/
def compPair (u : Pair n) : Bool → Pair n
  | false => (u.1, 0)
  | true => (0, u.2)

/-- The single-axis, single-component hom read by one digit gate:
`y ↦ (y a) • compPair (g (spike a)) b`.  Its scalar coefficient is
exactly `(g (spike a)).1` for `b = false` and `(g (spike a)).2` for
`b = true`, applied to the single axis digit `y a`. -/
def axisHom (g : Reserve p k n →+ Pair n) (a : Axis p k) (b : Bool) :
    Reserve p k n →+ Pair n where
  toFun := fun y => y a • compPair (g (spike (R := ZMod n) a)) b
  map_zero' := by simp
  map_add' := fun y z => by simp [add_smul, Pi.add_apply]

theorem axisHom_apply (g : Reserve p k n →+ Pair n) (a : Axis p k) (b : Bool)
    (y : Reserve p k n) :
    axisHom g a b y = y a • compPair (g (spike (R := ZMod n) a)) b := rfl

/-- The two digit gates for one axis, in component order. -/
def axisGates (j : Fin m) (g : Reserve p k n →+ Pair n) (a : Axis p k) :
    List (Gate p k n m) :=
  [.pull j (axisHom g a false), .pull j (axisHom g a true)]

/-- The fold of digit gates over an axis list. -/
def foldList (j : Fin m) (g : Reserve p k n →+ Pair n) (L : List (Axis p k)) :
    List (Gate p k n m) :=
  L.flatMap (axisGates j g)

/-- Axes in `Fin` range rank order via `axisIndex`. -/
def axesRank (p k : ℕ) : List (Axis p k) :=
  (List.finRange (hammingReserve p k)).map (axisIndex p k).symm

theorem axesRank_nodup (p k : ℕ) : (axesRank p k).Nodup := by
  show ((List.finRange (hammingReserve p k)).map (axisIndex p k).symm).Nodup
  exact List.Nodup.map (fun a b h => (axisIndex p k).symm.injective h)
    (List.nodup_finRange _)

theorem axesRank_full (p k : ℕ) : ∀ a : Axis p k, a ∈ axesRank p k := by
  intro a
  show a ∈ (List.finRange (hammingReserve p k)).map (axisIndex p k).symm
  apply List.mem_map.mpr
  exact ⟨axisIndex p k a, List.mem_finRange _, by simp⟩

theorem axesRank_length (p k : ℕ) :
    (axesRank p k).length = hammingReserve p k := by
  simp [axesRank]

/-- One axis block adds `(x.1 a) • g (spike a)` to pair slot `j`. -/
theorem axisGates_run (j : Fin m) (g : Reserve p k n →+ Pair n) (a : Axis p k)
    (x : Addr p k n m) :
    Gate.run (axisGates j g a) x =
      (x.1, Function.update x.2.1 j (x.2.1 j + x.1 a • g (spike (R := ZMod n) a)), x.2.2) := by
  have hpair : ∀ s : Pair n, ∀ c : ZMod n,
      (s + c • compPair (g (spike (R := ZMod n) a)) false) +
          c • compPair (g (spike (R := ZMod n) a)) true =
        s + c • g (spike (R := ZMod n) a) := by
    intro s c
    apply Prod.ext <;> simp [compPair, smul_eq_mul, add_assoc]
  have hrun : Gate.run [Gate.pull j (axisHom g a false),
        Gate.pull j (axisHom g a true)] x =
      (x.1, Function.update x.2.1 j
        ((x.2.1 j + x.1 a • compPair (g (spike (R := ZMod n) a)) false) +
          x.1 a • compPair (g (spike (R := ZMod n) a)) true), x.2.2) := by
    show Gate.step (Gate.pull j (axisHom g a true))
        (Gate.step (Gate.pull j (axisHom g a false)) x) = _
    simp only [Gate.step, axisHom_apply, Function.update_self, Function.update_idem]
  rw [axisGates, hrun, hpair]

/-- Gate-run of the fold over a list: slot `j` gains the list sum of
single-axis contributions. -/
theorem foldList_run (j : Fin m) (g : Reserve p k n →+ Pair n) :
    ∀ (L : List (Axis p k)) (x : Addr p k n m),
      Gate.run (foldList j g L) x =
        (x.1, Function.update x.2.1 j
          (x.2.1 j + (L.map (fun a => x.1 a • g (spike (R := ZMod n) a))).sum), x.2.2) := by
  intro L
  induction L with
  | nil =>
    intro x
    simp [foldList, Gate.run]
  | cons a s ih =>
    intro x
    have hfirst : Gate.run (foldList j g (a :: s)) x =
        Gate.run (foldList j g s) (Gate.run (axisGates j g a) x) := by
      simp [foldList, List.flatMap_cons, Gate.run_append]
    rw [hfirst, axisGates_run, ih]
    simp only [Function.update_idem, Function.update_self, List.map_cons, List.sum_cons]
    rw [← add_assoc (x.2.1 j) (x.1 a • g (spike (R := ZMod n) a)) _]

/-- List sum over a nodup list equals the finset sum over its `toFinset`. -/
theorem list_sum_eq_toFinset_sum {ι : Type} [DecidableEq ι] (f : ι → Pair n)
    (L : List ι) (hL : L.Nodup) :
    (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
  induction L with
  | nil => simp
  | cons a s ih =>
    rw [List.nodup_cons] at hL
    have hnot : a ∉ s.toFinset := by rw [List.mem_toFinset]; exact hL.1
    simp only [List.map_cons, List.sum_cons]
    rw [ih hL.2, List.toFinset_cons, Finset.sum_insert hnot]

/-- A hom applied to a reserve is the full list sum of its values on
spikes, weighted by the single-axis digits. -/
theorem hom_eq_list_sum (g : Reserve p k n →+ Pair n)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L)
    (y : Reserve p k n) :
    g y = (L.map (fun a => y a • g (spike (R := ZMod n) a))).sum := by
  classical
  have hdecomp : (∑ a, y a • spike (R := ZMod n) a : Reserve p k n) = y := by
    funext i
    simp [Finset.sum_apply, spike]
  have hgy : g y = ∑ a, y a • g (spike (R := ZMod n) a) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact ZMod.map_smul g (y a) (spike (R := ZMod n) a)
  have htoFinset : L.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    rw [List.mem_toFinset]
    exact hL_full a
  rw [hgy, list_sum_eq_toFinset_sum _ L hL_nodup, htoFinset]

/-- The rank-ordered digit decomposition of `Gate.pull j g`. -/
def pullDigitGates (j : Fin m) (g : Reserve p k n →+ Pair n) :
    List (Gate p k n m) :=
  foldList j g (axesRank p k)

/-- Run equality: the decomposition runs exactly as the single pull gate. -/
theorem pullDigitGates_run (j : Fin m) (g : Reserve p k n →+ Pair n)
    (x : Addr p k n m) :
    Gate.run (pullDigitGates j g) x = Gate.step (Gate.pull j g) x := by
  rw [pullDigitGates, foldList_run j g (axesRank p k) x]
  have hsum := hom_eq_list_sum g (axesRank_nodup p k) (axesRank_full p k) x.1
  rw [← hsum]
  rfl

theorem pullDigitGates_run_fun (j : Fin m) (g : Reserve p k n →+ Pair n) :
    Gate.run (pullDigitGates j g) = (Gate.pull j g).step :=
  funext (pullDigitGates_run j g)

/-- The specialization to the shear pull hom: decomposition of
`Gate.pull j (StrokeShear.pullHom e)` into single-axis single-digit gates. -/
theorem pullHom_decomp_run (j : Fin m)
    (e : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) (x : Addr p k n m) :
    Gate.run (pullDigitGates j (pullHom e)) x =
      Gate.step (Gate.pull j (pullHom e)) x :=
  pullDigitGates_run j (pullHom e) x

theorem foldList_length (j : Fin m) (g : Reserve p k n →+ Pair n) :
    ∀ L : List (Axis p k), (foldList j g L).length = 2 * L.length := by
  intro L
  induction L with
  | nil => rfl
  | cons a s ih =>
    have h : foldList j g (a :: s) = axisGates j g a ++ foldList j g s := by
      simp [foldList, List.flatMap_cons]
    rw [h, List.length_append, ih]
    simp [axisGates]
    omega

theorem pullDigitGates_length (j : Fin m) (g : Reserve p k n →+ Pair n) :
    (pullDigitGates j g).length = 2 * hammingReserve p k := by
  rw [pullDigitGates, foldList_length, axesRank_length]

theorem pullHom_decomp_length (j : Fin m)
    (e : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    (pullDigitGates j (pullHom e)).length = 2 * hammingReserve p k :=
  pullDigitGates_length j (pullHom e)

theorem foldList_trace (j : Fin m) (g : Reserve p k n →+ Pair n) :
    ∀ L : List (Axis p k), Gate.trace (foldList j g L) = [] := by
  intro L
  induction L with
  | nil => rfl
  | cons a s ih =>
    have h : foldList j g (a :: s) = axisGates j g a ++ foldList j g s := by
      simp [foldList, List.flatMap_cons]
    rw [h, Gate.trace_append, ih]
    simp [axisGates, Gate.trace, Gate.calls]

theorem pullDigitGates_trace_length (j : Fin m) (g : Reserve p k n →+ Pair n) :
    (Gate.trace (pullDigitGates j g)).length = 0 := by
  rw [pullDigitGates, foldList_trace]
  rfl

/-- Main statement: run equality, length and zero charged trace for the
rank-ordered single-axis single-digit decomposition of a shear pull. -/
theorem pullHom_decomp (j : Fin m)
    (e : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Gate.run (pullDigitGates j (pullHom e)) = (Gate.pull j (pullHom e)).step ∧
      (pullDigitGates j (pullHom e)).length = 2 * hammingReserve p k ∧
      (Gate.trace (pullDigitGates j (pullHom e))).length = 0 :=
  ⟨pullDigitGates_run_fun j (pullHom e), pullHom_decomp_length j e,
    pullDigitGates_trace_length j (pullHom e)⟩

end
#print axioms pullDigitGates_run
#print axioms pullHom_decomp_run
#print axioms pullDigitGates_length
#print axioms pullHom_decomp
end AdaptiveTape.NativeSite.AstraMint.StrokeGatherFold
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

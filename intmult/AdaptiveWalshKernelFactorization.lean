/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleRouting
import OAI.Computability.NearSquareRoot.KernelPassGeometry

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Rect
open OAI.Computability.NearSquareRoot.KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical BigOperators

/-- Realize the generated dictionary in the standard binary dot product,
with the same coordinates in the charged and free endpoint factors. -/
noncomputable def walshRoutingGeometry (m b : ℕ) : BitRoutingGeometry 2 (2 * m) b := by
  let S := walshRectangleSystem m b
  let B := Matrix.toBilin' (1 : Matrix (Fin S.D) (Fin S.D) (ZMod 2))
  have eval (x y : Fin S.D → ZMod 2) : B x y = ∑ i, x i * y i := by
    simp [B, Matrix.toBilin'_apply', dotProduct]
  have symm : B.IsSymm := ⟨fun x y => by simp [eval, mul_comm]⟩
  have sep : B.SeparatingLeft := by
    intro x hx
    funext i
    have hi := hx (Pi.single i 1)
    simpa [eval, Pi.single_apply, mul_ite] using hi
  refine ⟨S.D, S.dimension_le, B, symm, ⟨sep, ?_⟩, S.d, ?_⟩
  · exact fun y hy => sep y fun x => (symm.eq y x).trans (hy x)
  · intro v w
    rw [eval]
    simpa only [S, walshRectangleSystem, one_mul] using S.gram v w

/-- The pinned charged factor carries unit scalar weight. The actual
rectangle coefficient is delivered separately in packed rational form. -/
noncomputable def walshChargedKernelFactors {m b : ℕ} (p : ℕ)
    (r : ChargedRectangle (2 * m) b m) :
    ChargedData (Charged.Axes (m := p) (walshRoutingGeometry m b)) (BitLabel (2 * m) b) (Fin (p + 1)) :=
  Charged.rectangleData (walshRoutingGeometry m b) p
    ⟨(chargedEndpoint r).toFinset, (chargedEndpoint r).toFinset, (1, 0)⟩

noncomputable def walshFreeKernelFactors {m b : ℕ} (p : ℕ)
    (r : FreeBitRectangle 2 (2 * m) b) :
    FreeData (Charged.Axes (m := p) (walshRoutingGeometry m b)) (BitLabel (2 * m) b) (Fin (p + 1)) :=
  let G := walshRoutingGeometry m b
  freeGeometry G r (BinaryQuery.physical (p + 1) (G.D - 1)) (1, 0)

theorem walshChargedKernelFactors_calls {m b : ℕ} (p : ℕ) (j : Fin (p + 1))
    (r : ChargedRectangle (2 * m) b m) :
    ((walshChargedKernelFactors p r).common j).calls ≤ 2 * (walshRoutingGeometry m b).D :=
  Charged.rectangleData_calls _ p _ j

theorem walshFreeKernelFactors_calls {m b : ℕ} (p : ℕ) (r : FreeBitRectangle 2 (2 * m) b)
    (v : BitLabel (2 * m) b) :
    ((walshFreeKernelFactors p r).source v).calls ≤ 2 * (walshRoutingGeometry m b).D ∧
      ((walshFreeKernelFactors p r).target v).calls ≤ 2 * (walshRoutingGeometry m b).D :=
  ⟨freeGeometry_source_calls _ r _ _ v, freeGeometry_target_calls _ r _ _ v⟩

/-- The generated lists weight the pinned factors to produce exactly the
normalized query on each label. This holds at every tensor width. -/
theorem walshGeneratedQueryBlock {m b : ℕ} (p h : ℕ) (j : Fin (p + 1)) (v w : BitLabel (2 * m) b) :
    let G := walshRoutingGeometry m b
    let charged (r : ChargedRectangle (2 * m) b m) :=
      let c := walshChargedKernelFactors p r
      oneRow ((c.output j w).eval h) * oneRow ((c.common j).eval h) * oneRow ((c.input j v).eval h)
    let free (r : FreeBitRectangle 2 (2 * m) b) :=
      let f := walshFreeKernelFactors p r
      oneRow ((f.target w).eval h) * oneRow ((f.middle j w v).eval h) * oneRow ((f.source v).eval h)
    ((walshChargedRoutes v w).map fun r => walshRectangleWeight m r.1 • charged r).sum +
      ((walshFreeRoutes v w).map fun r =>
        walshFreeRectangleWeight m (bitCutDistance r.val.1) • free r).sum =
      if v = w then rationalLift h (BinaryQuery.query (u := G.D - 1) j) else 0 := by
  intro G charged free
  have hc (r : ChargedRectangle (2 * m) b m) (hv : v ∈ chargedEndpoint r) (hw : w ∈ chargedEndpoint r) :
      charged r = Charged.routed G p h j w v := by
    exact Charged.rectangleData_factors G p _ h j w v
      (Set.mem_toFinset.mpr hv) (Set.mem_toFinset.mpr hw)
  have hf (r : FreeBitRectangle 2 (2 * m) b) (hv : v ∈ bitSources r.val) (hw : w ∈ bitTargets r.val) :
      free r = Charged.routed G p h j w v := by
    exact freeGeometry_factors G r (BinaryQuery.physical (p + 1) (G.D - 1)) (1, 0)
      h j w v (Set.mem_toFinset.mpr hv) (Set.mem_toFinset.mpr hw)
  rw [walshGeneratedRoutedKernel_eq v w (Charged.routed G p h j w v) charged free hc hf]
  by_cases e : v = w
  · subst w
    simp only [ite_true]
    exact Charged.routed_self G p h j v
  · simp [e]

#print axioms walshGeneratedQueryBlock
#print axioms walshChargedKernelFactors_calls
#print axioms walshFreeKernelFactors_calls

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

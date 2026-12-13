/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFilm
import AdaptiveWalshStrokeRational

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p queries_eq axes_eq queryWeight from AdaptiveWalshSharedPencil
open private castPushRows actualInput actualOutput endpoints from AdaptiveWalshChargedRectangleExecution
open private chargedQuery from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 940000
set_option synthInstance.maxSize 1024
variable {k h : ℕ} (r : Lookup.ChargedRow k) (j : Fin (p k+1))

theorem ends (v : WalshFilmLabel k) (x : Line k h) (z : Addr (A k) h) :
    let C := walshChargedKernelFactors (p k) r
    applyQ (C.input j v) x z = x (endpoint j v false z) ∧
    applyQ (C.output j v) x z = x (endpoint j v true z) := by
  intro C
  constructor
  · apply Rat.cast_injective (α := ℂ)
    exact (congrFun (up_apply (C.input j v) x) z).trans
      (castPushRows (axes_eq k) _ _ (actualInput r j v) (up x) z)
  · apply Rat.cast_injective (α := ℂ)
    exact (congrFun (up_apply (C.output j v) x) z).trans
      (castPushRows (axes_eq k) _ _ (actualOutput r j v) (up x) z)

variable (x : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))

def sumQ : Line k h := fun z => ((Gather.destinations r).map fun v => x v b (endpoint j v false z)).sum

theorem sumQ_eq : sumQ r j x b = ∑ v, if v ∈ chargedEndpoint r then
    applyQ ((walshChargedKernelFactors (p k) r).input j v) (x v b) else 0 := by
  funext z
  rw [sumQ,((Gather.perm r).map _).sum_eq,endpoints,Finset.sum_map_toList,Finset.sum_ite,
    Finset.sum_const_zero,add_zero,Finset.sum_apply]
  have ef : (Finset.univ.filter (fun s => s ∈ chargedEndpoint r)) = (chargedEndpoint r).toFinset := by
    ext s; simp
  rw [ef]
  exact Finset.sum_congr rfl fun v _ => (ends r j v (x v b) z).1.symm

def queryQ (z : Addr (A k) h) : ℚ :=
  if w ∈ chargedEndpoint r then
    (queryWeight k b (j.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inl r))) *
      useQ (common_split k).wings (sumQ r j x b) (endpoint j w true z)
  else 0

theorem query_exact (z : Addr (A k) h) : queryQ r j x w b z =
    chargedQuery r (walshRectangleAtCoefficientWord k (.inl r)) x j w b z := by
  let C := walshChargedKernelFactors (p k) r
  let e := Equiv.cast (congrArg (fun n => Addr n h) (axes_eq k))
  let wt := queryWeight k b (j.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inl r))
  let K (v : WalshFilmLabel k) := oneRow ((C.input j v).eval h) *ᵥ (fun t => x v b (e t))
  let U := ∑ v, if v ∈ chargedEndpoint r then K v else 0
  have readSum (t : Addr (WalshFilmAxes k (p k)) h) : sumQ r j x b (e t) = U t := by
    rw [sumQ_eq]
    simp only [U,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro v _
    split
    · change K v (e.symm (e t)) = _; rw [Equiv.symm_apply_apply]
    · rfl
  have scaled : (∑ v, if v ∈ chargedEndpoint r then wt • K v else 0) = wt • U := by
    unfold U; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by split <;> simp
  by_cases hw : w ∈ chargedEndpoint r
  · rw [queryQ,ite_eq_left hw,commonQ,← (ends r j w (applyQ (C.common j) (sumQ r j x b)) z).2,chargedQuery,ite_eq_left hw]
    change wt * (oneRow ((C.output j w).eval h) *ᵥ (fun t =>
      (oneRow ((C.common j).eval h) *ᵥ (fun u => sumQ r j x b (e u))) (e.symm (e t)))) (e.symm z) =
      (oneRow ((C.output j w).eval h) *ᵥ (oneRow ((C.common j).eval h) *ᵥ
        (∑ v, if v ∈ chargedEndpoint r then wt • K v else 0))) (e.symm z)
    simp only [readSum,Equiv.symm_apply_apply,scaled,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  · simp [queryQ,chargedQuery,hw]

#print axioms query_exact
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

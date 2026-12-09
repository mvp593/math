/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.GradeBoundaryPlanRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Read one prepared boundary in rectangle order

The incidence directory stores output addresses in label order. Reindex
its actual values by the cached rectangle layers, preserving multiplicity
and the order of the local rows in each emitted fragment. -/

namespace AdaptiveDFT.EmittedGradeBankRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Data)
open PreparedBoundaryAssemblyRAM (Fragment Fragments labels records rows pieces)
open PreparedGradeBoundaryRAM (Rect Plan)
open RectangleBankAccumulationRAM (cell)
open RectangleIncidenceDirectoryRAM (Record)
open TapeConcatRAM (sumRead sumRead_tab sumRead_append sumRead_prefix)
open ChargedPreparedPlanRAM (Ranks)
noncomputable section

def lane (h : Handler ChildPort) (U : Data) (l r x : ℕ) (F : Fragment.T) : ℂ :=
  let Y := (PreparedGradeBoundaryRAM.rectangle.run h (F.1,U)).val
  ∑ j ∈ range F.2.len, if l=F.2.look j 0 then cell Y j r x else 0

def image (h : Handler ChildPort) (W B V : ℕ) (id : Tape ℕ) (P : Fragments.T) (U : Data) : Data :=
  let D := RectangleIncidenceDirectoryRAM.image W (records P)
  PreparedGradeBoundaryRAM.image h B V id D (pieces P) U

theorem boundary (h : Handler ChildPort) (W B V : ℕ) (id : Tape ℕ) (P : Fragments.T) (U : Data)
    (l r x : ℕ) (hl : l<W) (hr : r<B) (hx : x<V) :
    cell (image h W B V id P U) l r x =
      cell (PreparedGradeBoundaryRAM.identityImage V id U) l r x +
        sumRead Fragment.blank P (lane h U l r x) := by
  rw [image,PreparedBoundaryAssemblyRAM.boundary_value h W B V id P U l r x hl hr hx]
  let X := PreparedGradeBoundaryRAM.pieceImage h (pieces P) U
  let value := fun e : Record.T => if l=e.1 then cell (X.look e.2.1 (Tape.empty _)) e.2.2 r x else 0
  apply congrArg (cell (PreparedGradeBoundaryRAM.identityImage V id U) l r x+·)
  change sumRead Record.blank (records P) value=_
  rw [records,sumRead_prefix]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [PreparedBoundaryAssemblyRAM.rows_at P i hi',sumRead_tab]
  have hpiece : X.look i (Tape.empty _)=(PreparedGradeBoundaryRAM.rectangle.run h ((P.look i Fragment.blank).1,U)).val := by
    simp only [X,PreparedGradeBoundaryRAM.pieceImage,PreparedGradeBoundaryRAM.piece,Tape.look_tab,pieces,
      Tape.len_tab,ite_eq_left hi']
  simp only [value,hpiece,lane,labels]

def chargedFragment (L a m f B V s i : ℕ) (ha : Even a) (R : Ranks.T) : Fragment.T :=
  let M := LinearChargedDescriptorsRAM.members (a+2) L s i
  let G := ChargedPreparedPlanRAM.geometry L a m f ha M
  let scale := (((2:ℂ)^((L*a+2)*f))⁻¹)*LinearChargedCoefficientsRAM.coeff L s
  ((0,ChargedPreparedPlanRAM.plan G B V scale R,FreeRectangleBoundaryRAM.Plan.blank),M)

def freeFragment (F : FreePlanBankRAM.Layers.T) (rin rout : ℕ) (R : Ranks.T) (s i : ℕ) : Fragment.T :=
  (run FreeRectangleCacheRAM.fragment (FreePlanFragmentsRAM.atRow F s i,(rin,rout),R)).val

theorem charged_tab (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) {A : Type*} [AddCommMonoid A]
    (value : Fragment.T → A) :
    sumRead Fragment.blank (ChargedPlanFragmentsRAM.output L a m f B V ha R) value =
      ∑ s ∈ range (L/2+1), ∑ i ∈ range (LinearChargedDescriptorsRAM.total (a+2) L s),
        value (chargedFragment L a m f B V s i ha R) := by
  rw [ChargedPlanFragmentsRAM.output,sumRead_prefix]
  apply sum_congr rfl
  intro s hs
  rw [ChargedPlanFragmentsRAM.emitted,Tape.look_tab,ite_eq_left (mem_range.mp hs)]
  exact sumRead_tab ..

theorem free_tab (F : FreePlanBankRAM.Layers.T) (rin rout : ℕ) (R : Ranks.T)
    {A : Type*} [AddCommMonoid A] (value : Fragment.T → A) :
    sumRead Fragment.blank (FreePlanFragmentsRAM.output F rin rout R) value =
      ∑ s ∈ range F.len, ∑ i ∈ range (FreePlanFragmentsRAM.atLayer F s).len,
        value (freeFragment F rin rout R s i) := by
  rw [FreePlanFragmentsRAM.output,sumRead_prefix]
  apply sum_congr rfl
  intro s hs
  rw [FreePlanFragmentsRAM.emitted,Tape.look_tab,ite_eq_left (mem_range.mp hs)]
  exact sumRead_tab ..

theorem compiled_cell (h : Handler ChildPort) (L a m f rin rout V W : ℕ)
    (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T) (U : Data)
    (l r x : ℕ) (hl : l<W) (hr : r<rout) (hx : x<V) :
    let id := R.look m (Tape.empty _)
    let P := GradeBoundaryPlanRAM.fragments L a m f rin rout V ha R F
    cell (image h W rout V id P U) l r x =
      cell (PreparedGradeBoundaryRAM.identityImage V id U) l r x +
        ((∑ s ∈ range (L/2+1), ∑ i ∈ range (LinearChargedDescriptorsRAM.total (a+2) L s),
          lane h U l r x (chargedFragment L a m f rout V s i ha R)) +
        (∑ s ∈ range F.len, ∑ i ∈ range (FreePlanFragmentsRAM.atLayer F s).len,
          lane h U l r x (freeFragment F rin rout R s i))) := by
  intro id P
  rw [boundary h W rout V id P U l r x hl hr hx]
  unfold P GradeBoundaryPlanRAM.fragments
  rw [sumRead_append,charged_tab,free_tab]

end
end AdaptiveDFT.EmittedGradeBankRAM

#print axioms AdaptiveDFT.EmittedGradeBankRAM.compiled_cell
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

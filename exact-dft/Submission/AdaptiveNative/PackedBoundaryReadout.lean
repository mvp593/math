/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.ChargedGradeKernelRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The diagonal bank action gives the ranked physical query -/

namespace AdaptiveDFT.PackedBoundaryReadout
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open MiddleGradeInjectionRAM (Data)
open ChargedFrameKernel (aux)
open ChargedGradeKernelRAM (Labels Words V address sourceAction)
open LinearMiddleTraversalSetupRAM (rankTable)
open SparseMiddleGradesRAM (grade grade_len)
open ChargedBundleSemantics (scalar)
open RectangleBankAccumulationRAM (cell)
noncomputable section

theorem rank_at (n src dst j : ℕ) (hj : j<n) :
    (rankTable n src dst).look j (Tape.empty ℕ) =
      QueryGradeDirectoryRAM.ranks (2^n) (2^j) (grade n src) (grade n dst) := by
  simp only [rankTable,QueryGradeDirectoryRAM.table,QueryGradeDirectoryRAM.strideTape,Tape.len_tab,
    Tape.look_tab,ite_eq_left hj]

theorem rank_len (n src dst j : ℕ) (hj : j<n) :
    ((rankTable n src dst).look j (Tape.empty ℕ)).len=n.choose dst := by
  rw [rank_at n src dst j hj]
  exact grade_len ..

private theorem identity_at {W B V : ℕ} (id : Tape ℕ) (U : Data) (l : Fin W) (r : Fin B) (y : Fin V)
    (hU : U.len=W) (hID : id.len=B) :
    cell (PreparedGradeBoundaryRAM.identityImage V id U) l.val r.val y.val =
      if id.look r.val 0=0 then 0 else scalar U l.val (id.look r.val 0) y.val := by
  have hl : l.val<U.len := hU.symm ▸ l.isLt
  have hr : r.val < id.len := hID.symm ▸ r.isLt
  by_cases he : id.look r.val 0=0 <;>
    simp only [cell,PreparedGradeBoundaryRAM.identityImage,MiddleIdentityBoundaryRAM.image,
      Tape.look_tab,ite_eq_left hl,ite_eq_left hr,he,ite_true,ite_false,
      MiddleIdentityBoundaryRAM.zeroRow,ite_eq_left y.isLt,scalar]

/-- At an actual output address, the normalized diagonal coefficient and
the compiled identity lane implement the exact ranked operator. -/
theorem ranked {L a t m f : ℕ} (ha : Even a) (hm : 2*t=m+1) (src dst : ℕ)
    (U : Data) (hU : U.len=(a+2)^L) (label : Labels L a) (r : Fin ((2*t).choose dst))
    (y : Words L a m f) :
    let R := rankTable (2*t) src dst
    let addr := address L a m f y
    cell (PreparedGradeBoundaryRAM.identityImage (V L a m f) (R.look m (Tape.empty _)) U)
        label.val r.val addr.val + sourceAction ha R U label r.val y label =
      PackedMiddleSemantics.rankedRow (PackedWalshGauge.physicalQuery (aux L a) f hm) src dst U label.val r.val addr := by
  intro R addr
  let e := finCongr hm.symm
  let J := fun (j : Fin (2*t)) =>
    let z := (QueryGradeDirectoryRAM.ranks (2^(2*t)) (2^j.val) (grade (2*t) src) (grade (2*t) dst)).look r.val 0
    if z=0 then 0 else (PackedWalshGauge.physicalQuery (aux L a) f hm j •
      (fun p => scalar U label.val z p.val : PackedMiddleSemantics.Row (2^(2*(m+aux L a)*f)))) addr
  have he : PackedMiddleSemantics.rankedRow (PackedWalshGauge.physicalQuery (aux L a) f hm)
      src dst U label.val r.val addr = ∑ j : Fin (2*t), J j := by
    let lane (j : Fin (2*t)) : Fin (2^(2*(m+aux L a)*f)) → ℂ :=
      let z := (QueryGradeDirectoryRAM.ranks (2^(2*t)) (2^j.val) (grade (2*t) src) (grade (2*t) dst)).look r.val 0
      if z=0 then 0 else PackedWalshGauge.physicalQuery (aux L a) f hm j •
        (fun p => scalar U label.val z p.val : PackedMiddleSemantics.Row (2^(2*(m+aux L a)*f)))
    change (∑ j : Fin (2*t), lane j) (PackedWalshGauge.address m (aux L a) f y) = _
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    unfold J lane
    dsimp only
    split <;> rfl
  rw [he,←Equiv.sum_comp e,Fin.sum_univ_castSucc,add_comm]
  congr 1
  · unfold sourceAction
    apply sum_congr rfl
    intro j _
    have hj : j.val<2*t := by omega
    have hR := rank_at (2*t) src dst j.val hj
    dsimp only [R]
    rw [hR]
    change (let z := _; if z=0 then 0 else _) = J (j.castSucc.cast hm.symm)
    unfold J
    simp only [Fin.val_castSucc,Fin.val_cast]
    split
    · rfl
    · exact (ChargedFrameKernel.physical_row ha (ChargedFrameWordsRAM.anchors a L label.val) hm j
        (fun p => scalar U label.val
          ((QueryGradeDirectoryRAM.ranks (2^(2*t)) (2^j.val) (grade (2*t) src) (grade (2*t) dst)).look r.val 0)
          p.val) y).symm
  · have hj : m<2*t := by omega
    rw [identity_at _ _ label r addr hU (rank_len (2*t) src dst m hj)]
    rw [rank_at (2*t) src dst m hj]
    change _=J ((Fin.last m).cast hm.symm)
    unfold J
    simp only [Fin.val_cast,Fin.val_last,PackedWalshGauge.physical_identity,one_smul]

end
end AdaptiveDFT.PackedBoundaryReadout

#print axioms AdaptiveDFT.PackedBoundaryReadout.ranked
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

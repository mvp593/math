/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimExact

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices NativeLabelWire Matrix
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- Read the i-th emitted singleton record, undoing the shift transpose. -/
def unstripe (a : B.Sheet) (pick : AstraSolve.Checks → Buffer) : Buffer :=
  List.ofFn fun z : Fin n =>
    let t := (B.addr hn).symm z
    let u := finProdFinEquiv.symm t.2
    (pick (a u.1 u.2))[t.1.val]?.getD []

theorem unstripe_eq (a : B.Sheet) (pick : AstraSolve.Checks → Buffer) (x : Fin n → ZMod p)
    (h : ∀ r d, pick (a r d) = residueBuffer (B.spatial hn x r d)) :
    B.unstripe hn a pick = residueBuffer x := by
  unfold unstripe residueBuffer
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨i,k⟩,rfl⟩ := (B.addr hn).surjective z
  obtain ⟨⟨r,d⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [Equiv.symm_apply_apply,h,residueBuffer,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

def solveBanks (px x : Fin n → ZMod p) : Buffer × Buffer :=
  let a := B.slim hn px x
  (B.unstripe hn a Prod.fst,B.unstripe hn a Prod.snd)

theorem solveBanks_eq (hs : p ≤ B.m+2) (x : Fin n → ZMod p) :
    B.solveBanks hn (B.predict hn x) x =
      (residueBuffer (B.six (g.setup hp) hn x).z,residueBuffer (B.six (g.setup hp) hn x).fz) := by
  apply Prod.ext
  · exact B.unstripe_eq hn _ Prod.fst _ fun r d => congrArg Prod.fst (B.slim_exact hn g hp hs x r d)
  · exact B.unstripe_eq hn _ Prod.snd _ fun r d => congrArg Prod.snd (B.slim_exact hn g hp hs x r d)

#print axioms unstripe_eq
#print axioms solveBanks_eq
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

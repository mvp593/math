/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI
import AdaptiveNativeTileIndex

namespace AdaptiveTape.NativePairStage.Job
open AdaptiveNativeTileIndex AdaptiveNativePairedValue AdaptiveNativeDigitOrdinal
open OAI.Computability.IntegerMultiplication.Bits
open NativeDigitTile NativeLiveFieldStep NativeFieldZmod
noncomputable section
variable (j : Job)

theorem flat_blocks : ∀ d ∈ j.tiles.flatten, d.length = j.S := by
  intro d hd
  obtain ⟨t,ht,h⟩ := List.mem_flatten.mp hd
  exact j.blocks t ht d h

theorem aligned_len : j.aligned.length = j.n :=
  aligned_length j.prefixes j.digits j.flat_blocks j.h1 j.h2

theorem exact_update {P : ℕ} [Fact P.Prime] (hp : value j.p = P)
    (full : ∀ row ∈ j.dst, row.length = j.k) {t : ℕ} (ht : t < j.k) :
    dstBank (P := P) (Pd := j.P) (b := j.b) (S := j.S) j.result t =
      pairedUpdate (srcBank j.tiles.flatten.flatten t) (dstBank j.dst t)
        j.h1 j.h2 (wordValZ P j.a) := by
  funext pr h r
  have align (u : Fin j.P) (v : Fin j.b) (s : Fin j.S) :
      j.aligned[(idx u v s).val]?.getD [] = if v = j.h2 then
        j.tiles.flatten.flatten[(idx u j.h1 s).val]?.getD [] else [] :=
    aligned_getElem? j.prefixes j.digits j.flat_blocks j.h1 j.h2 u v s
  have len := liveFieldStream_paired_lengths j.p j.a j.dst j.aligned
  have hz : (idx pr h r).val < j.result.length := by
    change _ < (liveFieldStream (j.p,j.a,j.dst,j.aligned,[])).length
    rw [len.1,j.hd]; exact (idx pr h r).isLt
  have ht' : t < (j.result[(idx pr h r).val]'hz).length := by
    refine ht.trans_eq ?_
    exact ((len.2 _ hz).1.trans (full _ (List.getElem_mem _))).symm
  unfold dstBank
  rw [List.getElem?_eq_getElem hz,Option.getD_some,List.getElem?_eq_getElem ht',Option.getD_some]
  exact liveFieldStream_pairedUpdate_pointwise (Fact.out : P.Prime).pos hp
    (src := j.tiles.flatten.flatten) (aligned := j.aligned) (dst := j.dst)
    (h1 := j.h1) (h2 := j.h2) (a := j.a)
    (by intro u s l; rw [align,if_pos rfl])
    (by intro u v s hv; rw [align,if_neg hv]) pr h r t hz ht'

#print axioms exact_update
end
end AdaptiveTape.NativePairStage.Job
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

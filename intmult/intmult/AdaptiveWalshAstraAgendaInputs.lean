/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraAgendaFold
import AdaptiveWalshVisitRootRun
import AdaptiveWalshInitialNorm
import OAI.Computability.NearSquareRoot.PrecisionPieceSize

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {k σ m : ℕ} {g : Script k σ} {ok : Node → Prop}

open PhysicalWalsh.GatherProgram Matrix

theorem sized_of_occ (hk : 1 ≤ k) (hs : σ ≤ k/2)
    (occ : PaddingHeader.extra (walshArity k) (walshBatchWidth k) k σ ≤ 2^k) : Sized k σ := by
  have hsk := hs.trans (Nat.div_le_self ..)
  have he : span k σ = 2^k + PaddingHeader.extra (walshArity k) (walshBatchWidth k) k σ :=
    (Padding.total (walshArity k) (walshBatchWidth_pos k) hsk).symm
  refine ⟨hk,hs,(Nat.le_add_right _ _).trans he.ge,?_,?_⟩
  · rw [he]
    calc
      _ ≤ 2^k + 2^k := Nat.add_le_add_left occ _
      _ = 2^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact (Pieces.schedule_length_le (A_ge_two k) (walshBatchWidth_pos k) k σ (componentBits k)).trans
      (hsk.trans (Nat.lt_two_pow_self).le)

theorem gathered_start (a : Sized k σ) (bits : Finset (Fin k))
    (payload : Fin (2^k) → Record k) (hn : ‖recordArray payload‖ ≤ (2:ℝ)^(13*k)) :
    Starts σ (lift (gatherInput (gatherPerm bits) payload)) :=
  (Fence12k.norm_recordArray_zeroAfter_fin a.low (gatherInput (gatherPerm bits) payload)).trans
    ((norm_recordArray_gatherInput bits payload).le.trans hn)

theorem Works.eligible (h : g.Works ok) (a : Sized k σ) {k₀ : ℕ} (hk : k₀ ≤ k)
    (bits : Finset (Fin k)) (payload : Fin (2^k) → Record k)
    (hn : ‖recordArray payload‖ ≤ (2:ℝ)^(13*k)) (j : Pos k σ) :
    Eligible k₀ ok ⟨k,σ,(g.history (lift (gatherInput (gatherPerm bits) payload))).state,j⟩ :=
  ⟨hk,a.sel,h.pass_actual a (gathered_start a bits payload hn) j⟩

theorem Works.gathered_error (h : g.Works ok) (a : Sized k σ) (bits : Finset (Fin k))
    (payload : Fin (2^k) → Record k) (hn : ‖recordArray payload‖ ≤ (2:ℝ)^(13*k)) :
    let d := g.history (lift (gatherInput (gatherPerm bits) payload))
    let out : Fin (2^k) → Record k := Odd.finish σ (fun j => d.state (agenda k σ).length j.val)
    ‖recordArray out - WithLp.toLp 2 (BoxFin.flatWalsh (FlatWalshWindow.bits k σ 0
      (by have := a.sel; omega)) *ᵥ (fun j => value k (gatherInput (gatherPerm bits) payload j)))‖ ≤
        1/(2:ℝ)^(50*k) := by
  have err := h.error a (gathered_start a bits payload hn)
  have eq : (fun j : Fin (2^k) => value k (lift (gatherInput (gatherPerm bits) payload) j.val)) =
      (fun j => value k (gatherInput (gatherPerm bits) payload j)) := by
    funext j; simp [lift,j.isLt]
  rw [eq] at err
  exact err

#print axioms Works.gathered_error
#print axioms Works.eligible
#print axioms sized_of_occ
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

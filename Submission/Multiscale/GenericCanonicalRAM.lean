/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Multiscale.GenericSchedulerRAM
import Submission.AdaptiveNative.FlatMiddleCanonicalRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The generic scheduled Walsh transform on canonical bit tapes

Generic-plan copy of AdaptiveNative/FlatMiddleCanonicalRAM.lean from the leader's proof tree (credit: original authors); only the boundary program is abstracted.

Only `scheduled_ok` mentions the traversal plan; the bit-reversal lemmas,
`direct_canonical` and `direct_ok` are reused from the original.
-/

namespace Multiscale.GenericCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Matrix
open AdaptiveDFT
open AdaptiveDFT.FlatMiddleCanonicalRAM (direct_canonical)
open AdaptiveDFT.FlatMiddleSchedulerRAM (capacity chunks peak RowWalsh)
open Multiscale.GenericSchedulerRAM (packet solve)
open AdaptiveDFT.AdaptiveAxisPassRAM (Signal ChildPort)
open Multiscale.GenericBatchRAM (Traversal)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open OAI.PowerSaving.RAM.Ty
noncomputable section

/-- Exact canonical output and charged work for the complete scheduled branch
of an arbitrary boundary program, with every physical traversal billed once. -/
theorem scheduled_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : (Traversal plan).T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    ((solve exec).run h (tail,packet W B (2^low) S Q ((Binary.bits (low+tail)).tape v))).OK
      ((Binary.bits (low+tail)).tape (Binary.wal (Fin (low+tail)) *ᵥ v))
      (9000*(2^(low+tail)+1)+96*(2^(low+tail)+1)*(tail+1)+20+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  rw [←direct_canonical]
  exact (GenericSchedulerRAM.solve_rows exec h low tail W B S K cap Q ((Binary.bits (low+tail)).tape v)
    Y work hW hB hS hN rfl hcap hfinal ht hY).1

end
end Multiscale.GenericCanonicalRAM
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

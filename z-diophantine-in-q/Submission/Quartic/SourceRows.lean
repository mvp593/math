/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.Laurent

namespace Quartic

/-- The 230 ordered residuals in the authoritative balanced v38 quadratic table.
The source labels start at 1; a `Fin 230` row index is zero-based. -/
theorem v38Rows_length : v38Rows.length = 230 := by decide +kernel

def sourceRowAt (i : Fin 230) : Raw 258 :=
  v38Rows[i.val]'(by simpa only [v38Rows_length] using i.isLt)

theorem sourceRowAt_mem (i : Fin 230) : sourceRowAt i ∈ v38Rows :=
  List.getElem_mem _

/-- The exact source equations may be proved and consumed in table order,
without a separate `List.Mem` certificate for each semantic row block. -/
theorem oldRows_iff_indexed (c : ℚ) (x : Fin 258 → ℚ) :
    OldRows c x ↔ ∀ i : Fin 230, tableEval c x (sourceRowAt i) = 0 := by
  constructor
  · exact fun h i => h _ (sourceRowAt_mem i)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact h ⟨i, by simpa only [v38Rows_length] using hi⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

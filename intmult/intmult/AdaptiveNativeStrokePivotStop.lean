/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor

open Matrix OAI.Computability.NearSquareRoot.Interchange

noncomputable section

variable {L K : Type} [Field K] [Fintype L] [DecidableEq L] [DecidableEq K]
  {n : ℕ} (A : Matrix L L K) (c : MinorROM.Code L K n)

omit [DecidableEq K] in
/-- If the selected rows are injective, `Sound` holds, the residual
vanishes on every selected row, and there are as many selected rows as
elements of `L`, then the selected rows exhaust `L` and the whole
residual vanishes.  All parameters (`L`, `K`, `n`, `A`, `c`) are
universal; nothing is specialised. -/
theorem residual_eq_zero_of_full_rows
    (_hsound : Sound A c)
    (hinj : Function.Injective c.row)
    (hrow : ∀ i y, residual A c (c.row i) y = 0)
    (hn : n = Fintype.card L) :
    residual A c = 0 := by
  ext x y
  have hcard : (Finset.univ.image c.row).card = Fintype.card L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, hn]
  have hmem : x ∈ Finset.univ.image c.row := by
    have huniv : Finset.univ.image c.row = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    rw [huniv]
    exact Finset.mem_univ x
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  rw [← hi]
  simpa using hrow i y

/-- Pivot-stop wrapper for `loop A order (Fintype.card L)`.

Supplied (generic) ingredients, all universally quantified over the
code size / code where appropriate:

* `hprogress`: the loop length has reached `Fintype.card L`, or
  `locate` at the final code is `none`;
* `hsound`: the final code is `Sound`;
* `hgen_sound`: every `Sound` code has injective rows and vanishing
  residual on selected rows;
* `hlocate`: for every code, `locate … = none ↔ residual c = 0`;
* `hcol`: the final code has injective columns (supplied separately).

Conclusion: `MinorROM.valid A (loop A order (Fintype.card L)).2 = true`,
via `MinorROM.valid_iff`.  No parameter is specialised. -/
theorem loop_valid_of_progress (order : List L)
    (hprogress :
      (loop A order (Fintype.card L)).1 = Fintype.card L ∨
        locate A (loop A order (Fintype.card L)).2 order = none)
    (hsound : Sound A (loop A order (Fintype.card L)).2)
    (hgen_sound : ∀ {m : ℕ} (c' : MinorROM.Code L K m), Sound A c' →
      Function.Injective c'.row ∧
        ∀ i y, residual A c' (c'.row i) y = 0)
    (hlocate : ∀ {m : ℕ} (c' : MinorROM.Code L K m),
      locate A c' order = none ↔ residual A c' = 0)
    (hcol : Function.Injective (loop A order (Fintype.card L)).2.col) :
    MinorROM.valid A (loop A order (Fintype.card L)).2 = true := by
  set s := loop A order (Fintype.card L) with hs
  obtain ⟨hrowinj, hrowzero⟩ := hgen_sound s.2 hsound
  have hres : residual A s.2 = 0 := by
    rcases hprogress with hlen | hloc
    · exact residual_eq_zero_of_full_rows A s.2 hsound hrowinj hrowzero hlen
    · exact (hlocate s.2).mp hloc
  have hfactor :
      A.submatrix id s.2.col * s.2.middle * A.submatrix s.2.row id = A := by
    have h := hres
    unfold residual at h
    exact (sub_eq_zero.mp h).symm
  rw [MinorROM.valid_iff]
  exact ⟨hrowinj, hcol, hsound, hfactor⟩

#print axioms residual_eq_zero_of_full_rows
#print axioms loop_valid_of_progress

end

end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

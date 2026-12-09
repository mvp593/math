/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Cube.EdgeValueCharged
import Submission.Cube.EdgeValueLinear
import Submission.Cube.Design

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # One cube edge adds the query image of the source row

`edge_rows` (the analogue of `Multiscale.Shape.boundary_rows`): the destination side of
the one-query contribution of the source side of `U`, added to a row bank `row0`, is
`row0 + Q_j • U` on every label, where `Q_j = Cube.Design.cubeQuery` is the physical
query `j`. The free and charged parts combine through the label identity
`charged + freeTarget = δ` (`Multiscale.Shape.identity`). -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open Multiscale Multiscale.Shape
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- The per-event identity: `finish (mix_j (prep U)) = Q_j • U`, label by label. -/
theorem finish_rows (hlab : LabelFacts S) (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m)
    (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap) (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (hcc : AtWidth h (f * (2 * (S.auxDim + 1))) rp cap)
    (j : Fin m) (hrun : ChargedRun1 t hL h (f := f) j U)
    (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) =>
      cell (finishV B m f t hL h (mixV B m f t hL h j (prepV B m f t hL h U))) l 0 x.val) =
        Cube.Design.cubeQuery S.auxDim f hm j •
          (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell U l 0 x.val) := by
  funext x
  obtain ⟨y, rfl⟩ := (PackedWalshGauge.address m S.auxDim f).surjective x
  obtain ⟨w, rfl⟩ : ∃ w : S.Label, S.labelCode w = l := ⟨_, hlab.code_of l hl⟩
  let A := PackedWalshGauge.address m S.auxDim f
  let Φ := S.frames hL S.auxIndex
  have hH : 0 < m + S.auxDim := by omega
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hloc : ∀ z : Addr S m f, (A z).val = (bits _).loc (original m S.auxDim f z) :=
    fun z => (FreeFrameEndpointEntry.original_loc z).symm
  have hx : (A y).val < 2 ^ (f * (2 * (m + S.auxDim))) := by
    rw [hloc y]; exact (bits _).bd _
  let acc := mixV B m f t hL h j (prepV B m f t hL h U)
  have hF := freeFinish_rect B m f t hL h hf hH price cap hw acc.2
  -- the left side: row, free and charged parts
  have hL1 : cell (finishV B m f t hL h acc) (S.labelCode w) 0 (A y).val =
      cell (freeFinish B m f t hL h acc.2) (S.labelCode w) 0 (A y).val +
          1 * cell acc.1 (S.labelCode w) 0 (A y).val := by
    unfold finishV
    exact cell_addBank 1 _ _ _ _ _ hF _ _ _ (hlab.code_lt w) hr0 hx
  have hfree := free_value1 B m f t hL h hf hm0 U hU hcov price cap hw rp hc hcap j w y
  have hch := charged_value1 t hL h hlab hf j U hrun rp cap hcc w y
  show cell (finishV B m f t hL h acc) (S.labelCode w) 0 (A y).val = _
  rw [hL1, one_mul, hloc y, hfree,
    show acc.1 = chargedOut m f t hL h j U from rfl, hch]
  -- the right side
  have hQ : (Cube.Design.cubeQuery S.auxDim f hm j •
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell U (S.labelCode w) 0 x.val)) (A y) =
      ∑ x : Addr S m f, Φ.bundle w w j y x * cell U (S.labelCode w) 0 ((bits _).loc (original m S.auxDim f x)) := by
    unfold Cube.Design.cubeQuery
    rw [FrameKernel.Frames.physical_row Φ w hm j]
    exact Finset.sum_congr rfl fun x _ => by rw [hloc x]
  rw [hQ]
  -- free plus charged is the diagonal label
  unfold rowSum1
  rw [← Finset.sum_add_distrib]
  simp only [← add_mul]
  rw [Finset.sum_eq_single w]
  · rw [← Rat.cast_add, add_comm, S.identity w w, ite_eq_left rfl, Rat.cast_one, one_mul]
  · intro v _ hv
    rw [← Rat.cast_add, add_comm, S.identity v w, ite_eq_right hv, Rat.cast_zero, zero_mul]
  · simp

/-- **The value of one edge**: `fin (row0, mix_j (prep U)) = row0 + Q_j • U`, label by label. -/
theorem edge_rows (hlab : LabelFacts S) (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m)
    (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (U row0 : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (hrow : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) row0)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap) (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (hcc : AtWidth h (f * (2 * (S.auxDim + 1))) rp cap)
    (j : Fin m) (hrun : ChargedRun1 t hL h (f := f) j U)
    (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) =>
      cell (finV B m f t hL h row0 (mixV B m f t hL h j (prepV B m f t hL h U))) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell row0 l 0 x.val) +
        Cube.Design.cubeQuery S.auxDim f hm j •
          (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell U l 0 x.val) := by
  rw [finV_rows B m f t hL h row0 hrow _ l hl,
    finish_rows B m f t hL h hlab hf hm hm0 hcov U hU price cap hw rp hc hcap hcc j hrun l hl]

end
end Cube.Edge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

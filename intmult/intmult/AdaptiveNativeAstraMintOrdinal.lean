/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRulers
import AdaptiveNativeRouteOrder

/-! Exact physical `Batch.addr` correspondence of the two routed views.
The suffix may contain arbitrary record data, not just field elements. -/
namespace AdaptiveTape.NativeSite.AstraMint.Ordinal
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeFourier NativeFourier.Route
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable {I X A : Type} [Codec X] [Codec A] {width : I → ℕ} {header : I → X}
  (B : I → Batch) (x : (i : I) → Fin (B i).N → A)

def block (i : I) (j : Fin (B i).R) (u : Fin (B i).P) :=
  (List.ofFn fun c : Fin (B i).C => List.ofFn fun d : Fin (B i).S =>
    x i ((B i).addr rfl (j,finProdFinEquiv (finProdFinEquiv (u,c),d)))).flatten

def shiftRows (i : I) := List.ofFn fun j : Fin (B i).R =>
  List.ofFn fun z : Fin ((B i).span * (B i).S) => x i ((B i).addr rfl (j,z))

omit [Codec A] in
theorem block_length (i : I) (j : Fin (B i).R) (u : Fin (B i).P) :
    (block B x i j u).length = (B i).C * (B i).S := by
  rw [block,flatten_ofFn_pair,List.length_ofFn]

omit [Codec A] in
theorem on_labels (i : I) : Matrix.labels (block B x) i = List.ofFn (x i) := by
  simpa only [Matrix.labels,Narrow.outer,block,List.flatten_flatten,List.map_ofFn,Function.comp_def]
    using packing_ofFn_unflatten (B i) rfl (x i)

omit [Codec A] in
theorem on_rows (i : I) : Matrix.shifts (block B x) i = shiftRows B x i := by
  simp only [Matrix.shifts,Narrow.inner,shiftRows,List.map_ofFn,Function.comp_def]
  apply List.ofFn_inj.mpr; funext j; unfold block
  simpa only [List.flatten_flatten,List.map_ofFn,Function.comp_def] using packing_ofFn_row (B i) rfl (x i) j

theorem both
    (h : Rulers (fun i => (B i).R) (fun i => (B i).N) (fun i => (B i).P)
      (fun i => (B i).C * (B i).S) header)
    (db : Dom (fun i => (B i).R) width) (hx : ∀ i j, size (x i j) ≤ width i) :
    Fast (fun i => (B i).R) (fun i => (B i).N)
      (fun i => (header i,List.ofFn (x i))) (shiftRows B x) ∧
    Fast (fun i => (B i).R) (fun i => (B i).N)
      (fun i => (header i,shiftRows B x i)) (fun i => List.ofFn (x i)) := by
  have hb : ∀ i j u a, a ∈ block B x i j u → size a ≤ width i := by
    intro i j u a ha
    obtain ⟨r,hr,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨d,rfl⟩ := List.mem_ofFn.mp ha
    exact hx i _
  have H := Matrix.route (block B x) h (block_length B x) hb db
  rw [funext (on_labels B x),funext (on_rows B x)] at H
  exact H

#print axioms on_labels
#print axioms on_rows
#print axioms both
end
end AdaptiveTape.NativeSite.AstraMint.Ordinal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

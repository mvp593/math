/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec NativeGood
open OAI.Computability.IntegerMultiplication.Staff
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- The predicted operand `px`, exactly as in `ThinRun.formed`. -/
def px (v : Case) :=
  Plan.predict (physicalPlan v.H) (Plan.input (physicalPlan v.H)) v.i

/-- The input operand `x`, exactly as in `ThinRun.formed`. -/
def xx (v : Case) := Plan.input (physicalPlan v.H) v.i

/-- The per-cell query package for a case: arity `v.batch.m` (varying). -/
def cellQuery (v : Case) : NativeGood.Query := ⟨v.batch.m, v.batch.arity⟩

/-- Spatial pair at cell `j` of the stream over `v`: the two residue
buffers of `formed` at `(r, d) = finProdFinEquiv.symm j.2`. -/
def cellInput (j : Across Case.count) : AstraSolve.Checks :=
  let v := j.1
  letI : Fact (v.p).Prime := ⟨(modulus_spec v.parameter v.i).1⟩
  let w := (finProdFinEquiv (m := v.batch.span) (n := v.batch.S)).symm j.2
  (residueBuffer (v.batch.spatial (physicalPlan v.H v.i).size (px v) w.1 w.2),
    residueBuffer (v.batch.spatial (physicalPlan v.H v.i).size (xx v) w.1 w.2))

/-- The forward output at that cell, in the form used by
`Batch.forward_uniform` (it is definitionally `formed … r d`). -/
def cellOutput (j : Across Case.count) : AstraSolve.Checks :=
  let v := j.1
  letI : Fact (v.p).Prime := ⟨(modulus_spec v.parameter v.i).1⟩
  AstraSolve.forward
    ((AstraSolve.Setup.context v.p v.batch.m, tally v.batch.m), cellInput j)

/-- Spatial inputs of a case, as a list over `u : Fin v.count` with
`(r, d) = finProdFinEquiv.symm u`, in the order of `ThinRun.records`. -/
def spatialInputs (v : Case) : List AstraSolve.Checks :=
  List.ofFn fun u : Fin v.count => cellInput ⟨v, u⟩

private theorem primeFact (v : Case) : Fact (v.p).Prime :=
  ⟨(modulus_spec v.parameter v.i).1⟩

private theorem prime_le (v : Case) : v.p ≤ v.batch.m + 2 :=
  physical_prime v.H v.i

/-- `Dom` (in `Case.R`) of the size of the shared header
`(tally v.batch.m, tally v.p)`, with all parameters varying. -/
private theorem dom_header :
    Dom Case.R (fun v => size (tally v.batch.m, tally v.p)) := by
  haveI : ∀ v : Case, Fact (v.p).Prime := primeFact
  have h1 := Batch.dom_tally_query (fun v : Case => cellQuery v)
  have h2 := Batch.dom_tally_p (fun v : Case => cellQuery v) (fun v => v.p)
    (fun v => prime_le v)
  refine ((h1.add h2).add (Dom.const _ 1)).mono (fun v => ?_)
  have hm : (cellQuery v).val = v.batch.m := rfl
  simp only [size_prod, hm]
  omega

/-- `Dom` (in the per-cell `rows` parameter) of the size of a spatial
pair, by `Batch.spatial_pair_size_le40`. -/
private theorem dom_cellInput :
    Dom (fun j : Across Case.count => rows (cellQuery j.1).val)
      (fun j => size (cellInput j)) := by
  refine ⟨2, 40, fun j => ?_⟩
  haveI : Fact (j.1.p).Prime := primeFact j.1
  have h := Batch.spatial_pair_size_le40 j.1.batch
    (physicalPlan j.1.H j.1.i).size (prime_le j.1)
    (px j.1) (xx j.1)
    ((finProdFinEquiv (m := j.1.batch.span) (n := j.1.batch.S)).symm j.2).1
    ((finProdFinEquiv (m := j.1.batch.span) (n := j.1.batch.S)).symm j.2).2
  exact h

/-- `Dom` of the size of the regrouped-ready per-cell input
`((tally m, tally p), cellInput)`. -/
private theorem dom_cellWide :
    Dom (fun j : Across Case.count => rows (cellQuery j.1).val)
      (fun j => size ((tally j.1.batch.m, tally j.1.p), cellInput j)) := by
  haveI : ∀ v : Case, Fact (v.p).Prime := primeFact
  have h1 := Batch.dom_tally_query (fun j : Across Case.count => cellQuery j.1)
  have h2 := Batch.dom_tally_p (fun j : Across Case.count => cellQuery j.1)
    (fun j => j.1.p) (fun j => prime_le j.1)
  have hsum := ((h1.add h2).add dom_cellInput).add (Dom.const _ 3)
  refine hsum.mono (fun j => ?_)
  have hm : (cellQuery j.1).val = j.1.batch.m := rfl
  simp only [size_prod, hm]
  omega

/-- Easy regrouping `((tally m, tally p), a) ↦ (tally m, tally m, tally p, a)`. -/
private theorem easy_regroup :
    Easy (fun w : (Tally × Tally) × AstraSolve.Checks =>
      (w.1.1, w.1.1, w.1.2, w.2)) := by
  have h11 : Easy (fun w : (Tally × Tally) × AstraSolve.Checks => w.1.1) :=
    Easy.fst.fstCompose
  have h12 : Easy (fun w : (Tally × Tally) × AstraSolve.Checks => w.1.2) :=
    Easy.fst.sndCompose
  exact (h11.pair (h11.pair (h12.pair Easy.snd)))

/-- Per-cell bounded task: regroup by `Easy`, then `Batch.forward_uniform`. -/
private theorem perCell :
    ∃ C e, BoundedTask (fun j : Across Case.count => C * (Case.R j.1 + 1) ^ e)
      (fun j : Across Case.count => C * (Case.R j.1 + 1) ^ e)
      (fun j => send ((tally j.1.batch.m, tally j.1.p), cellInput j))
      (fun j => send (cellOutput j)) := by
  haveI : ∀ v : Case, Fact (v.p).Prime := primeFact
  obtain ⟨Cf, ef, hfwd⟩ := Batch.forward_uniform
    (fun j : Across Case.count => cellQuery j.1) (fun j => j.1.p) cellInput
    (fun j => prime_le j.1) dom_cellInput
  -- Regrouping task on the per-cell side.
  have hregT := easy_regroup.on
    (fun j : Across Case.count => ((tally j.1.batch.m, tally j.1.p), cellInput j))
  have hreg := BoundedTask.of_time hregT
  have hcomp := hreg.compose hfwd
  obtain ⟨es, Ks, hsize⟩ := dom_cellWide
  refine ⟨2 * Ks + Cf + 2, max es ef, ?_⟩
  refine hcomp.mono (fun j => ?_) (fun j => ?_)
  · -- time: size + forward cost
    have hs : size ((tally j.1.batch.m, tally j.1.p), cellInput j) ≤
        Ks * (rows (cellQuery j.1).val + 1) ^ max es ef :=
      (hsize j).trans (Nat.mul_le_mul_left Ks
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left es ef)))
    have hc : Cf * (rows (cellQuery j.1).val + 1) ^ ef ≤
        Cf * (rows (cellQuery j.1).val + 1) ^ max es ef :=
      Nat.mul_le_mul_left Cf
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right es ef))
    simp only [size] at *
    have hR : Case.R j.1 = rows (cellQuery j.1).val := rfl
    rw [hR]
    have h1 : (1 : ℕ) ≤ (rows (cellQuery j.1).val + 1) ^ max es ef :=
      Nat.one_le_pow _ _ (by omega)
    calc size ((tally j.1.batch.m, tally j.1.p), cellInput j) +
          Cf * (rows (cellQuery j.1).val + 1) ^ ef
        ≤ Ks * (rows (cellQuery j.1).val + 1) ^ max es ef +
          Cf * (rows (cellQuery j.1).val + 1) ^ max es ef :=
        Nat.add_le_add hs hc
      _ ≤ (2 * Ks + Cf + 2) * (rows (cellQuery j.1).val + 1) ^ max es ef := by
        rw [Nat.add_mul]; nlinarith [h1, Nat.zero_le (Ks * (rows (cellQuery j.1).val + 1) ^ max es ef)]
  · -- space: max (count + size) (forward cost); count = size
    have hs : size ((tally j.1.batch.m, tally j.1.p), cellInput j) ≤
        Ks * (rows (cellQuery j.1).val + 1) ^ max es ef :=
      (hsize j).trans (Nat.mul_le_mul_left Ks
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left es ef)))
    have hc : Cf * (rows (cellQuery j.1).val + 1) ^ ef ≤
        Cf * (rows (cellQuery j.1).val + 1) ^ max es ef :=
      Nat.mul_le_mul_left Cf
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right es ef))
    have hR : Case.R j.1 = rows (cellQuery j.1).val := rfl
    rw [hR]
    have h1 : (1 : ℕ) ≤ (rows (cellQuery j.1).val + 1) ^ max es ef :=
      Nat.one_le_pow _ _ (by omega)
    have hcount : (send ((tally j.1.batch.m, tally j.1.p), cellInput j)).count =
        size ((tally j.1.batch.m, tally j.1.p), cellInput j) := rfl
    rw [hcount]
    apply max_le
    · calc size ((tally j.1.batch.m, tally j.1.p), cellInput j) +
            size ((tally j.1.batch.m, tally j.1.p), cellInput j)
          ≤ Ks * (rows (cellQuery j.1).val + 1) ^ max es ef +
            Ks * (rows (cellQuery j.1).val + 1) ^ max es ef :=
          Nat.add_le_add hs hs
        _ ≤ (2 * Ks + Cf + 2) * (rows (cellQuery j.1).val + 1) ^ max es ef := by
          rw [Nat.add_mul]; nlinarith [h1]
    · refine hc.trans ?_
      rw [Nat.add_mul]; nlinarith [h1]

/-- The forward rows: shared header once, per-cell spatial pairs in
parallel (chapter 03 §4 forward checks, chapter 04 §2 callback charge),
giving `records` of the formed sheet. -/
theorem formed_fast :
    Fast Case.R Case.count
      (fun v => ((tally v.batch.m, tally v.p), spatialInputs v))
      (fun v => records v.batch (formed v.H v.i)) := by
  have h := Batch.fast_stream_of_perCell (x := fun v : Case => (tally v.batch.m, tally v.p))
    (y := cellInput) (z := cellOutput) dom_header perCell
  refine h.eq (fun v => ?_)
  simp only [stream, records, formed, Batch.form, cellOutput, cellInput, px, xx]

#print axioms formed_fast

end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

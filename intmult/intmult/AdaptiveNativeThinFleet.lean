/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeAstraMintSpeed
import AdaptiveNativeAstraMintFleet

/-! Generic thin fleet (chapters 03–04): one shared header is replicated
once per cell by `Code.generate`, then the per-cell bounded tasks are run
in parallel by `AstraMint.parallel`. The input carries the header once. -/
namespace AdaptiveTape.NativeFourier.Batch
open AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 800000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- **Shared-header fleet lift.**  Given a per-cell `BoundedTask` with
time/space `C * (R j.1 + 1)^e` from `send (x j.1, y j)` to `send (z j)`,
and `Dom R (fun i => size (x i))` for the single common header, the
stream `stream y i` is processed with one header copy per cell and the
result is `Fast R len` from `(x i, stream y i)` to `stream z`. -/
theorem fast_stream_of_perCell {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    {R len : I → ℕ} {x : I → X} {y : Across len → Y} {z : Across len → Z}
    (hx : Dom R (fun i => size (x i)))
    (hcell : ∃ C e, BoundedTask (fun j => C * (R j.1 + 1) ^ e)
      (fun j => C * (R j.1 + 1) ^ e) (fun j => send (x j.1, y j))
      (fun j => send (z j))) :
    Fast R len (fun i => (x i, stream y i)) (stream z) := by
  obtain ⟨C, e, htask⟩ := hcell
  -- Per-cell input size bound (from `counts`), hence `Dom` for `size (y j)`.
  obtain ⟨C2, hC2⟩ := counts htask
  have hyDom : Dom (fun j : Across len => R j.1) (fun j => size (y j)) := by
    refine ⟨e, C2 * (C + 1), fun j => ?_⟩
    have h1 : size (y j) ≤ size (x j.1, y j) := by
      simp only [size_prod]; omega
    have h2 : size (x j.1, y j) ≤ C2 * (C * (R j.1 + 1) ^ e + 1) := (hC2 j).1
    have h3 : (1 : ℕ) ≤ (R j.1 + 1) ^ e := Nat.one_le_pow _ _ (by omega)
    refine h1.trans (h2.trans ?_)
    nlinarith [h3, Nat.zero_le (C * (R j.1 + 1) ^ e)]
  -- `Fits` for the stream of `y` cells, via `sizeTab`.
  obtain ⟨e2, Cy, Hy⟩ := hyDom
  have entY : Fits R len (stream y) := by
    have c : Dom R (fun i => Cy * (R i + 1) ^ e2) :=
      (Dom.const R Cy).mul (((Dom.base R).add (Dom.const _ 1)).pow e2)
    exact ((Cost.const _ _ 1).add
      ((Cost.vol R len).factor (c.add (Dom.const _ 1)))).mono
        (fun i => sizeTab _ (fun j => Hy ⟨i, j⟩))
  have entX : Fits R len x := Cost.small len hx
  have ent : Fits R len (fun i => (x i, stream y i)) := entX.pair entY
  -- Replicate the single header once per cell, via `Code.generate`.
  have count : Fast R len (fun i => (x i, stream y i)) (fun i => tally (len i)) := by
    refine (Fast.easy ent Easy.snd.ruler).eq ?_
    intro i
    simp only [ruler, List.map_const', stream, List.length_ofFn, tally]
  have hyX : Fast R len (fun i => (x i, stream y i)) x := Fast.easy ent Easy.fst
  have hu : Fast R len (fun i => (x i, stream y i))
      (fun i => (tally (len i), x i)) := count.pair hyX
  have hcrep : Cost R len (fun i => (len i + 1) * size (x i)) :=
    (Cost.vol _ _).add (Cost.const _ _ 1) |>.factor hx
  have hgen : Fast R len (fun i => (tally (len i), x i))
      (fun i => List.replicate (len i) (x i)) := by
    have hcost : Cost R len
        (fun i => ((tally (len i), x i).1.length + 1) * size ((tally (len i), x i).2)) := by
      simpa only [tally_length] using hcrep
    exact (Fast.task hu.finish hcost
      ((Code.generate (X := X)).on (fun i => (tally (len i), x i)))).eq
        (fun i => by simp only [tally_length])
  have ht : Fast R len (fun i => (x i, stream y i))
      (stream (fun j : Across len => x j.1)) := by
    refine (hu.thenDo hgen).eq ?_
    intro i
    apply List.ext_getElem (by simp [stream])
    intro j hj hj'
    simp [stream]
  have row : Fast R len (fun i => (x i, stream y i)) (stream y) :=
    Fast.easy ent Easy.snd
  -- Run the per-cell tasks in parallel over the streams.
  set t : I → ℕ := fun i => C * (R i + 1) ^ e with ht_def
  have hc : Cost R len (fleet len t) := by
    have hdom : Dom R (fun i => t i + 1) :=
      (((Dom.const R C).mul (((Dom.base R).add (Dom.const _ 1)).pow e)).add
        (Dom.const _ 1))
    exact ((Cost.vol _ _).add (Cost.const _ _ 1)).factor hdom
  have hpar := parallel (n := len) (t := t)
    (x := fun j : Across len => x j.1) (y := y) (z := z) htask
  have m : Fast R len
      (fun i => (stream (fun j : Across len => x j.1) i, stream y i)) (stream z) :=
    Fast.bounded hc hc hpar
  exact (ht.pair row).thenDo m

#print axioms fast_stream_of_perCell

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

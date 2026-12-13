/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMany
import AdaptiveNativeAstraChartGrid

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFleet
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeAstraChart (TapeBuffer serialize flatten_serialize)
set_option maxHeartbeats 400000

private def wrap (a : List Word) := a.map fun w => [w]
private theorem wrap_easy : Easy wrap := by
  have one : Easy (fun w : Word => [w]) := (Easy.identity.pair (Easy.const [])).compose Easy.cons
  exact one.mapping

private theorem restore {n : ℕ} (x : Fin n → Word) : wrap (List.ofFn x) = serialize x := by
  rw [wrap,List.map_ofFn]; rfl

variable {I C : Type} [Codec C] {R P N L : I → ℕ}

/-- The tape need not expose a segmented list of rows.  All local
prefix tapes are obtained from one serialized buffer using two tallies. -/
theorem applyBlocks (hp : ∀ i, 0 < P i) (hn : ∀ i, 0 < N i) (ctl : I → C)
    (x y : ∀ i, Fin (L i) → Word) (rows cols : ∀ i, Fin (P i) → Fin (N i) → Word)
    (src : ∀ i, (List.ofFn fun q => List.ofFn (rows i q)).flatten = List.ofFn (x i))
    (dst : ∀ i, (List.ofFn fun q => List.ofFn (cols i q)).flatten = List.ofFn (y i))
    (step : Fast (fun j : Across P => R j.1) (fun j => N j.1)
      (fun j => (ctl j.1,List.ofFn (rows j.1 j.2))) (fun j => List.ofFn (cols j.1 j.2))) :
    Fast R (fun i => P i * N i)
      (fun i => (tally (P i),tally (N i),ctl i,serialize (x i))) (fun i => serialize (y i)) := by
  have f := StrokeMany.many (R := R) hp hn (dat := rows) (out := cols) (ctl := ctl) step
  simp_rw [src,dst] at f
  let put (z : Tally × Tally × C × List Word) := (z.1,z.2.1,z.2.2.1,wrap z.2.2.2)
  have hput : Easy put := Easy.fst.pair (Easy.snd.fstCompose.pair
    (Easy.snd.sndCompose.fstCompose.pair (Easy.snd.sndCompose.sndCompose.compose wrap_easy)))
  have h := f.start.easy hput
  simp only [put,restore] at h
  let get (z : Tally × Tally × C × TapeBuffer) := (z.1,z.2.1,z.2.2.1,z.2.2.2.flatten)
  have hget : Easy get := Easy.fst.pair (Easy.snd.fstCompose.pair
    (Easy.snd.sndCompose.fstCompose.pair (Easy.snd.sndCompose.sndCompose.compose Easy.flatten)))
  have a := Fast.easy h hget
  simp only [get,flatten_serialize] at a
  exact ((a.thenDo f).thenDo (Fast.easy f.finish wrap_easy)).eq (fun i => restore (y i))

#print axioms applyBlocks
end AdaptiveTape.NativeSite.AstraMint.StrokeFleet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

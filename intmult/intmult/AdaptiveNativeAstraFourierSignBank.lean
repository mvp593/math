/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSelect
import AdaptiveNativeAstraFourierColumn

namespace AdaptiveTape.NativeFourier.ThinRun.Mask
open NativeSite.AstraMint Triangle NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512

def signAt (v : Case) (k : Fin (queries v)) (u : Fin v.count) :=
  v.batch.swaps.sign (finProdFinEquiv.symm u).2 k == 1

theorem signAt_eq (v : Case) (k : Fin (queries v)) :
    (Triangle.bank v.batch k).map Prod.snd = List.ofFn (signAt v k) := by
  rw [Triangle.bank,List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext u
  let d := (finProdFinEquiv.symm u).2
  change decide (v.batch.swaps.Q k d < d) = (v.batch.swaps.sign d k == 1)
  by_cases h : v.batch.swaps.Q k d < d <;> simp [Swaps.sign,h]

theorem all : Fast Case.R Case.N ctx (Narrow.inner signAt) := by
  have h := one (I := Across queries) (fun j => j.1) (fun j => j.2)
  have run := h.thenDo (Fast.easy h.finish (Easy.mapping Easy.snd))
  have q := run.eq (fun j => signAt_eq j.1 j.2)
  exact many (fun v k => List.ofFn (signAt v k)) q (arity ctx_fits) queries_dom

theorem signs : Fast Case.R Case.N (fun v => v.H.clock.radices.context v.i)
    (fun v => List.ofFn (fun u : Fin v.count =>
      AstraSolve.signs (v.batch.swaps.sign (finProdFinEquiv.symm u).2))) :=
  turn signAt (arity ctx_fits) (length ctx_fits) queries_dom all

#print axioms signs
end
end AdaptiveTape.NativeFourier.ThinRun.Mask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

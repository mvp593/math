/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScalar
import AdaptiveNativeStrokeFleet

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFeed
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open AstraTri
open NativeAstraChart (serialize)
noncomputable section
set_option maxHeartbeats 650000
variable {I : Type} {P L : I → ℕ}

abbrev Fields := (Tally × Tally) × Tally × Tally × Tally

def fields (d : Dose Word) : Fields :=
  ((tally (skip d),tally d.coeff.val),tally d.before,tally (2^d.f),tally d.afterCount)

private def nest (z : Fields × List Word) : (Tally × Tally) × Raw Word :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2)
private def separate (z : (Tally × Tally) × Raw Word) : Fields × List Word :=
  ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),z.2.2.2.2)

theorem blockRun (d : I → Dose Word) (hm : ∀ i, 2 ≤ (d i).m) :
    Fast (Dose.R ∘ d) (Dose.N ∘ d) (fun i => (fields (d i), List.ofFn (d i).x))
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  have h := scalarRun d hm
  have a := h.start.easy (show Easy separate by unfold separate; fun_prop)
  exact (Fast.easy a (show Easy nest by unfold nest; fun_prop)).thenDo h

/-- Uniform standalone feed over the full physical column. Both arrays may
have arbitrary physical ordinals provided the displayed prefix order is the
actual serialization. Fields are independent of the live data. -/
theorem bankRun (hp : ∀ i, 0 < P i) (d : I → Dose Word) (hm : ∀ i, 2 ≤ (d i).m)
    (x y : ∀ i, Fin (L i) → Word) (rows : ∀ i, Fin (P i) → Fin (d i).N → Word)
    (width : ∀ i q z, size (rows i q z) ≤ (d i).R)
    (src : ∀ i, (List.ofFn fun q => List.ofFn (rows i q)).flatten = List.ofFn (x i))
    (dst : ∀ i, (List.ofFn fun q => List.ofFn (rows i q ∘ pullback (d i).h (d i).gate)).flatten =
        List.ofFn (y i)) :
    Fast (Dose.R ∘ d) (fun i => P i * (d i).N)
      (fun i => (tally (P i),tally (d i).N,fields (d i),serialize (x i)))
      (fun i => serialize (y i)) := by
  let block (j : Across P) : Dose Word :=
    { d j.1 with x := rows j.1 j.2, size_le := width j.1 j.2 }
  exact StrokeFleet.applyBlocks (R := Dose.R ∘ d) hp (fun i => (d i).live) (fields ∘ d)
    x y rows (fun i q => rows i q ∘ pullback (d i).h (d i).gate) src dst
    (blockRun block (fun j => hm j.1))

#print axioms blockRun
#print axioms bankRun
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAtlas

namespace AdaptiveTape.NativePoly
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry

variable {I : Type} {r : Regime I} {p g : I → ℕ} {hp : ∀ i, (p i).Prime}

/-- Generic lift of a polynomial-time atlas generator into a regime.

`Staff.Realizes r p` is definitionally `r.Has (tally ∘ p)` (and similarly
for `g`), so pairing the two realized tallies and applying `f` via
`Regime.Has.thenDo` — which internally uses the extent bound of the paired
input, exactly as in `readAtlas`/`predictDeck` on the same regime `r` —
gives `r.Has` of `f (tally (p i), tally (g i))`.  The hypothesis `hf`
identifies this with `atlas (hp i) (g i)` at every prime.  No extra size
or positivity hypothesis is needed: the polynomial bound is already
carried by `hf : Poly f`. -/
theorem realizeAtlas
    {f : Tally × Tally → List AdaptiveTape.NativeSite.AstraMint.PhaseRow}
    (hf : Poly f)
    (hf_eq : ∀ (n m : ℕ) (hn : n.Prime),
      f (tally n, tally m) = AdaptiveTape.NativeSite.AstraMint.atlas hn m)
    (hpR : Realizes r p) (hgR : Realizes r g) :
    r.Has (fun i => AdaptiveTape.NativeSite.AstraMint.atlas (hp i) (g i)) := by
  have hpair : r.Has (fun i => (tally (p i), tally (g i))) :=
    hpR.pair hgR
  have h := hpair.thenDo hf
  convert h using 1
  funext i
  exact (hf_eq (p i) (g i) (hp i)).symm

#print axioms realizeAtlas
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

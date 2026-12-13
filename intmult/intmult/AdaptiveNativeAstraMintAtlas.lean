/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintProduct
import AdaptiveNativeAstraMintPath
import AdaptiveNativeSiteCompiler

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

abbrev PhaseRow := Tally × List (List Word)

/-- One dense, joint phase block. The first coordinate stays on the same
clock. The last two coordinates have the exact `legalFactors` orientation. -/
def phaseRow {p b : ℕ} (hp : p.Prime) (hb : 0 < b) : PhaseRow := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero b := ⟨hb.ne'⟩
  let A : Fin b → Fin (phaseRadixAt p b) → Fin (phaseRadixAt p b) → ZMod p :=
    fun i => phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val
  exact (tally (phaseRadixAt p b),List.ofFn (fun j => List.ofFn (phaseOnlyWordMatrix (phaseWords A) j)))

/-- ABI for the separate cyclotomic-coefficient generator: one row per
possible radix; never one entry per full clock coordinate. -/
def atlas {p : ℕ} (hp : p.Prime) (g : ℕ) : List PhaseRow :=
  List.ofFn (fun i : Fin g => phaseRow hp (Nat.succ_pos i.val))

variable {I : Type} {r : Regime I} {p g b : I → ℕ} {hp : ∀ i, (p i).Prime}

theorem readAtlas (h : r.Has (fun i => atlas (hp i) (g i)))
    (hb : Realizes r b) (lo : ∀ i, 0 < b i) (hi : ∀ i, b i ≤ g i) :
    r.Has (fun i => phaseRow (hp i) (lo i)) := by
  have a := fetch h (fun i => ⟨b i - 1, by have := lo i; have := hi i; omega⟩)
    (hb.minused (Realizes.fix 1))
  convert a using 1
  funext i; congr 1; exact (Nat.sub_add_cancel (lo i)).symm

theorem spanFigure {ts : I → List (ℕ × ℕ)} (h : r.Has (fun i => atlas (hp i) (g i)))
    (ht : r.Has (fun i => (ts i).map (tile 0)))
    (hs : ∀ i, ∀ t ∈ ts i, 0 < t.2 ∧ t.2 ≤ g i) :
    Figure r (fun i => span (p i) (ts i)) := by
  have prod := mapped ht (fun i t => tally (t.2 * phaseRadixAt (p i) t.2 * t.2)) (by
    intro J s u a t tm hv
    have hb := toNum (spart hv)
    have d := readAtlas (a.has h) hb (fun k => (hs _ _ (tm k)).1) (fun k => (hs _ _ (tm k)).2)
    exact cash ((hb.times (toNum (fpart d))).times hb))
  apply binaryProduct
  simpa only [List.map_map,Function.comp_def] using prod

#print axioms readAtlas
#print axioms spanFigure
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

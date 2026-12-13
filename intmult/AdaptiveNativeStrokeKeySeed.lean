/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGeometry
import AdaptiveNativeStrokeKeyFuel
import AdaptiveNativeStrokeMasksPoly
import AdaptiveNativeStrokeBitWords
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokePackRead

/-! # Stroke key seed: Poly on `Core` to masks, far-word rows and `N^8` fuel

Chapters 03 (deterministic elementary enumerations) and 04 (trace by
construction, finite loops) of `intmult-handoff/completion-proof`.

All parameters `p k` vary.  On input `Core`, computed from
`StrokeGeometry` (`Control.dimensions`) and `StrokeKeyFuel`
(`KeyFuel35.keyFuel`), this file builds a `Poly` map to
`(List (List Bool), List Incidence.Row, Tally)`:

* masks: `MasksPoly34.masksPoly` at `(tally (2*p-1), tally p, tally (2^(2*p-1)))`,
  the last tally being the first component of `keyFuel`;
* rows: `BitWords34.farWordsT` at
  `(tally (2*p-1), tally k, tally (2^k), tally ((2^k)^(2*p-1)))`;
* fuel: the fourth component of `keyFuel`, i.e. `tally (N^8)` for
  `N = Fintype.card (Lbl p k) = ((2^k)^(2*p-1))^(2*p-1)`.

Exact on `core p k` when `0 < p` and `1 ≤ k` (`keySeed_eq`, with the
second component kept explicit as `List.ofFn fun i => Incidence.row
(wordEquiv (2*p-1) k).symm i`, where the local `wordEquiv` is the
inverse direction `Word ≃ Fin`, so its `.symm` is the enumeration of
`BitWords34.wordEquiv`).  No assignments, no inner branch.
Namespace `AdaptiveTape.StrokeMinor.KeySeed37`. -/

namespace AdaptiveTape.StrokeMinor.KeySeed37

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.Control
open AdaptiveTape.StrokeMinor.KeyFuel35
open AdaptiveTape.StrokeMinor.MasksPoly34
open AdaptiveTape.StrokeMinor.BitWords34
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.PackRead
open AdaptiveTape.StrokeMinor.SupportCover

noncomputable section

/-- The key-fuel input read off a `Core`: `(tally p, tally k, tally N)`
with `N` the label-count component. -/
def keyInput (z : Core) : Tally × Tally × Tally :=
  (z.1, z.2.1, z.2.2.2.2)

theorem keyInput_poly : Poly keyInput := by
  have h : Poly (fun z : Core => (z.1, z.2.1, z.2.2.2.2)) := by fun_prop
  exact h

/-- Support masks, in `supportList` order. -/
def masksPart (z : Core) : List (List Bool) :=
  masksPoly ((dimensions z).2.1, z.1, (keyFuel (keyInput z)).1)

theorem masksPart_poly : Poly masksPart := by
  have hh : Poly (fun z : Core => (dimensions z).2.1) :=
    dimensions_poly.sndCompose.fstCompose
  have hp : Poly (fun z : Core => z.1) := by fun_prop
  have htop : Poly (fun z : Core => (keyFuel (keyInput z)).1) :=
    (keyInput_poly.compose keyFuel_poly).fstCompose
  exact (hh.pair (hp.pair htop)).compose masksPoly_poly

/-- Far-word rows, in the `wordEquiv` order of `farWordsT`. -/
def rowsPart (z : Core) : List Incidence.Row :=
  farWordsT ((dimensions z).2.1, z.2.1, (dimensions z).2.2.1, (dimensions z).2.2.2.1)

theorem rowsPart_poly : Poly rowsPart := by
  have hh : Poly (fun z : Core => (dimensions z).2.1) :=
    dimensions_poly.sndCompose.fstCompose
  have hk : Poly (fun z : Core => z.2.1) := by fun_prop
  have hrad : Poly (fun z : Core => (dimensions z).2.2.1) :=
    dimensions_poly.sndCompose.sndCompose.fstCompose
  have hword : Poly (fun z : Core => (dimensions z).2.2.2.1) :=
    dimensions_poly.sndCompose.sndCompose.sndCompose.fstCompose
  exact (hh.pair (hk.pair (hrad.pair hword))).compose farWordsT_poly

/-- The fuel tally `N^8`, fourth component of `keyFuel`. -/
def fuelPart (z : Core) : Tally :=
  (keyFuel (keyInput z)).2.2.2

theorem fuelPart_poly : Poly fuelPart :=
  (keyInput_poly.compose keyFuel_poly).sndCompose.sndCompose.sndCompose

/-- The key-seed map on `Core`. -/
def keySeed (z : Core) : List (List Bool) × List Incidence.Row × Tally :=
  (masksPart z, rowsPart z, fuelPart z)

theorem keySeed_poly : Poly keySeed :=
  masksPart_poly.pair (rowsPart_poly.pair fuelPart_poly)

/-- The enumeration equivalence in the `Word ≃ Fin` direction, so that
`(wordEquiv h k).symm i` is the `i`-th far word. -/
noncomputable def wordEquiv (h k : ℕ) :
    FarRectangles.Word h k ≃ Fin ((2 ^ k) ^ h) :=
  (BitWords34.wordEquiv h k).symm

/-- **Exact key seed on `core p k`** (`0 < p`, `1 ≤ k`): support masks in
`supportList` order, far-word rows as
`List.ofFn fun i => Incidence.row (wordEquiv (2*p-1) k).symm i`, and the
fuel tally `(Fintype.card (Lbl p k))^8`. -/
theorem keySeed_eq {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    keySeed (core p k) =
      ((supportList (2 * p - 1) p).map maskOfSupport,
        List.ofFn fun i : Fin ((2 ^ k) ^ (2 * p - 1)) =>
          Incidence.row ((wordEquiv (2 * p - 1) k).symm i),
        tally ((Fintype.card (Lbl p k)) ^ 8)) := by
  have hN : Fintype.card (Lbl p k) = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1) := by
    rw [← card_Lbl_pow, card_word]
  have hkey := keyFuel_tally_exact hp hk hN
  have hdim : dimensions (core p k) = geometry p k := dimensions_eq hp k
  have hcard : Fintype.card (Word p (2 ^ k)) = (2 ^ k) ^ (2 * p - 1) :=
    card_word p (2 ^ k)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- masks
    show masksPoly ((dimensions (core p k)).2.1, (core p k).1,
      (keyFuel (keyInput (core p k))).1) = _
    rw [hdim]
    have hkin : keyInput (core p k)
        = (tally p, tally k, tally (Fintype.card (Lbl p k))) := rfl
    rw [hkin, hkey]
    show masksPoly (tally (2 * p - 1), tally p, tally (2 ^ (2 * p - 1))) = _
    exact masksPoly_tally (2 * p - 1) p
  · -- far-word rows
    show farWordsT ((dimensions (core p k)).2.1, (core p k).2.1,
      (dimensions (core p k)).2.2.1, (dimensions (core p k)).2.2.2.1) = _
    rw [hdim]
    show farWordsT (tally (2 * p - 1), tally k, tally (2 ^ k),
      tally (Fintype.card (Word p (2 ^ k)))) = _
    rw [hcard, farWordsT_tally]
    show (List.ofFn fun I => List.ofFn fun j => List.ofFn ((BitWords34.wordEquiv (2 * p - 1) k) I j)) =
      List.ofFn fun i => Incidence.row ((wordEquiv (2 * p - 1) k).symm i)
    rfl
  · -- fuel
    show (keyFuel (keyInput (core p k))).2.2.2 = _
    have hkin : keyInput (core p k)
        = (tally p, tally k, tally (Fintype.card (Lbl p k))) := rfl
    rw [hkin, hkey]

/-- Headline: polynomial effective order of the nested rectangle keys,
uniformly in all parameters. -/
theorem keySeed_main {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    Poly keySeed ∧
    keySeed (core p k) =
      ((supportList (2 * p - 1) p).map maskOfSupport,
        List.ofFn fun i : Fin ((2 ^ k) ^ (2 * p - 1)) =>
          Incidence.row ((wordEquiv (2 * p - 1) k).symm i),
        tally ((Fintype.card (Lbl p k)) ^ 8)) :=
  ⟨keySeed_poly, keySeed_eq hp hk⟩

#print axioms keySeed_poly
#print axioms keySeed_eq
#print axioms keySeed_main

end

end AdaptiveTape.StrokeMinor.KeySeed37
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedEndpoint
import AdaptiveWalshPieceBankStage

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- One mask ruler and two live labels shared by all candidates in the bank. -/
abbrev WalshPackedRouteHeader := Tally × (Word × Word)

/-- Take the payload only if both endpoints match the actual packed row. -/
def walshPackedRouteKeep {A : Type} (b : ℕ)
    (p : WalshPackedRouteHeader × (Word × A)) : List A :=
  bif walshPackedEndpointMatch b ((p.1.1, p.2.1), p.1.2.1) then
    bif walshPackedEndpointMatch b ((p.1.1, p.2.1), p.1.2.2) then [p.2.2] else []
  else []

theorem walshPackedRouteKeep_poly {A : Type} [Codec A] (b : ℕ) :
    Poly (walshPackedRouteKeep (A := A) b) := by
  have h₁ : Easy (fun p : WalshPackedRouteHeader × (Word × A) =>
      ((p.1.1, p.2.1), p.1.2.1)) := by fun_prop
  have h₂ : Easy (fun p : WalshPackedRouteHeader × (Word × A) =>
      ((p.1.1, p.2.1), p.1.2.2)) := by fun_prop
  have keep : Easy (fun p : WalshPackedRouteHeader × (Word × A) => [p.2.2]) := by fun_prop
  unfold walshPackedRouteKeep
  exact Poly.choose (h₁.poly.compose (walshPackedEndpointMatch_poly b))
    (Poly.choose (h₂.poly.compose (walshPackedEndpointMatch_poly b)) keep.poly
      (Easy.const []).poly) (Easy.const []).poly

/-- One ordered pass over row/payload pairs, with no count or selector bit
stored alongside each row. -/
def walshPackedChargedRoute {A : Type} (b : ℕ)
    (p : WalshPackedRouteHeader × List (Word × A)) : List A :=
  (polyPush (walshPackedRouteKeep b) p).flatten

theorem walshPackedChargedRoute_poly {A : Type} [Codec A] (b : ℕ) (a : A) :
    Poly (walshPackedChargedRoute (A := A) b) :=
  (Poly.push ([], ([], [])) ([], a) (walshPackedRouteKeep_poly b)).compose Easy.flatten.poly

theorem walshPackedChargedRoute_correct {L b t : ℕ} {A : Type}
    (rows : List (WalshChargedWireRow L b t)) (payload : WalshChargedWireRow L b t → A)
    (v w : BitLabel L b) :
    walshPackedChargedRoute b
      ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten,
                  (List.ofFn fun i : Fin L => walshChargedLetterWord (w i)).flatten)),
        rows.map (fun r => (walshChargedWireBits r, payload r))) =
      (rows.filter (fun r => walshChargedEndpointTest (walshChargedWireDecode r) v &&
        walshChargedEndpointTest (walshChargedWireDecode r) w)).map payload := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hv := Bool.eq_iff_iff.mpr (walshPackedEndpointMatch_correct r v)
    have hw := Bool.eq_iff_iff.mpr (walshPackedEndpointMatch_correct r w)
    simp only [walshPackedChargedRoute, polyPush] at ih
    simp only [walshPackedChargedRoute, polyPush, List.map_cons, List.flatten_cons,
      List.filter_cons]
    rw [ih]
    simp only [walshPackedRouteKeep, hv, hw]
    cases walshChargedEndpointTest (walshChargedWireDecode r) v <;>
      cases walshChargedEndpointTest (walshChargedWireDecode r) w <;> simp

/-- Applied to the generated charged table tagged by coefficient words, the
physical selection returns precisely the input required by the visit bank. -/
theorem walshPackedChargedRoute_piece (k : ℕ) (e : WalshPieceEndpoints k) :
    let L := 2 * walshHalfLabels k
    let b := walshAlphabetExponent k
    walshPackedChargedRoute b
      ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (e.1 i)).flatten,
                  (List.ofFn fun i : Fin L => walshChargedLetterWord (e.2 i)).flatten)),
        (walshChargedWireRows L b (walshHalfLabels k)).map (fun r =>
          (walshChargedWireBits r, walshRectangleAtCoefficientWord k (.inl (walshChargedWireDecode r))))) =
      walshPieceChargedStage k e.1 e.2 := by
  dsimp only
  rw [walshPackedChargedRoute_correct, walshPieceChargedStage_eq_rows]
  rfl

end AdaptiveTape

#print axioms AdaptiveTape.walshPackedChargedRoute_piece
#print axioms AdaptiveTape.walshPackedChargedRoute_poly
#print axioms AdaptiveTape.walshPackedChargedRoute_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

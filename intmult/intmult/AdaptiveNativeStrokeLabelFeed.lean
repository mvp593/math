/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePackRead
import AdaptiveNativeStrokeWordsWire
import AdaptiveNativeStrokeHammingWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open WordsWire31 PackRead
noncomputable section
set_option maxHeartbeats 650000

abbrev Geometry := Tally × Tally × Tally × Tally × Tally
abbrev Generator := Tally × Tally × Tally → List (List Tally)
def geometry (p k : ℕ) : Geometry :=
  (tally p,tally (2*p-1),tally (2^k),tally (Fintype.card (Word p (2^k))),tally (Fintype.card (Lbl p k)))

def feed (words : Generator) (q : Geometry) : LabelFeed :=
  let W := words (q.2.2.1,q.2.1,q.2.2.2.1)
  let V := words (q.2.2.2.1,q.2.1,q.2.2.2.2)
  (q.1,labelWords (W,V))

theorem feed_poly {words : Generator} (h : Poly words) : Poly (feed words) := by
  have hw : Poly (fun q : Geometry => (q.2.2.1,q.2.1,q.2.2.2.1)) := by fun_prop
  have hv : Poly (fun q : Geometry => (q.2.2.2.1,q.2.1,q.2.2.2.2)) := by fun_prop
  exact Easy.fst.poly.pair (((hw.compose h).pair (hv.compose h)).compose labelWords_poly)

def Enumerates (words : Generator) := ∀ L m : ℕ,
    words (tally L,tally m,tally (L^m)) = List.ofFn fun i : Fin (L^m) =>
      List.ofFn fun j : Fin m => tally (((Digits.packEquiv L m).symm i) j).val

private theorem words_at {words : Generator} (h : Enumerates words) (L m N : ℕ) (e : N = L^m) :
    words (tally L,tally m,tally N) = List.ofFn fun i : Fin N =>
      List.ofFn fun j : Fin m => tally (((Digits.packEquiv L m).symm (finCongr e i)) j).val := by
  subst N
  exact h L m

theorem feed_eq {words : Generator} (h : Enumerates words) (p k : ℕ) :
    feed words (geometry p k) = labelFeed p k := by
  let M := Fintype.card (Word p (2^k))
  let N := Fintype.card (Lbl p k)
  let W := fun i : Fin M => (Digits.packEquiv (2^k) (2*p-1)).symm (finCongr (card_word p (2^k)) i)
  let V := fun i : Fin N => (Digits.packEquiv M (2*p-1)).symm (finCongr (card_Lbl_pow p k).symm i)
  simp only [feed,geometry,labelFeed]
  rw [words_at h _ _ M (card_word p (2^k)),words_at h _ _ N (card_Lbl_pow p k).symm,
    ofFn_encLabel_symm]
  exact congrArg (fun z => (tally p,z)) (labelWords_ofFn_nat (fun i j => (W i j).val) V)

#print axioms feed_poly
#print axioms feed_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

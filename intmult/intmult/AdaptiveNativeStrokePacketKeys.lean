/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeInnerKeys
import AdaptiveNativeStrokeOuterKeys
import AdaptiveNativeStrokeKeySeed
import AdaptiveNativeStrokeKeyCap

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot Incidence KeySeed37 BitWords34 PackRead
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512

/-- Both levels reuse the same support masks. The outer lookup alphabet
is the ordered result of the inner pass, not supplied by the caller. -/
def packetKeys (q : Core) :=
  let d := keySeed q
  let l := innerKeys ((q.2.1,q.2.2.1),d.2.2,d.1)
  outerKeys ((l,d.2.1,d.2.2),d.1)

theorem packetKeys_poly : Poly packetKeys := by
  have k : Poly (fun q : Core => (q.2.1,q.2.2.1)) := by fun_prop
  have a := keySeed_poly.compose Easy.fst.poly
  have b := keySeed_poly.compose Easy.snd.poly
  have c := b.compose Easy.snd.poly
  have l := (k.pair (c.pair a)).compose innerKeys_poly
  exact ((l.pair b).pair a).compose outerKeys_poly

theorem packetKeys_exact {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ l : List (HammingRectangleKey p k hp), l.Perm Finset.univ.toList ∧
      packetKeys (core p k) = l.map Incidence.key := by
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := KeyCap.strokeKeyCaps hp hk
  obtain ⟨l,hl,he⟩ := innerKeys_exact hp h₂ h₃
  have hN : Fintype.card (Lbl p k) = ((2^k)^(2*p-1))^(2*p-1) := by
    rw [← card_Lbl_pow,card_word]
  unfold packetKeys
  rw [keySeed_eq hp hk,hN]
  dsimp only [core]
  rw [he]
  exact outerKeys_exact l hl (wordEquiv (2*p-1) k) h₁ h₄

#print axioms packetKeys_poly
#print axioms packetKeys_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

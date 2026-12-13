/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLane
import AdaptiveWalshFlexDetach
import AdaptiveWalshFlexLiveMAC
import AdaptiveWalshFlexFlow

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 430000
variable {P : Parent}

def accumulate (q : HermiteFraction) (r s : Lane P.k) (x a : P.Bank) :=
  transfer (P:=P) (walshGrainMulAdd q) r s x a

theorem live_mac (q : HermiteFraction) (r s : Lane P.k) (x a : P.Bank) :
    live (laneSite P s) (accumulate q r s x a) =
      List.ofFn fun j : Fin (laneSite P s).N => Dusk.mark (walshGrainMulAdd q
        (x ((laneSite P r).emb j)) (a ((laneSite P s).emb j))) := by
  apply congrArg List.ofFn
  funext j
  exact congrArg Dusk.mark (transfer_live (P:=P) (walshGrainMulAdd q) r s x a j)

theorem lane_le (P : Parent) (s : Lane P.k) : (laneSite P s).N ≤ count (A P.k) P.s := by
  have h := Fintype.card_le_of_injective _ (laneSite P s).emb.injective
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact h

variable {I : Type} (p : I → Parent) (r s : (i : I) → Lane (p i).k)
  (q : I → HermiteFraction) (x a : (i : I) → (p i).Bank)

theorem laneScan (short : ∀ i, coeffWidth (q i) ≤ (p i).k + 1) :
    BoundedTask (fun i => (coeffWidth (q i)+1)*(p i).volume) (fun i => (p i).volume)
      (fun i => send (q i,live (laneSite (p i) (r i)) (x i),live (laneSite (p i) (s i)) (a i)))
      (fun i => send (live (laneSite (p i) (s i)) (accumulate (q i) (r i) (s i) (x i) (a i)))) := by
  simp only [live_mac]
  exact scanSlice p (fun i => (laneSite (p i) (s i)).N) q (fun i => lane_le _ _) short
    (fun i => x i ∘ (laneSite (p i) (r i)).emb) (fun i => a i ∘ (laneSite (p i) (s i)).emb)

theorem laneInstall : BoundedTask (fun i => (p i).volume) (fun i => (p i).volume)
    (fun i => send (parked (laneSite (p i) (s i)) (a i),
      live (laneSite (p i) (s i)) (accumulate (q i) (r i) (s i) (x i) (a i))))
    (fun i => bank (accumulate (q i) (r i) (s i) (x i) (a i))) := by
  have h := attach (fun i => laneSite (p i) (s i)) (fun i => accumulate (P:=p i) (q i) (r i) (s i) (x i) (a i))
  exact h.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg (fun z => send (z,live (laneSite (p i) (s i)) (accumulate (q i) (r i) (s i) (x i) (a i))))
      (transfer_saved (P:=p i) (walshGrainMulAdd (q i)) (r i) (s i) (x i) (a i))) (fun _ => rfl)

#print axioms laneScan
#print axioms laneInstall
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

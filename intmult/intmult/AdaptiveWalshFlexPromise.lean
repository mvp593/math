/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEntries

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open private fits_decodeBit decodeBit from OAI.Computability.IntegerMultiplication.Code.Repeat
noncomputable section
set_option maxHeartbeats 420000
variable {X Y : Type} [Codec Y] {r : Regime X}

def restrictTo (r : Regime X) (p : X → Prop) : Regime (Subtype p) :=
  ⟨fun i => r.scale i.val,fun i => r.header i.val,r.gauge.map Subtype.val⟩

theorem restrict_access (r : Regime X) (p : X → Prop) : Access (restrictTo r p) r Subtype.val :=
  ⟨fun _ => rfl,Regime.self⟩

/-- Run only the selected algorithm, so that each branch may rely on its
own promise and need not terminate outside that promise. -/
theorem dispatchHas {p : X → Prop} [DecidablePred p] {f : X → Y}
    (test : r.Has (fun i => decide (p i)))
    (yes : (restrictTo r p).Has (fun i => f i.val))
    (no : (restrictTo r (fun i => ¬p i)).Has (fun i => f i.val)) : r.Has f := by
  obtain ⟨d,C,run⟩ := Mint.bounded_of_has yes
  obtain ⟨e,D,skip⟩ := Mint.bounded_of_has no
  obtain ⟨c,A,hc⟩ := run.forget
  obtain ⟨b,B,hb⟩ := skip.forget
  let u i := C*(r.scale i+1)^d
  let v i := D*(r.scale i+1)^e
  have du : Dom r.scale u := (Dom.const _ C).mul (((Dom.base _).add (Dom.const _ 1)).pow d)
  have dv : Dom r.scale v := (Dom.const _ D).mul (((Dom.base _).add (Dom.const _ 1)).pow e)
  apply (Regime.Small.pair test (Regime.self (r:=r))).chain
  refine ⟨_,du.add dv,decodeBit b c,A+B+8,?_⟩
  intro i env deck
  change Fits env (decodeBit b c) (pile 0 (.fork (.atom (decide (p i))) (r.header i)) deck)
    (pile 0 (send (f i)) deck) ((A+B+8)*(u i+v i+1))
  have bound : A*(u i+1)+B*(v i+1)+8 ≤ (A+B+8)*(u i+v i+1) := by
    have l := Nat.mul_le_mul_left A (show u i+1 ≤ u i+v i+1 by omega)
    have g := Nat.mul_le_mul_left B (show v i+1 ≤ u i+v i+1 by omega)
    rw [Nat.add_mul,Nat.add_mul A B]; omega
  by_cases q : p i
  · rw [decide_eq_true q]
    exact (fits_decodeBit (b:=true) (c:=b) (d:=c) (hc ⟨i,q⟩ env deck)).mono
      (show A*(u i+1)+4+4 ≤ _ by omega)
  · rw [decide_eq_false q]
    exact (fits_decodeBit (b:=false) (c:=b) (d:=c) (hb ⟨i,q⟩ env deck)).mono
      (show B*(v i+1)+4+4 ≤ _ by omega)

#print axioms dispatchHas
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

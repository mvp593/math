/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentSeed

namespace AdaptiveTape.StrokeEnvelope
open OAI.Computability.NearSquareRoot
open private shTime shRoom shState shLocal shVol shScale shR shS from AdaptiveWalshMomentSweep
open private volume ticks room from AdaptiveWalshMomentFold
set_option maxHeartbeats 600000

/-- Separate the cost of issuing the header and coefficients from the cost
of visiting the physical records. In particular, the setup price is never
multiplied by the number of sites. -/
theorem envelope (k m b r n setup qSize bank V : ℕ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : n ≤ r) (hb : b ≤ 2*k+2)
    (hV : r*(m*(384*k+24))+1 = V) (hbank : bank ≤ r*(m*(384*k+24)+2)+1) :
    let B := walshSeededSweepBudget k m b r n setup qSize bank
    B.1 ≤ setup + 2*qSize + 1000000*(b+1)*V*(n+1) ∧
    B.2 ≤ setup + 2*qSize + 1000000*V := by
  let g : SweepShape := (k,m,b,r,n)
  let D := m*(384*k+24)
  have hD : 384*k+24 ≤ D := by simpa only [one_mul] using Nat.mul_le_mul_right (384*k+24) hm
  have hDV : D ≤ r*D := by simpa using Nat.mul_le_mul_right D hr
  have hrD : r ≤ r*D := by simpa using Nat.mul_le_mul_left r (show 1 ≤ D by omega)
  change r*D+1 = V at hV
  change bank ≤ r*(D+2)+1 at hbank
  rw [Nat.mul_add] at hbank
  have hv : shVol g ≤ 8*D := by
    change (m+1)*(768*k+2*b+52) ≤ 8*(m*(384*k+24))
    calc _ ≤ (2*m)*(4*(384*k+24)) := Nat.mul_le_mul (by omega) (by omega)
         _ = _ := by ring
  have hprep : 12*((m+1)*(FixedPoint.componentBits k+2)) ≤ 24*D := by
    unfold FixedPoint.componentBits D
    calc _ ≤ 12*((2*m)*(384*k+24)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
         _ = _ := by ring
  have hs : shState g ≤ 56*V := by
    change (r+n+5)*shVol g ≤ _
    calc _ ≤ (7*r)*(8*D) := Nat.mul_le_mul (by omega) hv
         _ = 56*(r*D) := by ring
         _ ≤ _ := by omega
  have hl : shLocal g ≤ 24*V := by
    change (r+2)*shVol g ≤ _
    calc _ ≤ (3*r)*(8*D) := Nat.mul_le_mul (by omega) hv
         _ = 24*(r*D) := by ring
         _ ≤ _ := by omega
  have hroom : shRoom g ≤ 132000*V := by
    change 4*shState g + 4*shLocal g + 16400*shVol g ≤ _
    omega
  have ht : shTime g + 1 ≤ 200000*(b+1)*V := by
    have hcost : ((16384*b+12)*shVol g+1)*r ≤ 131073*(b+1)*V := by
      calc _ ≤ ((16384*(b+1))*(8*D)+(b+1)*D)*r := by
                apply Nat.mul_le_mul_right
                exact Nat.add_le_add (Nat.mul_le_mul (by omega) hv) (Nat.mul_pos (by omega) (by omega))
           _ = 131073*(b+1)*(r*D) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    change 4*shState g + 4*shLocal g + ((16384*b+12)*shVol g+1)*r + 1 ≤ _
    rw [Nat.mul_assoc 131073] at hcost
    rw [Nat.mul_assoc 200000]
    have : V ≤ (b+1)*V := by simpa using Nat.mul_le_mul_right V (show 1 ≤ b+1 by omega)
    omega
  dsimp only [g] at ht hs hroom
  intro B
  dsimp only [B,walshSeededSweepBudget]
  constructor
  · have ht' := Nat.mul_le_mul_right n ht
    have hslack : V ≤ (b+1)*V := by simpa using Nat.mul_le_mul_right V (show 1 ≤ b+1 by omega)
    rw [Nat.mul_assoc 200000, Nat.mul_assoc 200000] at ht'
    rw [Nat.mul_add _ n, Nat.mul_one, Nat.mul_assoc 1000000, Nat.mul_assoc 1000000]
    omega
  · exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))

#print axioms envelope
end AdaptiveTape.StrokeEnvelope
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

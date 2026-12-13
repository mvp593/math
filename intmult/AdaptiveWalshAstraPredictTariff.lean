/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictHorner
import AdaptiveWalshAstraPredictCongruence
import AdaptiveWalshWidthBudget

/-! Both pencil initialization and the numerator MACs have short exact
coefficients. A shift count of full-record scans covers each such work
marker in time. The peak charge is only a constant number of banks. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Filter
open private tallyToGrid tallyToGrid_poly tallyToGrid_spec from AdaptiveWalshWireProducersCoeffs
open private halfCount numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private hermiteSignedAdd_width from AdaptiveHermiteTapeArithmetic
noncomputable section
set_option maxHeartbeats 800000

def pencil (k : ℕ) : HermiteFraction := (tallyToGrid (tally (walshQueryCount k)),[false,true])

theorem pencil_correct (k : ℕ) :
    hermiteFractionValid (pencil k) ∧ hermiteFractionValue (pencil k) = halfCount k := by
  simp [pencil,hermiteFractionValue,hermiteFractionValid,halfCount,tallyToGrid_value]

theorem pencil_has : Mint.width.Has pencil :=
  (Mint.queries.thenDo tallyToGrid_poly).ez (Easy.identity.pair (Easy.const [false,true]))

theorem mac (k n : ℕ) (hn : n ≤ walshWindowDegree k) {w : ℕ} (x a : Dusk.Grain w) :
    walshGrainMulAdd (coefficient k n) x a = walshGrainMulAdd (exactFraction (numeratorCoeff k n)) x a :=
  Mac.substitute (coefficient_correct k n hn).1 (coefficient_correct k n hn).2 x a

theorem init (k : ℕ) {w : ℕ} (x : Dusk.Grain w) :
    walshGrainMulAdd (pencil k) x 0 = walshGrainMulAdd (exactFraction (halfCount k)) x 0 :=
  Mac.substitute (pencil_correct k).1 (pencil_correct k).2 x 0

theorem shifts_eventual : ∀ᶠ k : ℕ in atTop, walshShiftCount k ≤ k := by
  filter_upwards [walshBatchWidth_pow_fits 1] with k h
  rw [pow_one] at h
  have h₁ : walshShiftCount k ≤ walshBatchWidth k := Nat.le_mul_of_pos_right _ (by positivity)
  exact (h₁.trans (Nat.le_mul_of_pos_left _ (show 0 < Nat.log 2 k+1 by omega))).trans (h.trans (by omega))

theorem query_four (k : ℕ) : walshQueryCount k ^ 4 ≤ walshShiftCount k := by
  have hq : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have h : 1 ≤ walshShiftDegree k := by rw [walshShiftDegree,walshQueryCount_clog]; omega
  exact ((Nat.pow_le_pow_right hq (by decide : 4 ≤ 6)).trans (walshQueryCount_pow_six_le k)).trans
    (Nat.pow_le_pow_left (show 2 ≤ (2:ℕ)^walshShiftDegree k from
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)) _)

theorem bits_le (k : ℕ) : bits k ≤ 2600 * walshShiftCount k := by
  let q := walshQueryCount k
  have hq : 0 < q := by unfold q walshQueryCount; positivity
  have h₁ : 1 ≤ q^2 := Nat.one_le_pow _ _ hq
  have h₂ : q ≤ q^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hq
  have h₃ : q^2 ≤ q^4 := Nat.pow_le_pow_right hq (by decide)
  have hd : walshShiftDegree k ≤ q := by
    rw [walshShiftDegree,walshQueryCount_clog]
    have := Nat.lt_two_pow_self (n := walshQueryExponent k)
    unfold q walshQueryCount; omega
  have l : walshWindowDegree k ≤ 28*q^2 := by
    have t := (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 6 hd))
    unfold walshWindowDegree walshWindowRadius walshShiftMoment
    rw [show q * (6*q) = 6*q^2 by ring] at t
    change 4 * (Nat.sqrt (q * (6 * walshShiftDegree k)) + 1) ≤ _
    omega
  have s := Nat.mul_le_mul l l
  have b := Nat.mul_le_mul (show 1+(q+walshWindowDegree k)+walshWindowDegree k ≤ 58*q^2 by omega) l
  rw [show 28*q^2*(28*q^2) = 784*q^4 by ring] at s
  rw [show 58*q^2*(28*q^2) = 1624*q^4 by ring] at b
  refine le_trans ?_ (Nat.mul_le_mul_left _ (query_four k))
  change Radix.width (q+walshWindowDegree k) _ ≤ 2600*q^4
  unfold Radix.width; omega

def cost (a : HermiteFraction) := a.1.2.length + a.2.length + 1

theorem cost_pencil (k : ℕ) : cost (pencil k) ≤ 6000 * walshShiftCount k := by
  have h := (tallyToGrid_spec (tally (walshQueryCount k)) (false, [])).2
  change (tallyToGrid (tally (walshQueryCount k))).2.length ≤ 0 + 2 * _ at h
  rw [tally_length] at h
  have z : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have q : walshQueryCount k ≤ walshShiftCount k :=
    by simpa using (Nat.pow_le_pow_right z (by decide : 1 ≤ 4)).trans (query_four k)
  simp only [cost,pencil,List.length_cons,List.length_nil]; omega

private theorem take_width (w : Word) (n : Tally) (h : ℕ) :
    cost (Radix.takeDigit ((w,tally h),n)) ≤ 2*h+5 := by
  have x : tally h ++ [()] = tally (h+1) := by simp [tally,List.replicate_add]
  simp only [Radix.takeDigit,cost,x,List.length_cons,List.length_nil]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (hermiteSignedAdd_width _ _) 1) 1) ?_
  rw [← sized,sized_length]
  simp [Carry.flash,fill]; omega

theorem cost_coefficient (k n : ℕ) : cost (coefficient k n) ≤ 6000 * walshShiftCount k := by
  refine (take_width _ _ (bits k)).trans ?_
  have := bits_le k
  have : 0 < walshShiftCount k := by unfold walshShiftCount; positivity
  omega

#print axioms mac
#print axioms init
#print axioms bits_le
#print axioms cost_pencil
#print axioms cost_coefficient
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedRouting
import AdaptiveWalshPartialXorPlan
import AdaptiveWalshQuadraticPhase

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier
open KernelNormalization Matrix SynchronizedPair
open scoped BigOperators
open private walshDictionarySize from AdaptiveWalshBinaryLabelCharts

private abbrev axes (m b p : ℕ) := BinaryQuery.Arity (p + 1) (walshDictionarySize m b - 1)

private def referenceChart (m b p : ℕ) :=
  walshGeneratedChargedChart m b p 0 (fun _ _ => false)

private def packPair (n : ℕ) :
    ((Fin 1 → Bits n) × (Fin 1 → Bits n)) ≃ₗ[ZMod 2] Bits (n + n) :=
  ((LinearEquiv.funUnique (Fin 1) (ZMod 2) (Bits n)).prodCongr
    (LinearEquiv.funUnique (Fin 1) (ZMod 2) (Bits n))).trans (splitBits n n).symm

private def centerIn (m b p : ℕ) :=
  (referenceChart m b p).trans ((packPair (walshDictionarySize m b)).prodCongr (packPair p))

private def centerOut (m b p : ℕ) :=
  let active := (LinearEquiv.prodComm (ZMod 2) _ _).trans (packPair (walshDictionarySize m b))
  (referenceChart m b p).trans (active.prodCongr (packPair p))

private theorem axes_split (m b p : ℕ) : axes m b p =
    (walshDictionarySize m b + walshDictionarySize m b) + (p + p) := by
  change (p + 1 + (1 + 2 * m * 2 ^ b - 1)) + (p + 1 + (1 + 2 * m * 2 ^ b - 1)) =
    ((1 + 2 * m * 2 ^ b) + (1 + 2 * m * 2 ^ b)) + (p + p)
  omega

private theorem dictionaryDot (m b : ℕ) (s t : Bits (walshDictionarySize m b)) :
    (walshRoutingGeometry m b).form s t = s ⬝ᵥ t := by
  change Matrix.toBilin' (1 : Matrix (Fin (walshDictionarySize m b)) _ (ZMod 2)) s t = _
  simp [Matrix.toBilin'_apply']

/-- The charged chirp is the dot product of two generated linear coordinates. -/
def walshChargedCenterPhase (m b p : ℕ) (x : Bits (axes m b p)) : ZMod 2 :=
  let z := referenceChart m b p x
  Neg.neg (z.1.1 0 ⬝ᵥ z.1.2 0)

/-- The coefficient matrix for the emitted center sign. -/
def walshChargedCenterCoefficients (m b p : ℕ) :=
  let e := (referenceChart m b p).toLinearMap
  let left := LinearMap.proj (0 : Fin 1) ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.fst _ _ _ ∘ₗ e
  let right := LinearMap.proj (0 : Fin 1) ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.fst _ _ _ ∘ₗ e
  Neg.neg (walshQuadraticMatrix left right)

theorem walshChargedCenterCoefficients_eval (m b p : ℕ) (x : Bits (axes m b p)) :
    x ⬝ᵥ (walshChargedCenterCoefficients m b p *ᵥ x) = walshChargedCenterPhase m b p x := by
  unfold walshChargedCenterCoefficients
  rw [Matrix.neg_mulVec, dotProduct_neg, walshQuadraticMatrix_eval]
  rfl

/-- Emit the two chirps, the two address changes, and the paid axis transforms
for the single center shared by all charged batches. -/
def walshChargedCenterPlan (m b p : ℕ) : Plan (axes m b p) 1 1 :=
  let s := signPass (walshChargedCenterPhase m b p)
  (s.seq (walshPartialXorPlan (axes_split m b p) (centerOut m b p) (centerIn m b p))).seq s

theorem walshChargedCenterPlan_calls (m b p : ℕ) :
    (walshChargedCenterPlan m b p).calls = 2 * walshDictionarySize m b := by
  simp only [walshChargedCenterPlan, Plan.calls, signPass, walshPartialXorPlan_calls,
    zero_add, add_zero, two_mul]

private theorem centerFactor (m b p : ℕ) :
    let χ := fun x => character (walshChargedCenterPhase m b p x)
    diagonal χ * partialChart (centerOut m b p) (centerIn m b p) * diagonal χ =
      BinaryQuery.query (u := walshDictionarySize m b - 1) (0 : Fin (p + 1)) := by
  classical
  intro χ
  have query : BinaryQuery.query (u := walshDictionarySize m b - 1) (0 : Fin (p + 1)) =
      Charged.transfer (walshRoutingGeometry m b).form (walshDictionarySize m b)
        (referenceChart m b p) (referenceChart m b p) :=
    walshGeneratedChargedChart_query m b p 0 (fun _ _ => false)
  rw [query]
  symm
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  let ref := referenceChart m b p
  let D := walshDictionarySize m b
  let B : LinearMap.BilinForm (ZMod 2) (Bits D) := (walshRoutingGeometry m b).form
  change (primeCommonKernel (C := Fin 1) binaryRoot B 1 D) (ref y) (ref x) =
    χ y * partialChart (centerOut m b p) (centerIn m b p) y x * χ x
  unfold primeCommonKernel
  simp only [Fintype.card_unique, invOf_eq_inv, Nat.cast_ofNat, inv_one,
    Units.val_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  have cross : ((centerOut m b p) y).1 ⬝ᵥ ((centerIn m b p) x).1 =
      B ((ref x).1.1 0) ((ref y).1.2 0) + B ((ref y).1.1 0) ((ref x).1.2 0) := by
    change Fin.append ((ref y).1.2 0) ((ref y).1.1 0) ⬝ᵥ
      Fin.append ((ref x).1.1 0) ((ref x).1.2 0) = _
    have bdot (a c : Bits D) : B a c = a ⬝ᵥ c := dictionaryDot m b a c
    rw [bdot, bdot, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have normal : (w : ℂ)^(D + D) = (2 : ℂ)⁻¹ ^ D := by
    rw [← two_mul, even_child_normalization]
  have spectator : ((centerOut m b p) y).2 = ((centerIn m b p) x).2 ↔ (ref x).2 = (ref y).2 :=
    (packPair p).injective.eq_iff.trans eq_comm
  change (if (ref x).2 = (ref y).2 then _ else _) = _
  by_cases he : (ref x).2 = (ref y).2
  · rw [ite_eq_left he]
    unfold partialChart
    rw [ite_eq_left (spectator.mpr he), normal, cross]
    have ph (x : Bits (axes m b p)) : walshChargedCenterPhase m b p x =
        -(B ((ref x).1.1 0) ((ref x).1.2 0)) := by
      change -(_ ⬝ᵥ _) = -B _ _
      exact congrArg Neg.neg (dictionaryDot m b _ _).symm
    have expand : B ((ref x).1.1 0 - (ref y).1.1 0) ((ref y).1.2 0 - (ref x).1.2 0) =
        walshChargedCenterPhase m b p y +
        (B ((ref x).1.1 0) ((ref y).1.2 0) + B ((ref y).1.1 0) ((ref x).1.2 0)) +
        walshChargedCenterPhase m b p x := by
      simp only [ph]
      simp only [map_sub, LinearMap.sub_apply]
      abel
    change _ * digitPhase binaryRoot (B ((ref x).1.1 0 - (ref y).1.1 0)
      ((ref y).1.2 0 - (ref x).1.2 0)) = _
    rw [expand]
    simp only [χ, character, AddChar.map_add_eq_mul]
    ring
  · rw [ite_eq_right he]
    unfold partialChart
    rw [ite_eq_right (fun e => he (spectator.mp e))]
    simp

theorem walshChargedCenterPlan_implements (m b p : ℕ) :
    Implements (walshChargedCenterPlan m b p) (BinaryQuery.query (0 : Fin (p + 1))) := by
  have sign := implements_sign (walshChargedCenterPhase m b p)
  have h := (sign.seq (walshPartialXorPlan_implements (axes_split m b p)
    (centerOut m b p) (centerIn m b p))).seq sign
  rw [centerFactor] at h
  exact h

def walshChargedCollectPlan (m b p : ℕ) (j : Fin (p + 1)) (v : BitLabel (2 * m) b) :
    Plan (axes m b p) 1 1 :=
  walshLinearXorPlan ((walshGeneratedChargedChart m b p j v).trans (referenceChart m b p).symm)

def walshChargedScatterPlan (m b p : ℕ) (j : Fin (p + 1)) (w : BitLabel (2 * m) b) :
    Plan (axes m b p) 1 1 :=
  walshLinearXorPlan ((referenceChart m b p).trans (walshGeneratedChargedChart m b p j w).symm)

theorem walshChargedEndpointPlans_calls (m b p : ℕ) (j : Fin (p + 1)) (w v : BitLabel (2 * m) b) :
    (walshChargedCollectPlan m b p j v).calls = 0 ∧ (walshChargedScatterPlan m b p j w).calls = 0 :=
  ⟨walshLinearXorPlan_calls _, walshLinearXorPlan_calls _⟩

/-- The three generated plans have the physical charged transfer semantics
for every pair of incident labels and every tensor width. -/
theorem walshChargedPlans_implements (m b p : ℕ) (j : Fin (p + 1)) (w v : BitLabel (2 * m) b) :
    Implements (((walshChargedScatterPlan m b p j w).seq (walshChargedCenterPlan m b p)).seq
      (walshChargedCollectPlan m b p j v))
      (Charged.transfer (walshRoutingGeometry m b).form (walshDictionarySize m b)
        (walshGeneratedChargedChart m b p j w) (walshGeneratedChargedChart m b p j v)) := by
  have sc : Implements (walshChargedScatterPlan m b p j w) (pushAddress (walshChargedScatter m b p j w)) :=
    walshLinearXorPlan_implements _
  have co : Implements (walshChargedCollectPlan m b p j v) (pushAddress (walshChargedCollect m b p j v)) :=
    walshLinearXorPlan_implements _
  have out := (sc.seq (walshChargedCenterPlan_implements m b p)).seq co
  rw [walshChargedGeneratedFactors] at out
  exact out

#print axioms walshChargedCenterPlan_calls
#print axioms walshChargedPlans_implements
#print axioms walshChargedCenterCoefficients_eval

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

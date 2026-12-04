import BVArchiveEnvelopeAggregate
import Artin.PrimeDistribution

open Filter
open scoped BigOperators

/-- The archived maximal Bombieri--Vinogradov source statement follows by
choosing the combined all-prefix modulus envelope. -/
theorem archived_bombieri_vinogradov_source :
    Artin.PrimeDistribution.BombieriVinogradovSource := by
  intro A eta hA hEta hEtaHalf
  let theta : ℝ := 1 / 2 - eta
  have hTheta0 : 0 < theta := by dsimp [theta]; linarith
  have hTheta : theta < 1 / 2 := by dsimp [theta]; linarith
  obtain ⟨C, hC, hSum⟩ :=
    archived_BV_error_envelope_sum_eventually
      theta A hTheta0 hTheta hA
  obtain ⟨T₀, hT₀, hControl⟩ :=
    PrimitiveRootPrimes.archivedBVErrorEnvelope_controls_prefixes A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSum, Filter.eventually_ge_atTop T₀] with T hST hT
  let Q : ℕ := Nat.floor (T ^ theta)
  let E : ℕ → ℝ := PrimitiveRootPrimes.archivedBVErrorEnvelope T A
  refine ⟨E, ?_, ?_, ?_⟩
  · intro q hq
    have hmem := Finset.mem_Icc.mp hq
    by_cases hq1 : q = 1
    · exact (hControl T hT q 0 0 hmem.1
        (by exact_mod_cast (show (0 : ℝ) ≤ T by linarith [hT₀, hT]))
        (by simp [hq1]) (by simp [hq1])).1
    · have hq2 : 1 < q := by omega
      exact (hControl T hT q 1 0 hmem.1
        (by exact_mod_cast (show (0 : ℝ) ≤ T by linarith [hT₀, hT]))
        (by omega) (Nat.coprime_one_left q)).1
  · intro q hq a ha hc N hNT
    have hmem := Finset.mem_Icc.mp hq
    have hbound := hControl T hT q a N hmem.1 hNT ha hc
    exact hbound.2
  · change (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        PrimitiveRootPrimes.archivedBVErrorEnvelope T A q) ≤ C * T / (Real.log T) ^ A
    calc
      _ ≤ C * (T / (Real.log T) ^ A) := hST
      _ = C * T / (Real.log T) ^ A := by ring

#print axioms archived_bombieri_vinogradov_source

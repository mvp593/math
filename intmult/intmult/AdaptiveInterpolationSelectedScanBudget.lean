/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationPreparedDivisionBudget

/-! End-to-end resource bound for the sample header, generated signed
numerators, and exact division, on the input ABI used by the dispatcher. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private sampleInterpolation_degree_add_one from AdaptiveInterpolationSampleHandoff
open private divisionSource divisionParameters from AdaptiveInterpolationPreparedDivisionBudget

private theorem selectedDivisionBudget (C d A e n : ℕ) :
    let r := sampleSplitCount n
    let h := sampleInterpolationHeight n
    let q := r + 1
    let terms := sampleInterpolationDegree n + 1
    let compact := 1344 * q ^ 2 + C * (256 * q ^ 2) ^ d
    let setup := A * (6 * q) ^ e
    let tick := 100000 * (n + 1) * (h + 1) + compact
    let D := max 5 (max (2 * d + 2) e)
    let K := 7000000 + 8192 + 8064 + 6 * C * 256 ^ d + A * 6 ^ e
    (86000 * (n + 1) + 8192 * q ^ 5 +
      (terms * (terms * tick + 110000 * (n + 1) + compact) + 6000 * (n + 1) + setup + 1) +
      716800 * (n + 1) * q ^ 2 * (h + 1) ≤ K * ((n + 1) * (r ^ 2 * h) + q ^ D)) ∧
    (max (max (86000 * (n + 1) + 64 * q ^ 2)
      (211000 * (n + 1) + 2 * compact + setup)) (180000 * (n + 1)) ≤
      K * (n + 1 + q ^ D)) := by
  intro r h q terms compact setup tick D K
  let N := n + 1
  let scan := N * (r ^ 2 * h)
  let P := q ^ D
  have hr : 1 ≤ r := sampleSplitCount_pos n
  have hh : 1 ≤ h := by
    change 1 ≤ Nat.clog 2 (2 * r)
    have bound := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 * r)
    by_contra! fail
    rw [show Nat.clog 2 (2 * r) = 0 by omega, pow_zero] at bound
    omega
  have qpos : 0 < q := Nat.succ_pos r
  have h1 : h + 1 ≤ 2 * h := by omega
  have rq : r + 1 ≤ 2 * r := by omega
  have T : terms ≤ 2 * r := by
    change sampleInterpolationDegree n + 1 ≤ 2 * sampleSplitCount n
    rw [sampleInterpolation_degree_add_one]
    exact Nat.sub_le ..
  have qSmall : q ≤ 2 * r := rq
  have sqR : r ≤ r ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hr
  have sqQ : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ qpos
  have linear : N ≤ scan :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hr _) hh)
  have scanSq := Nat.mul_le_mul (Nat.pow_le_pow_left T 2) (Nat.mul_le_mul_left N h1)
  have scanTerm : terms ^ 2 * (N * (h + 1)) ≤ 8 * scan := by
    calc
      _ ≤ (2 * r) ^ 2 * (N * (2 * h)) := scanSq
      _ = _ := by unfold scan; ring
  have scanCount : terms * N ≤ 2 * scan := by
    have bound := T.trans (Nat.mul_le_mul_left 2 (sqR.trans (Nat.le_mul_of_pos_right _ hh)))
    calc
      _ ≤ (2 * (r ^ 2 * h)) * N := Nat.mul_le_mul_right N bound
      _ = _ := by unfold scan; ring
  have termsPoly : terms ^ 2 + terms ≤ 6 * q ^ 2 := by
    have small : terms ≤ 2 * q := T.trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))
    have square := Nat.pow_le_pow_left small 2
    rw [mul_pow] at square
    have once := small.trans (Nat.mul_le_mul_left 2 sqQ)
    norm_num at square
    omega
  have digitScan : 716800 * N * q ^ 2 * (h + 1) ≤ 5734400 * scan := by
    calc
      _ ≤ 716800 * N * (2 * r) ^ 2 * (2 * h) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qSmall 2)) h1
      _ = _ := by unfold scan; ring
  have sweep : terms * (terms * tick + 110000 * N + compact) ≤
      1020000 * scan + 6 * q ^ 2 * compact := by
    calc
      _ = 100000 * (terms ^ 2 * (N * (h + 1))) + 110000 * (terms * N) +
          (terms ^ 2 + terms) * compact := by unfold tick N; ring
      _ ≤ 100000 * (8 * scan) + 110000 * (2 * scan) + 6 * q ^ 2 * compact :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ scanTerm)
          (Nat.mul_le_mul_left _ scanCount)) (Nat.mul_le_mul_right _ termsPoly)
      _ = _ := by ring
  have power {a : ℕ} (ha : a ≤ D) : q ^ a ≤ P :=
    Nat.pow_le_pow_right qpos ha
  have p5 := power (a := 5) (le_max_left ..)
  have p4 := power (a := 4) ((show 4 ≤ 5 by decide).trans (le_max_left ..))
  have pc := power (a := 2 * d + 2) ((le_max_left _ e).trans (le_max_right 5 _))
  have pe := power (a := e) ((le_max_right (2 * d + 2) _).trans (le_max_right 5 _))
  have chargeCompact : 6 * q ^ 2 * compact ≤ (8064 + 6 * C * 256 ^ d) * P := by
    calc
      _ = 8064 * q ^ 4 + (6 * C * 256 ^ d) * q ^ (2 * d + 2) := by
        unfold compact
        simp only [mul_pow, ← pow_mul, pow_add]
        ring
      _ ≤ 8064 * P + (6 * C * 256 ^ d) * P :=
        Nat.add_le_add (Nat.mul_le_mul_left _ p4) (Nat.mul_le_mul_left _ pc)
      _ = _ := by ring
  rw [Nat.add_mul] at chargeCompact
  have chargeSetup : setup ≤ A * 6 ^ e * P := by
    unfold setup
    rw [mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ pe
  have chargeHeader : 8192 * q ^ 5 ≤ 8192 * P := Nat.mul_le_mul_left _ p5
  have kLinear : 7000000 ≤ K := by unfold K; omega
  have kPoly : 8192 + (8064 + 6 * C * 256 ^ d) + A * 6 ^ e ≤ K := by unfold K; omega
  constructor
  · change 86000 * N + 8192 * q ^ 5 +
      (terms * (terms * tick + 110000 * N + compact) + 6000 * N + setup + 1) +
      716800 * N * q ^ 2 * (h + 1) ≤ K * (scan + P)
    rw [Nat.mul_add K scan P]
    have linearBound := Nat.mul_le_mul_right scan kLinear
    have polyBound := Nat.mul_le_mul_right P kPoly
    simp only [Nat.add_mul] at polyBound
    omega
  · change max (max (86000 * N + 64 * q ^ 2)
        (211000 * N + 2 * compact + setup)) (180000 * N) ≤ K * (N + P)
    have poly0 : q ^ 2 ≤ P :=
      power ((show 2 ≤ 5 by decide).trans (le_max_left 5 _))
    have poly1 : 2 * compact ≤ 6 * q ^ 2 * compact := by
      have q1 : 1 ≤ q ^ 2 := pow_pos qpos _
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add K N P]
    have linearBound := Nat.mul_le_mul_right N kLinear
    have polyBound := Nat.mul_le_mul_right P kPoly
    simp only [Nat.add_mul] at polyBound
    have headBound := Nat.mul_le_mul_left 8192 poly0
    exact max_le (max_le (by omega) (by omega)) (by omega)

/-- Run the actual retained sample bank through all coefficient passes and
the shared denominator divider. The one exponent only charges computation
on the split-sized headers. -/
theorem selectedSampleInterpolationQuotients_bounded :
    ∃ K D : ℕ, BoundedTask
      (fun p : ℕ × Word × Word => K * ((p.1 + 1) *
        (sampleSplitCount p.1 ^ 2 * sampleInterpolationHeight p.1) +
        (sampleSplitCount p.1 + 1) ^ D))
      (fun p => K * (p.1 + 1 + (sampleSplitCount p.1 + 1) ^ D))
      (fun p => send (tally p.1, sampleWidthWords p.1, selectedSampleStream p.1 p.2.1 p.2.2))
      (fun p => send (streamingCoefficientBank (divisionParameters p),
        runtimeInterpolationBankCarryRadix (divisionSource p))) := by
  obtain ⟨C, d, A, e, numerators⟩ := sampleInterpolationPreparedDivision_bounded
  refine ⟨7000000 + 8192 + 8064 + 6 * C * 256 ^ d + A * 6 ^ e,
    max 5 (max (2 * d + 2) e), ?_⟩
  have run := (selectedSampleInterpolationInput_bounded.compose numerators).compose
    sampleInterpolationStreamingDivision_bounded
  exact run.mono (fun p => (selectedDivisionBudget C d A e p.1).1)
    (fun p => (selectedDivisionBudget C d A e p.1).2)

#print axioms selectedSampleInterpolationQuotients_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

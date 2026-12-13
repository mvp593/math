/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierColumn
import AdaptiveNativeAstraFourierMeasuring
import AdaptiveNativeAstraMintFleet
import AdaptiveNativeAstraMintSegment

/-! Modular table `(c * i) % n` for `i < n`, from `(tally n, tally c)`.

Per entry (ghost index `j = ⟨i, k⟩`) we use `AdaptiveTape.NativeFourier.Triangle.Makes.mul` for
`c * k`, `AdaptiveTape.NativeFourier.Triangle.Makes.div` for the quotient, `AdaptiveTape.NativeFourier.Triangle.Makes.mul`
again for `q * n`, and `AdaptiveTape.NativeFourier.Triangle.Makes.sub` for the remainder
`c * k - (c * k / n) * n = (c * k) % n`.  The ghost pricing is
`R = 0`, `N = n^2`, so every `Cost` side condition is bounded by
`n^2` (no `Dom R n` is used).  Aggregation over the `n` entries uses
the `AstraMint` fleet (`parallel`), whose price is `(n+1) * (n^2+2)`,
bounded using the hypothesis `Cost R N (n^4)` for `n ≥ 1`. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeModTable
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {I : Type} {R N n c : I → ℕ}

theorem modTable
    (hcost : Cost R N (fun i => (n i) ^ 4))
    (hn : ∀ i, 0 < n i) (hc : ∀ i, c i < n i) :
    Fast R N (fun i => (tally (n i), tally (c i)))
      (fun i => List.ofFn (fun j : Fin (n i) => tally ((c i * j.val) % n i))) := by
  -- Ghost (per-entry) family, priced by `n^2` only.
  let base : Across n → Tally × Tally × Tally :=
    fun j => (tally j.2.val, tally (n j.1), tally (c j.1))
  have hbase : Fits (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base := by
    refine ⟨10, 0, fun j => ?_⟩
    have h1 : j.2.val ≤ n j.1 := j.2.isLt.le
    have h2 : c j.1 ≤ n j.1 := (hc j.1).le
    have h3 : n j.1 ≤ (n j.1) ^ 2 := Nat.le_self_pow (by omega) _
    simp only [base, bill, Nat.zero_add, pow_zero, Nat.mul_one, size_prod, size_tally, tally_length]
    nlinarith
  have htallyIdx : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => j.2.val) :=
    Fast.easy hbase (show Easy (fun p : Tally × Tally × Tally => p.1) by fun_prop)
  have htallyN : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => n j.1) :=
    Fast.easy hbase (show Easy (fun p : Tally × Tally × Tally => p.2.1) by fun_prop)
  have htallyC : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => c j.1) :=
    Fast.easy hbase (show Easy (fun p : Tally × Tally × Tally => p.2.2) by fun_prop)
  have hprodCost : Cost (fun _ : Across n => 0) (fun j => (n j.1) ^ 2)
      (fun j => c j.1 * j.2.val) := by
    refine ⟨1, 0, fun j => ?_⟩
    simp only [bill, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    have h1 : c j.1 ≤ n j.1 := (hc j.1).le
    have h2 : j.2.val ≤ n j.1 := j.2.isLt.le
    have h3 := Nat.mul_le_mul h1 h2
    rw [show (n j.1) * (n j.1) = (n j.1) ^ 2 by ring] at h3
    omega
  have hprod : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => c j.1 * j.2.val) :=
    AdaptiveTape.NativeFourier.Triangle.Makes.mul htallyC htallyIdx hprodCost
  have hquot : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => (c j.1 * j.2.val) / n j.1) :=
    AdaptiveTape.NativeFourier.Triangle.Makes.div hprod htallyN
  have hqnCost : Cost (fun _ : Across n => 0) (fun j => (n j.1) ^ 2)
      (fun j => ((c j.1 * j.2.val) / n j.1) * n j.1) := by
    refine ⟨1, 0, fun j => ?_⟩
    simp only [bill, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    have h1 : ((c j.1 * j.2.val) / n j.1) * n j.1 ≤ c j.1 * j.2.val :=
      Nat.div_mul_le_self _ _
    have h2 : c j.1 ≤ n j.1 := (hc j.1).le
    have h3 : j.2.val ≤ n j.1 := j.2.isLt.le
    have h4 := Nat.mul_le_mul h2 h3
    rw [show (n j.1) * (n j.1) = (n j.1) ^ 2 by ring] at h4
    omega
  have hqn : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => ((c j.1 * j.2.val) / n j.1) * n j.1) :=
    AdaptiveTape.NativeFourier.Triangle.Makes.mul hquot htallyN hqnCost
  have hrem : AdaptiveTape.NativeFourier.Triangle.Makes (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) base
      (fun j => (c j.1 * j.2.val) % n j.1) := by
    refine (AdaptiveTape.NativeFourier.Triangle.Makes.sub hprod hqn).eq (fun j => ?_)
    dsimp only
    congr 1
    have hda := Nat.mod_add_div (c j.1 * j.2.val) (n j.1)
    rw [Nat.mul_comm (n j.1) ((c j.1 * j.2.val) / n j.1)] at hda
    omega
  -- Aggregation over the `n i` entries via the fleet.
  obtain ⟨e1, ht⟩ := hrem
  let tfam : I → ℕ := fun i => (n i) ^ 2 + 1
  have ht' : BoundedTask (fun j : Across n => tfam j.1) (fun j : Across n => tfam j.1)
      (fun j => send (tally j.2.val, (tally (n j.1), tally (c j.1))))
      (fun j => send (tally ((c j.1 * j.2.val) % n j.1))) := by
    have heq : bill (fun _ : Across n => 0) (fun j => (n j.1) ^ 2) e1
        = (fun j : Across n => tfam j.1) := by
      funext j; simp [bill, tfam]
    rw [heq] at ht
    exact ht
  have hpar := parallel (x := fun j : Across n => tally j.2.val)
    (y := fun j : Across n => (tally (n j.1), tally (c j.1)))
    (z := fun j : Across n => tally ((c j.1 * j.2.val) % n j.1))
    (t := tfam) ht'
  -- Input fits.
  have horig : Fits R N (fun i => (tally (n i), tally (c i))) := by
    refine (hcost.times 7).mono (fun i => ?_)
    have h1 : n i ≤ (n i) ^ 4 := Nat.le_self_pow (by omega) _
    simp only [size_prod, size_tally, tally_length]
    have h2 := (hc i).le
    have h3 : 1 ≤ (n i) ^ 4 := Nat.one_le_pow 4 _ (hn i)
    omega
  have hm : Fast R N (fun i => (tally (n i), tally (c i))) (fun i => tally (n i)) :=
    Fast.easy horig (show Easy (fun p : Tally × Tally => p.1) by fun_prop)
  -- Stream of indices.
  have kcost : Cost R N (fun i => ((tally (n i)).length + 1) ^ 2) := by
    refine (hcost.times 4).mono (fun i => ?_)
    simp only [tally_length]
    have h1 : n i ≤ (n i) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n i) ^ 2 ≤ (n i) ^ 4 := by
      apply Nat.pow_le_pow_right (hn i) (by omega)
    nlinarith [hn i]
  have ha : Fast R N (fun i => (tally (n i), tally (c i)))
      (stream (fun j : Across n => tally j.2.val)) := by
    have ha0 : Fast R N (fun i => (tally (n i), tally (c i)))
        (fun i => Iter.lineup (tally (n i))) :=
      hm.thenDo (Fast.task hm.finish kcost (SpectralRuns.enumerate_ranks.on _))
    refine ha0.eq (fun i => ?_)
    simp only [Iter.lineup, tally_length, stream, Fin.val_cast]
  -- Stream of inputs.
  have rcost : Cost R N
      (fun i => (n i + 1) * size ((tally (n i), tally (c i)) : Tally × Tally)) := by
    refine (hcost.times 20).mono (fun i => ?_)
    have h1 : n i ≤ (n i) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n i) ^ 2 ≤ (n i) ^ 4 := Nat.pow_le_pow_right (hn i) (by omega)
    simp only [size_prod, size_tally, tally_length]
    have h3 := (hc i).le
    have h4 : (n i : ℕ) + 1 ≤ 2 * (n i) ^ 2 := by nlinarith [hn i]
    have h5 : 2 * n i + 1 + (2 * c i + 1) + 1 ≤ 10 * (n i) ^ 2 := by nlinarith [h1, h3, hn i, Nat.one_le_pow 2 (n i) (hn i)]
    have h6 := Nat.mul_le_mul h4 h5
    have h7 : (20 : ℕ) * (n i) ^ 4 = 5 * (4 * (n i) ^ 4) := by ring
    nlinarith [h6, h2, hn i]
  have hb : Fast R N (fun i => (tally (n i), tally (c i)))
      (stream (fun j : Across n => (tally (n j.1), tally (c j.1)))) := by
    have hb0 := Fast.replicate hm (Fast.easy horig (show Easy (fun p : Tally × Tally => p) by fun_prop)) rcost
    refine hb0.eq (fun i => ?_)
    simp only [stream, List.ofFn_const]
  have hpair := ha.pair hb
  -- Fleet cost from `n^4`.
  have hfleet : Cost R N (fleet n tfam) := by
    refine (hcost.times 10).mono (fun i => ?_)
    have h1 : n i ≤ (n i) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n i) ^ 2 ≤ (n i) ^ 4 := Nat.pow_le_pow_right (hn i) (by omega)
    have h3 : (n i) ^ 3 ≤ (n i) ^ 4 := Nat.pow_le_pow_right (hn i) (by omega)
    unfold fleet tfam
    nlinarith [hn i]
  have hsize : Cost R N
      (fun i => size (stream (fun j : Across n => tally ((c j.1 * j.2.val) % n j.1)) i)) := by
    refine (hcost.times 10).mono (fun i => ?_)
    have h1 : n i ≤ (n i) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n i) ^ 2 ≤ (n i) ^ 4 := Nat.pow_le_pow_right (hn i) (by omega)
    have hbound := sizeList (List.ofFn (fun j : Fin (n i) => tally ((c i * j.val) % n i)))
      (B := 2 * n i + 1) (by
        intro y hy
        simp only [List.mem_ofFn] at hy
        obtain ⟨j, rfl⟩ := hy
        simp only [size_tally, tally_length]
        have hmod : (c i * j.val) % n i < n i := Nat.mod_lt _ (hn i)
        omega)
    simp only [List.length_ofFn] at hbound
    have hseq : stream (fun j : Across n => tally ((c j.1 * j.2.val) % n j.1)) i
        = List.ofFn (fun j : Fin (n i) => tally ((c i * j.val) % n i)) := rfl
    rw [hseq]
    nlinarith [hn i, hbound, h1, h2]
  exact (hpair.thenDo (Fast.bounded hfleet hfleet hpar)).eq (fun i => rfl)

#print axioms modTable
end
end AdaptiveTape.NativeSite.AstraMint.StrokeModTable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

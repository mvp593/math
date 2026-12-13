/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseMarkedPrep
import ChartBatch

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- One traversal of dynamic rows whose live tally input has a common size
bound B. The local polynomial charge is independent of the number of rows. -/
theorem walshInverseMarkedStream_bounded :
    ∃ C e : ℕ,
      let I := { p : List WalshInversePrepInput × ℕ //
        ∀ r ∈ p.1, size r ≤ p.2 }
      let rows (p : I) := p.val.1
      let output (p : I) := (rows p).map walshInverseMarkedPrep
      let poly (p : I) := (C + 1) * (p.val.2 + 1) ^ (e + 1)
      BoundedTask
        (fun p => size (rows p) + size (output p) + (rows p).length * poly p)
        (fun p => size (rows p) + size (output p) + poly p)
        (fun p => send (rows p)) (fun p => send (output p)) := by
  obtain ⟨C,e,call⟩ := walshInverseMarkedPrep_bounded
  refine ⟨C,e,?_⟩
  let I := { p : List WalshInversePrepInput × ℕ // ∀ r ∈ p.1, size r ≤ p.2 }
  let rows (p : I) := p.val.1
  let output (p : I) := (rows p).map walshInverseMarkedPrep
  let poly (p : I) := (C + 1) * (p.val.2 + 1) ^ (e + 1)
  let t (r : WalshInversePrepInput) := C * (size r + 1)^e + size r
  let s (r : WalshInversePrepInput) := C * (size r + 1)^e + size r
  let W (p : I) := poly p
  have fit (p : I) (r : WalshInversePrepInput) (hr : r ∈ rows p) :
      t r ≤ poly p := by
    have h := p.property r hr
    change C*(size r+1)^e + size r ≤ (C+1)*(p.val.2+1)^(e+1)
    have hp : size r + 1 ≤ p.val.2 + 1 := by omega
    have hpow : (size r + 1)^e ≤ (p.val.2+1)^e := Nat.pow_le_pow_left hp _
    have hstep : (p.val.2+1)^e ≤ (p.val.2+1)^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbig : p.val.2+1 ≤ (p.val.2+1)^(e+1) := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < p.val.2+1) (show 1 ≤ e+1 by omega))
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (hpow.trans hstep)) ((by omega : size r ≤ p.val.2+1).trans hbig)
  have run := boundedRowMap rows walshInverseMarkedPrep t s W
    ((call.on (fun q : (p : I) × Fin (rows p).length => (rows q.1)[q.2.val])).mono
      (fun _ => Nat.le_add_right ..) (fun _ => by dsimp [s]; omega))
    (by intro p r hr; exact fit p r hr)
  refine run.mono ?_ ?_
  · intro p
    change size (rows p) + size (output p) +
      (∑ j ∈ Finset.range (rows p).length, t ((rows p)[j]?.getD default)) ≤ _
    have hsum : (∑ j ∈ Finset.range (rows p).length, t ((rows p)[j]?.getD default)) ≤
      (rows p).length * poly p := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (rows p).length, poly p := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          have val : j < (rows p).length := hj'
          have mem : (rows p)[j]?.getD default ∈ rows p := by simp [val]
          exact fit p _ mem
        _ = _ := by simp
    exact Nat.add_le_add_left hsum _
  · intro p
    rfl

#print axioms walshInverseMarkedStream_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

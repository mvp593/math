/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativePairStage NativeDigitTile NativeTileBroadcast NativeTileSizes NativeLiveFieldStep
noncomputable section

/-- The quadratic base `(k+w+2)^2` is dominated by the meter base power. -/
theorem sq_le_base_pow {d : ℕ} (hd : 2 ≤ d) (i : Shape) :
    (i.k + i.w + 2) ^ 2 ≤ (i.b + i.k + i.w + 2) ^ d := by
  calc (i.k + i.w + 2) ^ 2 ≤ (i.b + i.k + i.w + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
    _ ≤ (i.b + i.k + i.w + 2) ^ d :=
        pow_le_pow_right₀ (by omega) hd

/-- The meter base itself is dominated by its `d`-th power for `d ≥ 2`. -/
theorem base_le_base_pow {d : ℕ} (hd : 2 ≤ d) (i : Shape) :
    i.b + i.k + i.w + 2 ≤ (i.b + i.k + i.w + 2) ^ d := by
  calc i.b + i.k + i.w + 2 = (i.b + i.k + i.w + 2) ^ 1 := (pow_one _).symm
    _ ≤ (i.b + i.k + i.w + 2) ^ d := pow_le_pow_right₀ (by omega) (by omega)

theorem meter_ge_two {d : ℕ} (hd : 2 ≤ d) (i : Shape) : 2 ≤ meter d i := by
  have hBd : 2 ≤ (i.b + i.k + i.w + 2) ^ d :=
    (by omega : 2 ≤ i.b + i.k + i.w + 2).trans (base_le_base_pow hd i)
  have h := Nat.mul_le_mul (show 1 ≤ i.P * i.b * i.S + 1 by omega) hBd
  simpa [meter] using h

theorem base_le_meter {d : ℕ} (_hd : 2 ≤ d) (i : Shape) :
    (i.b + i.k + i.w + 2) ^ d ≤ meter d i := by
  unfold meter
  calc (i.b + i.k + i.w + 2) ^ d
      = 1 * (i.b + i.k + i.w + 2) ^ d := (one_mul _).symm
    _ ≤ (i.P * i.b * i.S + 1) * (i.b + i.k + i.w + 2) ^ d :=
        Nat.mul_le_mul_right _ (by omega)

theorem pref_add_one_le_meter {d : ℕ} (_hd : 2 ≤ d) (i : Shape) :
    i.P * i.b * i.S + 1 ≤ meter d i := by
  have h1 : i.P * i.b * i.S + 1
      ≤ (i.P * i.b * i.S + 1) * (i.b + i.k + i.w + 2) ^ d := by
    calc i.P * i.b * i.S + 1 = (i.P * i.b * i.S + 1) * 1 := (mul_one _).symm
      _ ≤ (i.P * i.b * i.S + 1) * (i.b + i.k + i.w + 2) ^ d :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow d _ (by omega))
  exact h1

/-- Component bound: the distinguished word of a good state. -/
theorem state_word_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {x : State}
    (hx : Good i x) : size x.1.1 ≤ 3 * meter d i := by
  have hw : i.w ≤ meter d i :=
    (by omega : i.w ≤ i.b + i.k + i.w + 2).trans
      ((base_le_base_pow hd i).trans (base_le_meter hd i))
  have hm : 1 ≤ meter d i := (meter_ge_two hd i).trans' (by omega)
  calc size x.1.1 = 2 * x.1.1.length + 1 := size_word _
    _ ≤ 2 * i.w + 1 := by have hp := hx.hp; omega
    _ ≤ 3 * meter d i := by omega

/-- Component bound: the tile bank of a good state, via `bank_size_le`. -/
theorem state_bank_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {x : State}
    (hx : Good i x) : size x.1.2 ≤ 20 * meter d i := by
  calc size x.1.2 ≤ 20 * (i.P * i.b * i.S + 1) * (i.k + i.w + 2) ^ 2 :=
        bank_size_le i.hb i.pos hx.htiles
    _ ≤ 20 * (i.P * i.b * i.S + 1) * (i.b + i.k + i.w + 2) ^ d :=
        Nat.mul_le_mul_left _ (sq_le_base_pow hd i)
    _ = 20 * meter d i := by unfold meter; ring

/-- Component bound: the destination records of a good state. -/
theorem state_dst_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {x : State}
    (hx : Good i x) : size x.2 ≤ 4 * meter d i := by
  have h1 := size_list_le_length_add x.2
    (fun r hr => record_size_le (hx.hdst r hr))
  have hpart2 : (i.P * i.b * i.S) * (3 * (i.k + i.w + 2) ^ 2) ≤ 3 * meter d i := by
    calc (i.P * i.b * i.S) * (3 * (i.k + i.w + 2) ^ 2)
        ≤ (i.P * i.b * i.S + 1) * (3 * (i.b + i.k + i.w + 2) ^ d) :=
          Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_left 3 (sq_le_base_pow hd i))
      _ = 3 * meter d i := by unfold meter; ring
  calc size x.2 ≤ x.2.length + 1 + x.2.length * (3 * (i.k + i.w + 2) ^ 2) := h1
    _ = (i.P * i.b * i.S + 1) + (i.P * i.b * i.S) * (3 * (i.k + i.w + 2) ^ 2) := by
        rw [hx.hd]
    _ ≤ meter d i + 3 * meter d i :=
        Nat.add_le_add (pref_add_one_le_meter hd i) hpart2
    _ = 4 * meter d i := by ring

/-- **State size.** A good state serializes within `100 * meter d i`. -/
theorem state_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {x : State}
    (hx : Good i x) : size x ≤ 100 * meter d i := by
  have hword := state_word_size_le hd hx
  have hbank := state_bank_size_le hd hx
  have hdst := state_dst_size_le hd hx
  have hm : 2 ≤ meter d i := meter_ge_two hd i
  calc size x = size x.1.1 + size x.1.2 + size x.2 + 2 := by
        simp only [size_prod]; ring
    _ ≤ 3 * meter d i + 20 * meter d i + 4 * meter d i + 2 := by omega
    _ ≤ 100 * meter d i := by omega

/-- **Factor size.** A legal factor serializes within `100 * meter d i`. -/
theorem factor_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {f : Factor}
    (hf : legal i f) : size f ≤ 100 * meter d i := by
  have hb : i.b ≤ meter d i :=
    (by omega : i.b ≤ i.b + i.k + i.w + 2).trans
      ((base_le_base_pow hd i).trans (base_le_meter hd i))
  have hw : i.w ≤ meter d i :=
    (by omega : i.w ≤ i.b + i.k + i.w + 2).trans
      ((base_le_base_pow hd i).trans (base_le_meter hd i))
  have hm : 2 ≤ meter d i := meter_ge_two hd i
  have hword : size f.1 ≤ 3 * meter d i := by
    calc size f.1 = 2 * f.1.length + 1 := size_word _
      _ ≤ 2 * i.w + 1 := by have hf1 := hf.1; omega
      _ ≤ 3 * meter d i := by omega
  have htally1 : size f.2.1 ≤ 3 * meter d i := by
    have hlen : f.2.1.length < i.b := hf.2.1
    calc size f.2.1 = 2 * f.2.1.length + 1 := size_tally _
      _ ≤ 3 * meter d i := by omega
  have htally2 : size f.2.2 ≤ 3 * meter d i := by
    have hlen : f.2.2.length < i.b := hf.2.2
    calc size f.2.2 = 2 * f.2.2.length + 1 := size_tally _
      _ ≤ 3 * meter d i := by omega
  calc size f = size f.1 + size f.2.1 + size f.2.2 + 2 := by
        simp only [size_prod]; ring
    _ ≤ 3 * meter d i + 3 * meter d i + 3 * meter d i + 2 := by omega
    _ ≤ 100 * meter d i := by omega

/-- Routing bound: the first component `x.1` of a good state. -/
theorem state_fst_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {x : State}
    (hx : Good i x) : size x.1 ≤ 100 * meter d i := by
  have hle : size x.1 ≤ size x := by
    have h : size x = size x.1 + size x.2 + 1 := size_prod x
    have hpos := size_pos x.2
    omega
  exact hle.trans (state_size_le hd hx)

/-- Routing bound: the pair `(f, x)` of a legal factor and a good state. -/
theorem pair_size_le {d : ℕ} (hd : 2 ≤ d) {i : Shape} {f : Factor} {x : State}
    (hf : legal i f) (hx : Good i x) :
    size (f, x) ≤ 300 * meter d i := by
  have hfsize := factor_size_le hd hf
  have hxsize := state_size_le hd hx
  have hm : 2 ≤ meter d i := meter_ge_two hd i
  calc size (f, x) = size f + size x + 1 := size_prod _
    _ ≤ 100 * meter d i + 100 * meter d i + 1 := by omega
    _ ≤ 300 * meter d i := by omega

/-- Routing bound for an enabled configuration: its state component. -/
theorem enabled_state_size_le {d : ℕ} (hd : 2 ≤ d) (q : Enabled) :
    size q.1.2.2 ≤ 100 * meter d q.1.1 :=
  state_size_le hd q.2.2

/-- Routing bound for an enabled configuration: its factor component. -/
theorem enabled_factor_size_le {d : ℕ} (hd : 2 ≤ d) (q : Enabled) :
    size q.1.2.1 ≤ 100 * meter d q.1.1 :=
  factor_size_le hd q.2.1

/-- Routing bound for an enabled configuration: its first state component. -/
theorem enabled_state_fst_size_le {d : ℕ} (hd : 2 ≤ d) (q : Enabled) :
    size q.1.2.2.1 ≤ 100 * meter d q.1.1 :=
  state_fst_size_le hd q.2.2

/-- Routing bound for an enabled configuration: the pair `(factor, state)`. -/
theorem enabled_pair_size_le {d : ℕ} (hd : 2 ≤ d) (q : Enabled) :
    size (q.1.2.1, q.1.2.2) ≤ 300 * meter d q.1.1 :=
  pair_size_le hd q.2.1 q.2.2

/-- The meter of the associated pair-stage job at exponent `2` is the loop meter. -/
theorem job_meter_two (q : Enabled) : (job q).meter 2 = meter 2 q.1.1 := rfl

/-- The associated job's side serialization, via `PairStage.Job.side_size`. -/
theorem enabled_job_side_size_le (q : Enabled) :
    size (job q).side ≤ 16 * meter 2 q.1.1 := by
  have h := (job q).side_size
  rwa [job_meter_two] at h

#print axioms state_size_le
#print axioms factor_size_le
#print axioms state_fst_size_le
#print axioms pair_size_le
#print axioms enabled_pair_size_le
#print axioms enabled_job_side_size_le
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

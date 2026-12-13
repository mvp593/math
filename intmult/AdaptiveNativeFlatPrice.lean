/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction

/-!
# Flat price bound for the native pair loop action

For `d ≥ 2`, the wire and start serializations of a flat `Action` are
charged within `500 * a.price d`, where
`a.price d = (a.fs.length + 1)^2 * meter d a.i`.

The two inputs are the previously proved estimates
`state_size_le` (a good state costs at most `100 * meter`) and
`factor_size_le` (a legal factor costs at most `100 * meter`), together
with near-linear bounds on the unary tally header and on the flat source
stream: there are `P*b*S` records, each of size at most
`3 * (b+k+w+2)^d`, so the stream costs at most `4 * meter`.
The output (the destination records of the final good state) also costs
at most `4 * meter`.
-/

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativeTileSizes NativeTileStock

noncomputable section

namespace Action

variable (a : Action)

/-- The meter dominates each of `P`, `b`, `S`, `w` (for `d ≥ 2`). -/
theorem le_meter {d : ℕ} (hd : 2 ≤ d) :
    a.i.P ≤ meter d a.i ∧ a.i.b ≤ meter d a.i ∧
      a.i.S ≤ meter d a.i ∧ a.i.w ≤ meter d a.i := by
  have hbase : a.i.b + a.i.k + a.i.w + 2 ≤ meter d a.i :=
    (base_le_base_pow hd a.i).trans (base_le_meter hd a.i)
  have hpre : a.i.P * a.i.b * a.i.S + 1 ≤ meter d a.i :=
    pref_add_one_le_meter hd a.i
  have hposP := a.prefix_pos
  have hbpos := a.i.hb
  have hspos := a.i.pos
  have hP : a.i.P ≤ a.i.P * a.i.b * a.i.S := by
    calc a.i.P = a.i.P * 1 * 1 := by ring
      _ ≤ a.i.P * a.i.b * a.i.S :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (show 1 ≤ a.i.b by omega))
            (show 1 ≤ a.i.S by omega)
  have hb : a.i.b ≤ a.i.P * a.i.b * a.i.S := by
    calc a.i.b = 1 * a.i.b * 1 := by ring
      _ ≤ a.i.P * a.i.b * a.i.S :=
          Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ a.i.P by omega) le_rfl)
            (show 1 ≤ a.i.S by omega)
  have hS : a.i.S ≤ a.i.P * a.i.b * a.i.S := by
    calc a.i.S = 1 * 1 * a.i.S := by ring
      _ ≤ a.i.P * a.i.b * a.i.S :=
          Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ a.i.P by omega)
            (show 1 ≤ a.i.b by omega)) le_rfl
  have hprod : a.i.P * a.i.b * a.i.S ≤ meter d a.i := by omega
  exact ⟨hP.trans hprod, hb.trans hprod, hS.trans hprod,
    (by omega : a.i.w ≤ a.i.b + a.i.k + a.i.w + 2).trans hbase⟩

/-- A source record costs at most `3 * (b+k+w+2)^d`. -/
theorem record_size_le_pow {d : ℕ} (hd : 2 ≤ d) {r : List Word}
    (hr : RecordBound a.i.k a.i.w r) :
    size r ≤ 3 * (a.i.b + a.i.k + a.i.w + 2) ^ d :=
  (record_size_le hr).trans (Nat.mul_le_mul_left 3 (sq_le_base_pow hd a.i))

/-- The flat source stream costs at most `4 * meter`: it has
`P*b*S ≤ meter` records, each of size at most `3 * (b+k+w+2)^d`. -/
theorem src_size_le {d : ℕ} (hd : 2 ≤ d) : size a.src ≤ 4 * meter d a.i := by
  have h1 := size_list_le_length_add a.src (B := 3 * (a.i.b + a.i.k + a.i.w + 2) ^ d)
    (fun r hr => a.record_size_le_pow hd (a.bound r hr))
  have hpre : a.i.P * a.i.b * a.i.S + 1 ≤ meter d a.i :=
    pref_add_one_le_meter hd a.i
  have hpart : a.src.length * (3 * (a.i.b + a.i.k + a.i.w + 2) ^ d)
      ≤ 3 * meter d a.i := by
    calc a.src.length * (3 * (a.i.b + a.i.k + a.i.w + 2) ^ d)
        ≤ (a.i.P * a.i.b * a.i.S + 1) * (3 * (a.i.b + a.i.k + a.i.w + 2) ^ d) := by
          rw [a.len]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = 3 * meter d a.i := by unfold meter; ring
  have hlen1 : a.src.length + 1 ≤ meter d a.i := by rw [a.len]; exact hpre
  calc size a.src ≤ a.src.length + 1
        + a.src.length * (3 * (a.i.b + a.i.k + a.i.w + 2) ^ d) := h1
    _ ≤ meter d a.i + 3 * meter d a.i := Nat.add_le_add hlen1 hpart
    _ = 4 * meter d a.i := by ring

/-- The unary tally header is near-linear in `P*b*S`, hence `≤ 4 * meter`. -/
theorem header_size_le {d : ℕ} (hd : 2 ≤ d) :
    size (tally a.i.P, tally a.i.b, tally a.i.S) ≤ 9 * meter d a.i := by
  obtain ⟨hP, hb, hS, hw⟩ := a.le_meter hd
  have hm : 2 ≤ meter d a.i := meter_ge_two hd a.i
  simp only [size_prod, size_tally, tally_length]
  omega

/-- The stock value `(header, src)` costs at most `14 * meter`. -/
theorem stock_val_size_le {d : ℕ} (hd : 2 ≤ d) :
    size a.stock.val ≤ 14 * meter d a.i := by
  have hh := a.header_size_le hd
  have hs := a.src_size_le hd
  have hm : 2 ≤ meter d a.i := meter_ge_two hd a.i
  have h : a.stock.val = ((tally a.i.P, tally a.i.b, tally a.i.S), a.src) := rfl
  calc size a.stock.val
      = size (tally a.i.P, tally a.i.b, tally a.i.S) + size a.src + 1 := by
        rw [h]; exact size_prod _
    _ ≤ 9 * meter d a.i + 4 * meter d a.i + 1 := by omega
    _ ≤ 13 * meter d a.i + 1 := by omega
    _ ≤ 14 * meter d a.i := by omega

/-- The prefix word costs at most `3 * meter`. -/
theorem p_size_le {d : ℕ} (hd : 2 ≤ d) : size a.p ≤ 3 * meter d a.i := by
  obtain ⟨-, -, -, hw⟩ := a.le_meter hd
  have hm : 2 ≤ meter d a.i := meter_ge_two hd a.i
  rw [size_word]
  have := a.hp
  omega

/-- The factor list costs at most `101 * price`: each factor is
`≤ 100 * meter`, there are `N` of them, and `N + 1 ≤ (N+1)^2`. -/
theorem fs_size_le_price {d : ℕ} (hd : 2 ≤ d) :
    size a.fs ≤ 101 * a.price d := by
  have h1 := size_list_le_length_add a.fs
    (fun f hf => factor_size_le hd (a.valid f hf))
  have hm : 2 ≤ meter d a.i := meter_ge_two hd a.i
  have hN : a.fs.length + 1 ≤ (a.fs.length + 1) ^ 2 := by
    calc a.fs.length + 1 = (a.fs.length + 1) * 1 := (mul_one _).symm
      _ ≤ (a.fs.length + 1) * (a.fs.length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (a.fs.length + 1) ^ 2 := by ring
  have hstep : size a.fs ≤ (a.fs.length + 1) * (101 * meter d a.i) := by
    refine h1.trans ?_
    calc a.fs.length + 1 + a.fs.length * (100 * meter d a.i)
        ≤ (a.fs.length + 1) * (100 * meter d a.i) + (a.fs.length + 1) := by
          have hmul : a.fs.length * (100 * meter d a.i)
              ≤ (a.fs.length + 1) * (100 * meter d a.i) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      _ = (a.fs.length + 1) * (100 * meter d a.i + 1) := by ring
      _ ≤ (a.fs.length + 1) * (101 * meter d a.i) :=
          Nat.mul_le_mul_left _ (by omega)
  calc size a.fs ≤ (a.fs.length + 1) * (101 * meter d a.i) := hstep
    _ ≤ (a.fs.length + 1) ^ 2 * (101 * meter d a.i) :=
        Nat.mul_le_mul_right _ hN
    _ = 101 * a.price d := by unfold price; ring

/-- `meter ≤ price`, since `(N+1)^2 ≥ 1`. -/
theorem meter_le_price {d : ℕ} : meter d a.i ≤ a.price d := by
  unfold price
  calc meter d a.i = 1 * meter d a.i := (one_mul _).symm
    _ ≤ (a.fs.length + 1) ^ 2 * meter d a.i :=
        Nat.mul_le_mul_right _ (Nat.one_le_pow 2 _ (by omega))

/-- The wire `(fs, (p, stock.val))` costs at most `150 * price`. -/
theorem wire_size_le {d : ℕ} (hd : 2 ≤ d) : size a.wire ≤ 150 * a.price d := by
  have hfs := a.fs_size_le_price hd
  have hp := a.p_size_le hd
  have hstock := a.stock_val_size_le hd
  have hmp := a.meter_le_price (d := d)
  have hm : 2 ≤ meter d a.i := meter_ge_two hd a.i
  have hw_eq : size a.wire = size a.fs + size a.p + size a.stock.val + 2 := by
    show size (a.fs, (a.p, a.stock.val)) = _
    simp only [size_prod]
    ring
  rw [hw_eq]
  have h3m : 3 * meter d a.i ≤ 3 * a.price d := Nat.mul_le_mul_left 3 hmp
  have h13m : 14 * meter d a.i ≤ 14 * a.price d := Nat.mul_le_mul_left 14 hmp
  have hprice : 2 ≤ a.price d := (meter_ge_two hd a.i).trans hmp
  omega

/-- The start state costs at most `100 * meter ≤ 100 * price`. -/
theorem start_size_le {d : ℕ} (hd : 2 ≤ d) : size a.start ≤ 100 * a.price d := by
  have h := state_size_le hd a.good
  exact h.trans (Nat.mul_le_mul_left 100 (a.meter_le_price))

/-- **Main flat price bound:** wire plus start plus one is within
`500 * price` for `d ≥ 2`. -/
theorem wire_add_start_add_one_le {d : ℕ} (hd : 2 ≤ d) :
    size a.wire + size a.start + 1 ≤ 500 * a.price d := by
  have hw := a.wire_size_le hd
  have hs := a.start_size_le hd
  have hprice : 0 < a.price d :=
    ((meter_ge_two hd a.i).trans a.meter_le_price).trans' (by omega)
  omega

/-- The output is the destination component of a good final state, so it
is within `4 * meter`, hence within `500 * price`. -/
theorem out_size_le {d : ℕ} (hd : 2 ≤ d) : size a.out ≤ 4 * meter d a.i := by
  have hg : Good a.i (runStages (fun f x => step (f, x)) a.fs a.start) :=
    runStages_good a.i a.fs a.start a.valid a.good
  have h := state_dst_size_le hd hg
  exact h

theorem out_size_le_price {d : ℕ} (hd : 2 ≤ d) :
    size a.out ≤ 500 * a.price d := by
  refine (a.out_size_le hd).trans ?_
  calc 4 * meter d a.i ≤ 4 * a.price d := Nat.mul_le_mul_left 4 a.meter_le_price
    _ ≤ 500 * a.price d := Nat.mul_le_mul_right _ (by norm_num)

#print axioms wire_add_start_add_one_le
#print axioms out_size_le_price

end Action
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

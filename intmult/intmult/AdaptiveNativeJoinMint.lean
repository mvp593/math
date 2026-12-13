/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import AdaptiveNativePhysicalScale
import OAI.Computability.NearSquareRoot.PhysicalWalshMint
import OAI.Computability.IntegerMultiplication.Carry.Figure
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! Uniform mint of the native join header from `tally m`.

For `m : {n : ℕ // 2 ≤ n}`, write `d = Nat.clog 2 m.val`, `v = 6 * d` and
`R = 2 ^ (d * v)`.  From the single tally `tally m.val` we mint

`(((tally d, tally (d / 2)), (tally d, tally m)),
  ((tally d, tally v), (tally d, tally v)))`

with one command and one pair `(C, e)` for all `m ≥ 2`, where both the
time and the space clock are `C * (R + 1) ^ e`.

Construction: the regime on `{n // 2 ≤ n}` has scale `size (tally m.val)`
and header `send (tally m.val)`.  The identity `m.val` is realized in
this regime (the header itself), `d = Nat.clog 2 m.val` is realized by
`Carry.Figure.short_log`, `d / 2` and `v = 6 * d` are binary figures
(`quotients`, `multiplied`), and `PhysicalWalsh.Mint.tally`/`Mint.pair`
assemble the nested tuple.  `Mint.bounded` prices it polynomially in
the scale; `physicalScale_bounds` (`m ≤ R`, `d * v ≤ R`) reprices that
bound, plus the output size, by `C * (R + 1) ^ e`. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Carry

/-- The regime on `{n // 2 ≤ n}` whose header is the single tally
`tally m.val` and whose scale is its size. -/
def regimeM : Strip.Regime {n : ℕ // 2 ≤ n} where
  scale m := size (tally m.val)
  header m := send (tally m.val)
  gauge := ⟨1, 1, fun m => by
    show (send (tally m.val)).count ≤ 1 * (size (tally m.val) + 1) ^ 1
    rw [pow_one, one_mul]
    exact Nat.le_add_right _ _⟩

/-- The identity value `m.val` is realized in `regimeM`: it is the
header tally itself. -/
theorem regimeM_id_realizes :
    Staff.Realizes regimeM (fun m : {n : ℕ // 2 ≤ n} => m.val) := by
  have hself : regimeM.Has (fun m : {n : ℕ // 2 ≤ n} => tally m.val) :=
    Strip.Regime.self
  exact hself.ez Easy.identity

/-- **Uniform join mint.**  For every `m ≥ 2`, with `d = Nat.clog 2 m`,
`v = 6 * d` and `R = 2 ^ (d * v)`, one command (and one `C, e` for all
`m`) sending `tally m` to
`(((tally d, tally (d / 2)), (tally d, tally m)),
  ((tally d, tally v), (tally d, tally v)))`
runs in time and space `C * (R + 1) ^ e`. -/
theorem nativeJoinMint_bounded :
    ∃ C e : ℕ,
      let R (m : {n : ℕ // 2 ≤ n}) :=
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val))
      let budget (m : {n : ℕ // 2 ≤ n}) := C * (R m + 1) ^ e
      BoundedTask budget budget
        (fun m => send (tally m.val))
        (fun m => send
          (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
            (tally (Nat.clog 2 m.val), tally m.val)),
           ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
            (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))) := by
  -- Realized identity, ceiling log, half and `6 * d` as binary figures.
  have hId : Staff.Realizes regimeM (fun m : {n : ℕ // 2 ≤ n} => m.val) :=
    regimeM_id_realizes
  have hdReal : Staff.Realizes regimeM
      (fun m : {n : ℕ // 2 ≤ n} => Nat.clog 2 m.val) :=
    (Carry.Figure.of_spoken hId).short_log
  have figD : Carry.Figure regimeM (fun m : {n : ℕ // 2 ≤ n} => Nat.clog 2 m.val) :=
    Carry.Figure.of_spoken hdReal
  have figM : Carry.Figure regimeM (fun m : {n : ℕ // 2 ≤ n} => m.val) :=
    Carry.Figure.of_spoken hId
  have figH : Carry.Figure regimeM
      (fun m : {n : ℕ // 2 ≤ n} => Nat.clog 2 m.val / 2) :=
    figD.quotients (Carry.Figure.natural 2)
  have figV : Carry.Figure regimeM
      (fun m : {n : ℕ // 2 ≤ n} => 6 * Nat.clog 2 m.val) :=
    (Carry.Figure.natural 6).multiplied figD
  -- Mint the nested tuple of tallies.
  have mD : PhysicalWalsh.Mint regimeM
      (Code.tally ∘ (fun m : {n : ℕ // 2 ≤ n} => Nat.clog 2 m.val)) :=
    PhysicalWalsh.Mint.tally figD
  have mH : PhysicalWalsh.Mint regimeM
      (Code.tally ∘ (fun m : {n : ℕ // 2 ≤ n} => Nat.clog 2 m.val / 2)) :=
    PhysicalWalsh.Mint.tally figH
  have mM : PhysicalWalsh.Mint regimeM
      (Code.tally ∘ (fun m : {n : ℕ // 2 ≤ n} => m.val)) :=
    PhysicalWalsh.Mint.tally figM
  have mV : PhysicalWalsh.Mint regimeM
      (Code.tally ∘ (fun m : {n : ℕ // 2 ≤ n} => 6 * Nat.clog 2 m.val)) :=
    PhysicalWalsh.Mint.tally figV
  have mintOut : PhysicalWalsh.Mint regimeM
      (fun m : {n : ℕ // 2 ≤ n} =>
        (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)),
         ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))) :=
    ((mD.pair mH).pair (mD.pair mM)).pair ((mD.pair mV).pair (mD.pair mV))
  obtain ⟨dexp, C0, htask⟩ := PhysicalWalsh.Mint.bounded mintOut
  refine ⟨C0 * 2 ^ dexp + 31, dexp + 1, ?_⟩
  apply BoundedTask.mono htask
  · intro m
    show C0 * (regimeM.scale m + 1) ^ dexp +
        size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)),
         ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
      ≤ (C0 * 2 ^ dexp + 31) *
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1)
    have hb := physicalScale_bounds (m := m.val) m.property
    obtain ⟨hmR, hdvR, -, -⟩ := hb
    have hdpos : 0 < Nat.clog 2 m.val :=
      Nat.clog_pos (by norm_num) (by omega)
    have hd_le : Nat.clog 2 m.val ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) := by
      have h1 : Nat.clog 2 m.val ≤
          Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) := by
        calc Nat.clog 2 m.val = Nat.clog 2 m.val * 1 := (Nat.mul_one _).symm
          _ ≤ Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) :=
            Nat.mul_le_mul_left _ (by omega)
      exact h1.trans hdvR
    have hv_le : 6 * Nat.clog 2 m.val ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) := by
      have h1 : 6 * Nat.clog 2 m.val ≤
          Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) := by
        calc 6 * Nat.clog 2 m.val
            = 1 * (6 * Nat.clog 2 m.val) := (Nat.one_mul _).symm
          _ ≤ Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) :=
            Nat.mul_le_mul_right _ hdpos
      exact h1.trans hdvR
    have hhalf_le : Nat.clog 2 m.val / 2 ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) :=
      (Nat.div_le_self _ _).trans hd_le
    have hbase : 1 ≤ 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 := by omega
    have hR1_le : 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 ≤
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      calc 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1
          = (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
          Nat.pow_le_pow_right hbase (by omega)
    have hscale : regimeM.scale m + 1 ≤
        2 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) := by
      show size (tally m.val) + 1 ≤ _
      rw [size_tally, tally_length]
      omega
    have hpow : (regimeM.scale m + 1) ^ dexp ≤
        2 ^ dexp * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      calc (regimeM.scale m + 1) ^ dexp
          ≤ (2 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1)) ^ dexp :=
            Nat.pow_le_pow_left hscale dexp
        _ = 2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ dexp := mul_pow _ _ _
        _ ≤ 2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (by omega))
    have hsizeOut : size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)),
         ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
        ≤ 31 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      simp only [size_prod, size_tally, tally_length]
      omega
    calc C0 * (regimeM.scale m + 1) ^ dexp +
          size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
            (tally (Nat.clog 2 m.val), tally m.val)),
           ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
            (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
        ≤ C0 * (2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1)) +
          31 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left C0 hpow) hsizeOut
      _ = (C0 * 2 ^ dexp + 31) *
          (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by ring
  · intro m
    show C0 * (regimeM.scale m + 1) ^ dexp +
        size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)),
         ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
      ≤ (C0 * 2 ^ dexp + 31) *
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1)
    have hb := physicalScale_bounds (m := m.val) m.property
    obtain ⟨hmR, hdvR, -, -⟩ := hb
    have hdpos : 0 < Nat.clog 2 m.val :=
      Nat.clog_pos (by norm_num) (by omega)
    have hd_le : Nat.clog 2 m.val ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) := by
      have h1 : Nat.clog 2 m.val ≤
          Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) := by
        calc Nat.clog 2 m.val = Nat.clog 2 m.val * 1 := (Nat.mul_one _).symm
          _ ≤ Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) :=
            Nat.mul_le_mul_left _ (by omega)
      exact h1.trans hdvR
    have hv_le : 6 * Nat.clog 2 m.val ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) := by
      have h1 : 6 * Nat.clog 2 m.val ≤
          Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) := by
        calc 6 * Nat.clog 2 m.val
            = 1 * (6 * Nat.clog 2 m.val) := (Nat.one_mul _).symm
          _ ≤ Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) :=
            Nat.mul_le_mul_right _ hdpos
      exact h1.trans hdvR
    have hhalf_le : Nat.clog 2 m.val / 2 ≤
        2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) :=
      (Nat.div_le_self _ _).trans hd_le
    have hbase : 1 ≤ 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 := by omega
    have hR1_le : 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1 ≤
        (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      calc 2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1
          = (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
          Nat.pow_le_pow_right hbase (by omega)
    have hscale : regimeM.scale m + 1 ≤
        2 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) := by
      show size (tally m.val) + 1 ≤ _
      rw [size_tally, tally_length]
      omega
    have hpow : (regimeM.scale m + 1) ^ dexp ≤
        2 ^ dexp * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      calc (regimeM.scale m + 1) ^ dexp
          ≤ (2 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1)) ^ dexp :=
            Nat.pow_le_pow_left hscale dexp
        _ = 2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ dexp := mul_pow _ _ _
        _ ≤ 2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (by omega))
    have hsizeOut : size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)),
         ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
          (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
        ≤ 31 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by
      simp only [size_prod, size_tally, tally_length]
      omega
    calc C0 * (regimeM.scale m + 1) ^ dexp +
          size (((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
            (tally (Nat.clog 2 m.val), tally m.val)),
           ((tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val)),
            (tally (Nat.clog 2 m.val), tally (6 * Nat.clog 2 m.val))))
        ≤ C0 * (2 ^ dexp *
            (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1)) +
          31 * (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left C0 hpow) hsizeOut
      _ = (C0 * 2 ^ dexp + 31) *
          (2 ^ (Nat.clog 2 m.val * (6 * Nat.clog 2 m.val)) + 1) ^ (dexp + 1) := by ring

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeJoinMint_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

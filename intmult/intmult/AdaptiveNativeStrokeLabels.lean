/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotStage
import InterchangeAdaptiveTemplate

/-! # Native stroke labels: cardinality and incidence at the selected prime

At the physical (actually selected) choice for an arbitrary arity
`m ≥ 2`, namely `p = adaptivePrimeForArity m` and
`k = adaptiveLabelRadixExponent p m`, with `t = Nat.log 2 (2 + m)`:

* `p ≤ 4 * t`;
* `Fintype.card (AstraPivot.Lbl p k) ≤ 2 ^ (64 * t ^ 2 + 3204 * t + 6912)`;
* `1 + AstraPivot.incidence p k ≤ 2 ^ (352 * t ^ 2 + 293 * t + 3)`.

The numerical work is isolated in the abstract helper lemmas
`selected_exponents`, `one_add_incidence_le_two_pow` and
`card_lbl_eq_two_pow`, adapted from the exponent estimates in
`AdaptiveNativeStrokeRank` (the `hEXle` / `hcardExp` steps) and in
`AdaptiveNativeStrokeOpCount`.  No parameter is hardcoded: `m`, `p`,
`k`, `t` all vary, linked only by the actual selector definitions.
No downstream (Walsh/listing/EK) imports are used. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLabels
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
  OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape
open AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- Auxiliary: `2 + t ≤ 2 ^ t` for `2 ≤ t`. -/
private theorem two_add_le_two_pow {t : ℕ} (ht : 2 ≤ t) : 2 + t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    calc 2 + (t + 1) ≤ 2 * (2 + t) := by omega
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- Product of two powers of two. -/
private theorem mul_two_pow_le {a b A B : ℕ} (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) :
    a * b ≤ 2 ^ (A + B) := by
  calc a * b ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul ha hb
    _ = 2 ^ (A + B) := by rw [← pow_add]

/-- **Abstract numerical helper: the selected exponents.**

For every `m ≥ 2`, at `p = adaptivePrimeForArity m`,
`k = adaptiveLabelRadixExponent p m` and `t = Nat.log 2 (2 + m)`
(with secondary logarithm `L = Nat.log 2 (2 + t)`): `p ≤ 4t`, the
incidence exponent `(2p-1)(p+1) + pk + p²·clog₂(k+1)` is at most
`352t² + 293t + 2`, and the label-cardinality exponent `k(2p-1)²` is
at most `64t² + 3204t + 6912`.  This is a pure numerical consequence
of the sharp selected-prime estimates `p³ ≤ 216 + 64(t/L)`,
`pk ≤ t/p + 2 + p²(L+8) + p` and `clog₂(k+1) ≤ L + 12`. -/
theorem selected_exponents {m : ℕ} (hm : 2 ≤ m) :
    adaptivePrimeForArity m ≤ 4 * Nat.log 2 (2 + m) ∧
    (2 * adaptivePrimeForArity m - 1) * (adaptivePrimeForArity m + 1)
        + adaptivePrimeForArity m
            * adaptiveLabelRadixExponent (adaptivePrimeForArity m) m
        + (adaptivePrimeForArity m) ^ 2
            * Nat.clog 2 (adaptiveLabelRadixExponent (adaptivePrimeForArity m) m + 1)
      ≤ 352 * (Nat.log 2 (2 + m)) ^ 2 + 293 * Nat.log 2 (2 + m) + 2 ∧
    adaptiveLabelRadixExponent (adaptivePrimeForArity m) m
        * (2 * adaptivePrimeForArity m - 1) ^ 2
      ≤ 64 * (Nat.log 2 (2 + m)) ^ 2 + 3204 * Nat.log 2 (2 + m) + 6912 := by
  set p := adaptivePrimeForArity m with hp_def
  set k := adaptiveLabelRadixExponent p m with hk_def
  set t := Nat.log 2 (2 + m) with ht_def
  set L := Nat.log 2 (2 + t) with hL_def
  set EX := (2 * p - 1) * (p + 1) + p * k + p ^ 2 * Nat.clog 2 (k + 1) with hEX
  have hp2 : 2 ≤ p := by
    have h := (adaptivePrimeForArity_spec m).1
    omega
  have ht2 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hLle : L ≤ t := by
    dsimp [L, t]
    calc Nat.log 2 (2 + Nat.log 2 (2 + m))
        ≤ Nat.log 2 (Nat.log 2 (2 + m) + 2) := by
          apply Nat.log_mono_right
          omega
      _ ≤ Nat.log 2 (2 ^ (Nat.log 2 (2 + m))) := by
          apply Nat.log_mono_right
          have ht2' : 2 ≤ Nat.log 2 (2 + m) := by
            apply Nat.le_log_of_pow_le (by decide : 1 < 2)
            norm_num
            omega
          have := two_add_le_two_pow ht2'
          omega
      _ = Nat.log 2 (2 + m) := by rw [Nat.log_pow]; norm_num
  have hp_le : p ≤ 4 * t := by
    simpa [p, t] using adaptivePrimeForArity_le_four_log hm
  have hp3 : p ^ 3 ≤ 216 + 64 * (t / L) := by
    simpa [p, t, L] using adaptivePrimeForArity_cube_bound m
  have hp3L : p ^ 3 * L ≤ 280 * t := by
    calc p ^ 3 * L ≤ (216 + 64 * (t / L)) * L :=
          Nat.mul_le_mul_right L hp3
      _ = 216 * L + 64 * ((t / L) * L) := by ring
      _ ≤ 216 * t + 64 * t :=
          Nat.add_le_add (Nat.mul_le_mul_left 216 hLle)
            (Nat.mul_le_mul_left 64 (Nat.div_mul_le_self t L))
      _ = 280 * t := by ring
  have hp2L : p ^ 2 * L ≤ 140 * t := by
    have h : 2 * (p ^ 2 * L) ≤ p ^ 3 * L := by
      calc 2 * (p ^ 2 * L) ≤ p * (p ^ 2 * L) :=
            Nat.mul_le_mul_right _ hp2
        _ = p ^ 3 * L := by ring
    omega
  have hp2_le : p ^ 2 ≤ 16 * t ^ 2 := by
    calc p ^ 2 ≤ (4 * t) ^ 2 := Nat.pow_le_pow_left hp_le 2
      _ = 16 * t ^ 2 := by ring
  have hpk : p * k ≤ 128 * t ^ 2 + 145 * t + 2 := by
    have h : p * k ≤ t / p + 2 + p ^ 2 * (L + 8) + p := by
      simpa [p, t, L] using adaptivePrimeForArity_pk_le_secondary_charge hm
    have hdiv : t / p ≤ t := Nat.div_le_self t p
    have hterm : p ^ 2 * (L + 8) ≤ 128 * t ^ 2 + 140 * t := by
      calc p ^ 2 * (L + 8) = p ^ 2 * L + 8 * p ^ 2 := by ring
        _ ≤ 140 * t + 8 * (16 * t ^ 2) := by
            exact Nat.add_le_add hp2L (Nat.mul_le_mul_left 8 hp2_le)
        _ = 128 * t ^ 2 + 140 * t := by ring
    omega
  have hclogk : Nat.clog 2 (k + 1) ≤ L + 12 := by
    simpa [p, t, L] using adaptiveNativeRadixIncidenceLog_le_secondary hm
  have hEXle : EX ≤ 352 * t ^ 2 + 293 * t + 2 := by
    have h1 : (2 * p - 1) * (p + 1) ≤ 32 * t ^ 2 + 8 * t := by
      calc (2 * p - 1) * (p + 1) ≤ (2 * p) * (p + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * p ^ 2 + 2 * p := by ring
        _ ≤ 32 * t ^ 2 + 8 * t := by omega
    have h2 : p ^ 2 * Nat.clog 2 (k + 1) ≤ 192 * t ^ 2 + 140 * t := by
      calc p ^ 2 * Nat.clog 2 (k + 1) ≤ p ^ 2 * (L + 12) :=
            Nat.mul_le_mul_left _ hclogk
        _ = p ^ 2 * L + 12 * p ^ 2 := by ring
        _ ≤ 140 * t + 192 * t ^ 2 :=
            (Nat.add_le_add hp2L (Nat.mul_le_mul_left 12 hp2_le)).trans
              (le_of_eq (by ring))
        _ ≤ 192 * t ^ 2 + 140 * t := by omega
    rw [hEX]
    omega
  have hcardExp : k * (2 * p - 1) ^ 2 ≤ 64 * t ^ 2 + 3204 * t + 6912 := by
    have hpk' : p * k ≤ t / p + 2 + p ^ 2 * (L + 8) + p := by
      simpa [p, t, L] using adaptivePrimeForArity_pk_le_secondary_charge hm
    have hp3t : p ^ 3 ≤ 216 + 64 * t := by
      refine hp3.trans ?_
      have : 64 * (t / L) ≤ 64 * t :=
        Nat.mul_le_mul_left 64 (Nat.div_le_self t L)
      omega
    have h1 : k * (2 * p - 1) ^ 2 ≤ 4 * (p * (p * k)) := by
      calc k * (2 * p - 1) ^ 2 ≤ k * (2 * p) ^ 2 :=
            Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) 2)
        _ = 4 * (p * (p * k)) := by ring
    have h2 : p * (p * k) ≤ p * (t / p + 2 + p ^ 2 * (L + 8) + p) :=
      Nat.mul_le_mul_left p hpk'
    have h3 : p * (t / p) ≤ t := Nat.mul_div_le t p
    have h4 : p * (p ^ 2 * (L + 8)) = p ^ 3 * L + 8 * p ^ 3 := by ring
    have h5 : 4 * (p * (p * k)) ≤
        4 * t + 8 * p + 4 * (p ^ 3 * L + 8 * p ^ 3) + 4 * p ^ 2 := by
      calc 4 * (p * (p * k)) ≤ 4 * (p * (t / p + 2 + p ^ 2 * (L + 8) + p)) :=
            Nat.mul_le_mul_left 4 h2
        _ = 4 * (p * (t / p)) + 8 * p + 4 * (p * (p ^ 2 * (L + 8))) + 4 * p ^ 2 := by ring
        _ ≤ 4 * t + 8 * p + 4 * (p ^ 3 * L + 8 * p ^ 3) + 4 * p ^ 2 := by
            rw [h4]
            omega
    omega
  exact ⟨hp_le, hEXle, hcardExp⟩

/-- **Abstract helper: incidence is a power of two.**  For arbitrary
`p k EX` with `EX = (2p-1)(p+1) + pk + p²·clog₂(k+1)`,
`1 + incidence p k ≤ 2^(EX+1)`, from
`adaptive_label_incidence_bound`. -/
theorem one_add_incidence_le_two_pow {p k EX : ℕ} [Fact p.Prime]
    (hEX : EX = (2 * p - 1) * (p + 1) + p * k + p ^ 2 * Nat.clog 2 (k + 1)) :
    1 + AstraPivot.incidence p k ≤ 2 ^ (EX + 1) := by
  have hX : AstraPivot.incidence p k ≤
      ((2 * p - 1).choose p) ^ (p + 1) * (2 ^ k) ^ p * (k + 1) ^ (p ^ 2) :=
    adaptive_label_incidence_bound (p := p) (k := k) (Fact.out : p.Prime).pos
  have hchoosePow : ((2 * p - 1).choose p) ^ (p + 1) ≤ 2 ^ ((2 * p - 1) * (p + 1)) := by
    calc _ ≤ (2 ^ (2 * p - 1)) ^ (p + 1) :=
          Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) _
      _ = 2 ^ ((2 * p - 1) * (p + 1)) := by rw [← pow_mul]
  have hqpow : (2 ^ k) ^ p ≤ 2 ^ (p * k) := by
    calc (2 ^ k) ^ p = 2 ^ (k * p) := by rw [← pow_mul]
      _ = 2 ^ (p * k) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ (p * k) := le_rfl
  have hkpow : (k + 1) ^ (p ^ 2) ≤ 2 ^ (p ^ 2 * Nat.clog 2 (k + 1)) := by
    calc (k + 1) ^ (p ^ 2) ≤ (2 ^ Nat.clog 2 (k + 1)) ^ (p ^ 2) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
      _ = 2 ^ (p ^ 2 * Nat.clog 2 (k + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hX2 : AstraPivot.incidence p k ≤ 2 ^ EX := by
    refine hX.trans ?_
    have := mul_two_pow_le (mul_two_pow_le hchoosePow hqpow) hkpow
    refine this.trans_eq ?_
    rw [hEX]
  calc 1 + AstraPivot.incidence p k ≤ 2 ^ EX + 2 ^ EX :=
        Nat.add_le_add (Nat.one_le_pow EX 2 (by norm_num)) hX2
    _ = 2 ^ (EX + 1) := by rw [pow_succ]; ring

/-- **Abstract helper: label cardinality is a power of two.**  For
arbitrary `p k`, `card (Lbl p k) = 2 ^ (k * (2p-1)²)`. -/
theorem card_lbl_eq_two_pow {p k : ℕ} :
    Fintype.card (AstraPivot.Lbl p k) = 2 ^ (k * (2 * p - 1) ^ 2) := by
  have h := Interchange.card_label p (2 ^ k)
  calc Fintype.card (AstraPivot.Lbl p k)
      = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1) := h
    _ = 2 ^ (k * (2 * p - 1) * (2 * p - 1)) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ = 2 ^ (k * (2 * p - 1) ^ 2) := by congr 1; ring

local instance instSelPrime (m : ℕ) : Fact (adaptivePrimeForArity m).Prime :=
  ⟨(adaptivePrimeForArity_spec m).2.2⟩

/-- **Selected stroke labels.**  For every `m ≥ 2`, at the actually
selected `p = adaptivePrimeForArity m`,
`k = adaptiveLabelRadixExponent p m` and `t = Nat.log 2 (2 + m)`:
`p ≤ 4t`, `card (Lbl p k) ≤ 2^(64t² + 3204t + 6912)` and
`1 + incidence p k ≤ 2^(352t² + 293t + 3)`. -/
theorem selected_labels_bounds {m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    let k := adaptiveLabelRadixExponent p m
    let t := Nat.log 2 (2 + m)
    p ≤ 4 * t ∧
    Fintype.card (AstraPivot.Lbl p k) ≤ 2 ^ (64 * t ^ 2 + 3204 * t + 6912) ∧
    1 + AstraPivot.incidence p k ≤ 2 ^ (352 * t ^ 2 + 293 * t + 3) := by
  intro p k t
  haveI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  obtain ⟨hp_le, hEXle, hcardExp⟩ := selected_exponents (m := m) hm
  have hEXle' : (2 * p - 1) * (p + 1) + p * k + p ^ 2 * Nat.clog 2 (k + 1)
      ≤ 352 * t ^ 2 + 293 * t + 2 := hEXle
  have hcardExp' : k * (2 * p - 1) ^ 2 ≤ 64 * t ^ 2 + 3204 * t + 6912 :=
    hcardExp
  have hinc : 1 + AstraPivot.incidence p k ≤
      2 ^ (352 * t ^ 2 + 293 * t + 3) := by
    refine (one_add_incidence_le_two_pow (p := p) (k := k)
      (EX := (2 * p - 1) * (p + 1) + p * k + p ^ 2 * Nat.clog 2 (k + 1)) rfl).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hp_le, ?_, hinc⟩
  rw [card_lbl_eq_two_pow (p := p) (k := k)]
  exact Nat.pow_le_pow_right (by norm_num) hcardExp'

#print axioms selected_exponents
#print axioms one_add_incidence_le_two_pow
#print axioms card_lbl_eq_two_pow
#print axioms selected_labels_bounds

end
end AdaptiveTape.NativeSite.AstraMint.StrokeLabels
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

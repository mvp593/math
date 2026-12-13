/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriDose

/-! Exact modular digit extraction for `AstraTri.Dose.controls`.

For an `.inl b` source the tapped digit is read from the packed early
reserve bank at axis `b`; for an `.inr j` source it is read from the
packed left main bank at digit `j`.  In both cases the tapped digit is
`(u.val / stride) % 2^f` for the `Fin` prefix ordinal `u`, where the
stride is the exact block size assigned by the pack layout below.
All parameters (`p k f m G`, the axes, the slot and the coefficient)
vary freely; nothing is specialised. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeDose
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AdaptiveTape.AstraPivot AdaptiveTape.AstraPivot.Digits
open OAI.Computability.IntegerMultiplication Code

noncomputable section
variable {p k f m G : ℕ}

private theorem div_block_right {A C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / C = A := by
  have e : A * C + r = r + C * A := by ring
  rw [e, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, zero_add]

private theorem div_block_mul {A B C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / (B * C) = A / B := by
  have e : B * C = C * B := by ring
  rw [e, ← Nat.div_div_eq_div_mul, div_block_right hC hr]

/-- Inline form of the checked slim12 `stroke_prefix_extract`: dividing a
packed reserve ordinal by the suffix width `rest b f` drops the suffix,
and the remaining modulo `2^f` is exactly the digit at axis `b`. -/
private theorem bank_digit (b : AstraPivot.Axis p k) (x : Reserve p k (2 ^ f)) :
    ((bankIndex p k f x).val / rest b f) % 2 ^ f = (x b).val := by
  obtain ⟨u, v, h⟩ := splitBank b x
  have hself : Function.update x b (x b) = x := by
    funext c
    by_cases e : c = b
    · subst e; simp
    · simp [Function.update_of_ne e]
  have hx := h (x b)
  rw [hself] at hx
  have hN : 0 < 2 ^ f := pow_pos (by norm_num) f
  have hz : (x b).val < 2 ^ f := ZMod.val_lt _
  have hv : v.val < rest b f := v.isLt
  have hR : 0 < rest b f := pow_pos hN _
  rw [hx]
  have hdiv : ((u.val * 2 ^ f + (x b).val) * rest b f + v.val) / rest b f
      = u.val * 2 ^ f + (x b).val := by
    have e : ((u.val * 2 ^ f + (x b).val) * rest b f + v.val)
        = v.val + rest b f * (u.val * 2 ^ f + (x b).val) := by ring
    rw [e, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hv, zero_add]
  rw [hdiv]
  have e2 : (u.val * 2 ^ f + (x b).val) = (x b).val + 2 ^ f * u.val := by ring
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

private theorem finEquiv_val {n : ℕ} [NeZero n] (t : Fin n) :
    (ZMod.finEquiv n t).val = t.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    have := NeZero.pos n; omega⟩
  rfl

/-- The same extraction for one digit of a packed big-endian bank. -/
private theorem pack_digit (j : Fin m) (y : Fin m → Fin (2 ^ f))
    (z1 : Fin ((2 ^ f) ^ m)) (hz : packEquiv (2 ^ f) m y = z1) :
    (z1.val / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f = (y j).val := by
  obtain ⟨u, v, h⟩ := split j y
  have hself : Function.update y j (y j) = y := by
    funext c
    by_cases e : c = j
    · subst e; simp
    · simp [Function.update_of_ne e]
  have hx := h (y j)
  rw [hself] at hx
  have hzval : z1.val = (pack (2 ^ f) m y).val := by
    rw [← hz]; rfl
  have hN : 0 < 2 ^ f := pow_pos (by norm_num) f
  have hzlt : (y j).val < 2 ^ f := (y j).isLt
  have hv : v.val < (2 ^ f) ^ (m - 1 - j.val) := v.isLt
  have hR : 0 < (2 ^ f) ^ (m - 1 - j.val) := pow_pos hN _
  rw [hzval, hx]
  have hdiv : ((u.val * 2 ^ f + (y j).val) * (2 ^ f) ^ (m - 1 - j.val) + v.val)
        / (2 ^ f) ^ (m - 1 - j.val)
      = u.val * 2 ^ f + (y j).val := by
    have e : ((u.val * 2 ^ f + (y j).val) * (2 ^ f) ^ (m - 1 - j.val) + v.val)
        = v.val + (2 ^ f) ^ (m - 1 - j.val) * (u.val * 2 ^ f + (y j).val) := by ring
    rw [e, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hv, zero_add]
  rw [hdiv]
  have e2 : (u.val * 2 ^ f + (y j).val) = (y j).val + 2 ^ f * u.val := by ring
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]

/-- The block size (`stride`) of one tapped digit inside the prefix
ordinal `u : Fin (pre true a f m G)`. -/
def stride {p k m : ℕ} (t : Slot p k m) (a : AstraPivot.Axis p k) (f G : ℕ) : ℕ :=
  match t with
  | .inl b => rest b f * middle f m G * front a f
  | .inr j => (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f

private theorem amount_inl (b a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (pre true a f m G)) :
    amount G (.inl b) a c u
      = c * (((u.val / (rest b f * middle f m G * front a f)) % 2 ^ f : ℕ)
          : ZMod (2 ^ f)) := by
  have hne : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
  obtain ⟨⟨h1, h2⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨q1, q2⟩, rfl⟩ := finProdFinEquiv.surjective h1
  have hm : 0 < middle f m G := Nat.lt_of_le_of_lt (Nat.zero_le _) q2.isLt
  have hf : 0 < front a f := Nat.lt_of_le_of_lt (Nat.zero_le _) h2.isLt
  have hu : (finProdFinEquiv (finProdFinEquiv (q1, q2), h2)).val
      = q1.val * (middle f m G * front a f)
        + (q2.val * front a f + h2.val) := by
    simp [finProdFinEquiv]; ring
  have hlow : q2.val * front a f + h2.val < middle f m G * front a f := by
    have h1' : q2.val * front a f + h2.val < (q2.val + 1) * front a f := by
      rw [add_mul, one_mul]; exact Nat.add_lt_add_left h2.isLt _
    exact lt_of_lt_of_le h1' (Nat.mul_le_mul_right _ (by have := q2.isLt; omega))
  have hnat : ((finProdFinEquiv (finProdFinEquiv (q1, q2), h2)).val
        / (rest b f * middle f m G * front a f)) % 2 ^ f
      = (q1.val / rest b f) % 2 ^ f := by
    rw [hu]
    have eS : rest b f * middle f m G * front a f
        = rest b f * (middle f m G * front a f) := by ring
    rw [eS, div_block_mul (Nat.mul_pos hm hf) hlow]
  have hdig : (q1.val / rest b f) % 2 ^ f
      = (((bankIndex p k f).symm q1) b).val := by
    have h := bank_digit b ((bankIndex p k f).symm q1)
    rwa [Equiv.apply_symm_apply] at h
  simp only [amount, Equiv.symm_apply_apply]
  rw [hnat, hdig, ZMod.natCast_zmod_val]

private theorem fpe_val {M N : ℕ} (x : Fin M) (y : Fin N) :
    (finProdFinEquiv (x, y)).val = y.val + N * x.val := by
  simp [finProdFinEquiv]

private theorem fpe_nested {B G R F : ℕ} (z1 : Fin B) (z2 : Fin G) (w2 : Fin B)
    (q1 : Fin R) (h2 : Fin F) :
    (finProdFinEquiv (finProdFinEquiv (q1, finProdFinEquiv
      (finProdFinEquiv (z1, z2), w2)), h2)).val
      = (q1.val * (B * G * B) + (w2.val + B * (z2.val + G * z1.val))) * F
        + h2.val := by
  simp only [fpe_val]
  ring

private theorem amount_inr (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f))
    (u : Fin (pre true a f m G)) :
    amount G (.inr j) a c u
      = c * (((u.val / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f))
          % 2 ^ f : ℕ) : ZMod (2 ^ f)) := by
  have hne : NeZero (2 ^ f) := ⟨pow_ne_zero f (by norm_num)⟩
  obtain ⟨⟨h1, h2⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨q1, q2⟩, rfl⟩ := finProdFinEquiv.surjective h1
  obtain ⟨⟨w1, w2⟩, rfl⟩ := finProdFinEquiv.surjective q2
  obtain ⟨⟨z1, z2⟩, rfl⟩ := finProdFinEquiv.surjective w1
  have hB : 0 < 2 ^ f := pow_pos (by norm_num) f
  have hm : 0 < (2 ^ f) ^ m := pow_pos hB m
  have hG : 0 < G := Nat.lt_of_le_of_lt (Nat.zero_le _) z2.isLt
  have hf : 0 < front a f := Nat.lt_of_le_of_lt (Nat.zero_le _) h2.isLt
  have hT : 0 < (2 ^ f) ^ (m - 1 - j.val) := pow_pos hB _
  have hu : (finProdFinEquiv (finProdFinEquiv (q1, finProdFinEquiv
        (finProdFinEquiv (z1, z2), w2)), h2)).val
      = (q1.val * middle f m G
        + (w2.val + (2 ^ f) ^ m * (z2.val + G * z1.val))) * front a f + h2.val :=
    fpe_nested z1 z2 w2 q1 h2
  set A1 := q1.val * middle f m G
    + (w2.val + (2 ^ f) ^ m * (z2.val + G * z1.val)) with hA1
  have eS : (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f
      = ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m) * front a f := by ring
  have step1 : ((finProdFinEquiv (finProdFinEquiv (q1, finProdFinEquiv
        (finProdFinEquiv (z1, z2), w2)), h2)).val
        / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f))
      = A1 / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m) := by
    rw [hu, eS]; exact div_block_mul hf h2.isLt
  have step2 : A1 / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m)
      = (q1.val * (2 ^ f) ^ m + z1.val) / (2 ^ f) ^ (m - 1 - j.val) := by
    have eA : A1 = (q1.val * (2 ^ f) ^ m + z1.val) * (G * (2 ^ f) ^ m)
        + (w2.val + (2 ^ f) ^ m * z2.val) := by
      rw [hA1]
      show q1.val * ((2 ^ f) ^ m * G * (2 ^ f) ^ m)
        + (w2.val + (2 ^ f) ^ m * (z2.val + G * z1.val)) = _
      ring
    have hlow : w2.val + (2 ^ f) ^ m * z2.val < G * (2 ^ f) ^ m := by
      have h1 : w2.val + (2 ^ f) ^ m * z2.val < (2 ^ f) ^ m * (z2.val + 1) := by
        rw [Nat.mul_add, mul_one, Nat.add_comm ((2 ^ f) ^ m * z2.val) ((2 ^ f) ^ m)]
        exact Nat.add_lt_add_right w2.isLt _
      have h2le : (2 ^ f) ^ m * (z2.val + 1) ≤ G * (2 ^ f) ^ m := by
        rw [Nat.mul_comm G ((2 ^ f) ^ m)]
        exact Nat.mul_le_mul_left _ z2.isLt
      exact lt_of_lt_of_le h1 h2le
    have eS2 : (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m
        = (2 ^ f) ^ (m - 1 - j.val) * (G * (2 ^ f) ^ m) := by ring
    rw [eA, eS2]; exact div_block_mul (Nat.mul_pos hG hm) hlow
  have hmod : ((q1.val * (2 ^ f) ^ m + z1.val) / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f
      = (z1.val / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f := by
    have e1 : (2 ^ f) ^ m = (2 ^ f) ^ (m - 1 - j.val) * (2 ^ f) ^ (j.val + 1) := by
      rw [← pow_add]; congr 1; omega
    have hnum : q1.val * (2 ^ f) ^ m + z1.val
        = z1.val + (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ (j.val + 1) * q1.val) := by
      conv_lhs => rw [show q1.val * (2 ^ f) ^ m
        = (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ (j.val + 1) * q1.val) by
          rw [e1]; ring]
      ring
    have hdivadd : (z1.val + (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ (j.val + 1) * q1.val))
          / (2 ^ f) ^ (m - 1 - j.val)
        = z1.val / (2 ^ f) ^ (m - 1 - j.val) + (2 ^ f) ^ (j.val + 1) * q1.val :=
      Nat.add_mul_div_left _ _ hT
    have step3 : (q1.val * (2 ^ f) ^ m + z1.val) / (2 ^ f) ^ (m - 1 - j.val)
        = q1.val * (2 ^ f) ^ (j.val + 1) + z1.val / (2 ^ f) ^ (m - 1 - j.val) := by
      rw [hnum, hdivadd, Nat.mul_comm ((2 ^ f) ^ (j.val + 1)) q1.val, Nat.add_comm]
    rw [step3]
    have e : q1.val * (2 ^ f) ^ (j.val + 1) = (2 ^ f) * (q1.val * (2 ^ f) ^ j.val) := by
      rw [pow_succ]; ring
    rw [e]
    simp
  have hdig : (z1.val / (2 ^ f) ^ (m - 1 - j.val)) % 2 ^ f
      = ((((packEquiv (2 ^ f) m).symm z1) j).val) :=
    pack_digit j ((packEquiv (2 ^ f) m).symm z1) z1 (Equiv.apply_symm_apply _ _)
  have hnat : ((finProdFinEquiv (finProdFinEquiv (q1, finProdFinEquiv
        (finProdFinEquiv (z1, z2), w2)), h2)).val
        / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)) % 2 ^ f
      = ((((packEquiv (2 ^ f) m).symm z1) j).val) := by
    rw [step1, step2, hmod, hdig]
  have hfin : (ZMod.finEquiv (2 ^ f) (((packEquiv (2 ^ f) m).symm z1) j)).val
      = (((packEquiv (2 ^ f) m).symm z1) j).val := finEquiv_val _
  simp only [amount, Equiv.symm_apply_apply]
  rw [hnat, ← hfin, ZMod.natCast_zmod_val]

/-- Final form, for any `Dose` record: `controls u` is `coeff` times the
single tapped digit `(u.val / stride) % 2^f`, cast into `ZMod (2^f)`. -/
theorem controls_eq {A : Type} [Codec A] (i : Dose (A := A))
    (u : Fin (pre true i.axis i.f i.m i.G)) :
    i.controls u = i.coeff * (((u.val / stride i.source i.axis i.f i.G) % 2 ^ i.f : ℕ)
      : ZMod (2 ^ i.f)) := by
  cases hs : i.source with
  | inl b =>
      have h := amount_inl (p := i.p) (k := i.k) (f := i.f) (m := i.m) (G := i.G) b i.axis i.coeff u
      unfold Dose.controls
      rw [hs]
      exact h
  | inr j =>
      have h := amount_inr (p := i.p) (k := i.k) (f := i.f) (m := i.m) (G := i.G) j i.axis i.coeff u
      unfold Dose.controls
      rw [hs]
      exact h

#print axioms controls_eq
#print axioms amount_inl
#print axioms amount_inr

end
end AdaptiveTape.NativeSite.AstraMint.StrokeDose
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

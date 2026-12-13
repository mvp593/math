/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFeed

/-! `Gate.post j` changing only the single target axis `a` of the right
reserve, with hom `z ↦ (c * z.1) • spike a` (scalar times the FIRST main
coordinate of pair `j` only), as a Dose-like gate at `AstraPivot.loc`.

The step coincides with the Tri `inject (.inr j) a c` step, so
`feedPieces` gives the exact ordinal decomposition.  The offset
(`amount`) is rewritten explicitly as a modular digit tap on the prefix
ordinal: `c * (((u.val / L) % 2^f : ℕ) : ZMod (2^f))`, where the stride
`L = stridePostLeft j a f G` is derived explicitly BEFORE that theorem
(see `stridePostLeft_spec`: `pre true a f m G` splits as
`radix * (2^f)^j.val` blocks of width `2^f * L`).
The modular extraction argument is the `amount_inr` argument of
slim13/dose, specialised here to the first-coordinate tap.
No `Fast` work is done; the conclusion is full ordinal equality.
All parameters `p k f m G S N`, axes, `j`, `a`, `c` vary freely. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePostLeft
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
noncomputable section
variable {p k f m G S N : ℕ}

/-- The scalar-times-first-coordinate hom into the single target axis. -/
def scalarFirst (a : AstraPivot.Axis p k) (c : ZMod (2^f)) :
    Pair (2^f) →+ Reserve p k (2^f) where
  toFun z := (c * z.1) • spike a
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, mul_add, add_smul]

theorem scalarFirst_apply (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (z : Pair (2^f)) : scalarFirst a c z = (c * z.1) • spike a := rfl

/-- The Dose-like post gate: `Gate.post j` of `scalarFirst a c`. -/
def gatePostLeft (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2^f)) :
    Gate p k (2^f) m :=
  .post j (scalarFirst a c)

theorem gatePostLeft_step (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2^f)) (x : Addr p k (2^f) m) :
    (gatePostLeft j a c).step x =
      (x.1, x.2.1, Function.update x.2.2 a (x.2.2 a + c * (x.2.1 j).1)) := by
  simp only [gatePostLeft, Gate.step, scalarFirst_apply, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a <;> simp [Pi.add_apply, spike, e]

theorem gatePostLeft_step_inject (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2^f)) (x : Addr p k (2^f) m) :
    (gatePostLeft j a c).step x = (inject (.inr j) a c).step x := by
  rw [gatePostLeft_step, inject_eq]
  rfl

/-- The stride `L`: block size of the tapped first-coordinate digit at
pair `j` inside a `pre true a f m G` prefix ordinal.  Derived FIRST,
before any offset theorem below. -/
def stridePostLeft (j : Fin m) (a : AstraPivot.Axis p k) (f G : ℕ) : ℕ :=
  (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f

/-- Explicit derivation of the stride: the whole prefix factors as
`radix p k f * (2^f)^j.val` blocks of width `2^f * L`. -/
theorem stridePostLeft_spec (j : Fin m) (a : AstraPivot.Axis p k) :
    pre true a f m G
      = (radix p k f * (2 ^ f) ^ j.val) * (2 ^ f * stridePostLeft j a f G) := by
  have hpow : (2 ^ f) ^ m
      = (2 ^ f) ^ j.val * (2 ^ f) ^ (m - 1 - j.val) * 2 ^ f := by
    have hj := j.isLt
    calc (2 ^ f) ^ m = (2 ^ f) ^ (j.val + (m - 1 - j.val) + 1) := by
            congr 1; omega
      _ = (2 ^ f) ^ j.val * (2 ^ f) ^ (m - 1 - j.val) * 2 ^ f := by
            rw [pow_add, pow_add]; ring
  simp only [pre, ite_true, middle, stridePostLeft]
  rw [hpow]
  ring

theorem stridePostLeft_pos (j : Fin m) (a : AstraPivot.Axis p k)
    (hG : 0 < G) (hf : 0 < front a f) : 0 < stridePostLeft j a f G := by
  unfold stridePostLeft
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (pow_pos (by norm_num) f) _) hG)
    (pow_pos (pow_pos (by norm_num) f) _)) hf

/-- The Dose-like offset on a prefix: scalar times the modular digit tap
`(u.val / L) % 2^f`, cast into `ZMod (2^f)`. -/
def offsetPostLeft (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (u : Fin (pre true a f m G)) : ZMod (2^f) :=
  c * (((u.val / stridePostLeft j a f G) % 2 ^ f : ℕ) : ZMod (2 ^ f))

/-! Modular digit extraction (inlined from slim13/dose `amount_inr`). -/

private theorem div_block_right {A C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / C = A := by
  have e : A * C + r = r + C * A := by ring
  rw [e, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, zero_add]

private theorem div_block_mul {A B C r : ℕ} (hC : 0 < C) (hr : r < C) :
    (A * C + r) / (B * C) = A / B := by
  have e : B * C = C * B := by ring
  rw [e, ← Nat.div_div_eq_div_mul, div_block_right hC hr]

private theorem finEquiv_val {n : ℕ} [NeZero n] (t : Fin n) :
    (ZMod.finEquiv n t).val = t.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    have := NeZero.pos n; omega⟩
  rfl

/-- One digit of a packed big-endian bank, by division and modulo. -/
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

/-- The Tri `amount` for the `.inr j` tap is exactly the modular tap
with stride `L = stridePostLeft j a f G`. -/
private theorem amount_inr_mod (j : Fin m) (a : AstraPivot.Axis p k) (c : ZMod (2^f))
    (u : Fin (pre true a f m G)) :
    amount G (.inr j) a c u
      = c * (((u.val / stridePostLeft j a f G) % 2 ^ f : ℕ) : ZMod (2 ^ f)) := by
  show amount G (.inr j) a c u
      = c * (((u.val / ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f))
          % 2 ^ f : ℕ) : ZMod (2 ^ f))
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

/-- The Dose-like offset is exactly the Tri `amount` for this gate. -/
theorem offsetPostLeft_eq_amount (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2^f)) (u : Fin (pre true a f m G)) :
    offsetPostLeft j a c u = amount G (.inr j) a c u :=
  (amount_inr_mod j a c u).symm

/-- Full ordinal equality for `gatePostLeft` at `AstraPivot.loc`, with
the offset given by the modular digit tap `offsetPostLeft`. -/
theorem postLeftPieces (h : Capacity p k f m G S = N) (j : Fin m)
    (a : AstraPivot.Axis p k) (c : ZMod (2^f)) (gi : Fin G) (s : Fin S)
    (x : Addr p k (2^f) m) :
    ∃ u : Fin (pre true a f m G), ∃ z : ZMod (2^f), ∃ v : Fin (post true a f m G S),
      (loc h gi s x).val = (u.val*2^f+z.val)*post true a f m G S+v.val ∧
      (loc h gi s ((gatePostLeft j a c).step x)).val =
        (u.val*2^f+(z+offsetPostLeft j a c u).val)*post true a f m G S+v.val := by
  obtain ⟨u, z, v, ha, hb⟩ := feedPieces h (.inr j) a c gi s x
  refine ⟨u, z, v, ha, ?_⟩
  rw [gatePostLeft_step_inject, offsetPostLeft_eq_amount]
  exact hb

#print axioms gatePostLeft_step
#print axioms stridePostLeft_spec
#print axioms offsetPostLeft_eq_amount
#print axioms postLeftPieces
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostLeft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

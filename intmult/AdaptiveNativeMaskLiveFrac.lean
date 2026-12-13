/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveFused
import AdaptiveNativeMaskLiveKey

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveFrac

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveFused
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry OddFraction localOddFraction localOddFraction_value
  localOddFraction_num_ne_zero)

/-! ## 1. Unary multiplication by a fold of appends -/

/-- One step of the unary multiplication fold: append the multiplicand. -/
def mulStep (s : (Tally × Tally) × Unit) : Tally × Tally :=
  (s.1.1 ++ s.1.2, s.1.2)

@[fun_prop]
theorem mulStep_easy : Easy mulStep := by
  unfold mulStep
  fun_prop

/-- **Unary multiplication**: fold an append of the multiplicand over the multiplier. -/
def mulTally (p : Tally × Tally) : Tally :=
  (p.2.foldl (fun s u => mulStep (s, u)) ([], p.1)).1

theorem mulFold_length (l : List Unit) (acc m : Tally) :
    (l.foldl (fun s u => mulStep (s, u)) (acc, m)).1.length
      = acc.length + l.length * m.length := by
  induction l generalizing acc with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, List.length_cons]
    have h := ih (acc := acc ++ m)
    simp only [mulStep] at h ⊢
    rw [h, List.length_append]
    ring

theorem mulTally_length (a b : Tally) : (mulTally (a, b)).length = b.length * a.length := by
  simp [mulTally, mulFold_length]

theorem mulStep_size (s : Tally × Tally) (u : Unit) :
    size (mulStep (s, u)) ≤ size s + size s.2 := by
  have h := size_append_right (s.1) (s.2)
  simp only [mulStep, size_prod]
  omega

theorem mulFold_size (l : Tally) (acc m : Tally) :
    size (l.foldl (fun s u => mulStep (s, u)) (acc, m))
      ≤ size acc + l.length * size m + size m + 1 := by
  induction l generalizing acc with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (acc := acc ++ m)
    simp only [mulStep] at h1 ⊢
    have h2 := ih (acc := acc)
    have happ : size (acc ++ m) + 1 = size acc + size m := size_append_right acc m
    have hpos : 1 ≤ size m := size_pos m
    have hrw : (l.length + 1) * size m = l.length * size m + size m := by ring
    rw [hrw]
    omega

theorem mulFold_poly :
    Poly (fun i : List Unit × (Tally × Tally) =>
      i.1.foldl (fun s u => mulStep (s, u)) i.2) := by
  refine Poly.fold_left mulStep_easy.poly 8 2 ?_
  intro s l hpre
  have h1 := mulFold_size l s.2.1 s.2.2
  have hsp : size s = size s.1 + size s.2 + 1 := size_prod s
  have hs2 : size s.2 = size s.2.1 + size s.2.2 + 1 := size_prod s.2
  have hsl : size s.1 ≤ size s := by omega
  have hlen : l.length ≤ size s := le_trans (prefix_length_le hpre) hsl
  have hm : size s.2.2 ≤ size s := by omega
  have hm1 : size s.2.1 ≤ size s := by omega
  have hpos : 1 ≤ size s := size_pos s
  have hbound : l.length * size s.2.2 ≤ size s * size s := Nat.mul_le_mul hlen hm
  have hmul : size s * size s ≤ (size s + 1) * (size s + 1) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsq : (size s + 1) * (size s + 1) = (size s + 1) ^ 2 := (pow_two _).symm
  nlinarith [h1, hbound, hmul, hsq, hsp, hs2]

@[fun_prop]
theorem mulTally_poly : Poly (fun p : Tally × Tally => mulTally p) := by
  have hi : Poly (fun p : Tally × Tally =>
      (p.2, ((([] : Tally), p.1) : Tally × Tally))) := by fun_prop
  have h1 := hi.compose mulFold_poly
  have hproj : Poly (fun s : Tally × Tally => s.1) := by fun_prop
  exact h1.compose hproj

theorem mulTally_bounded :
    ∃ C e : ℕ,
      let budget (p : Tally × Tally) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (mulTally p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := mulTally_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 2. Unary subtraction, the sign vector and the total zero test -/

/-- `drop` with a computed unary count is linear. -/
theorem drop_easy {Z : Type} [Codec Z] {f g : Z → Tally} (hf : Easy f) (hg : Easy g) :
    Easy (fun z => (g z).drop (f z).length) :=
  (easy_cut (hf.pair hg)).sndCompose

/-- Unary subtraction, truncated at zero. -/
def subTally (p : Tally × Tally) : Tally := p.1.drop p.2.length

theorem subTally_length (a b : Tally) : (subTally (a, b)).length = a.length - b.length := by
  simp [subTally, List.length_drop]

@[fun_prop]
theorem subTally_easy : Easy (fun p : Tally × Tally => subTally p) := by
  have h : Easy (fun p : Tally × Tally => (p.1 : Tally).drop (p.2).length) :=
    drop_easy (f := fun p : Tally × Tally => p.2) (g := fun p : Tally × Tally => p.1)
      (by fun_prop) (by fun_prop)
  simpa [subTally] using h

@[fun_prop]
theorem subTally_poly : Poly (fun p : Tally × Tally => subTally p) := subTally_easy.poly

/-- Boolean xor, branchless. -/
def xorTag (p : Bool × Bool) : Bool := (p.1 && !p.2) || (!p.1 && p.2)

@[fun_prop]
theorem xorTag_poly : Poly (fun p : Bool × Bool => xorTag p) := by
  unfold xorTag
  have h1 : Poly (fun p : Bool × Bool => p.1 && !p.2) :=
    (Easy.fst.poly.pair (Easy.snd.poly.compose notPoly)).compose andPoly
  have h2 : Poly (fun p : Bool × Bool => !p.1 && p.2) :=
    ((Easy.fst.poly.compose notPoly).pair Easy.snd.poly).compose andPoly
  exact Poly.compose (f := fun p : Bool × Bool => (p.1 && !p.2, !p.1 && p.2))
    (g := fun p : Bool × Bool => p.1 || p.2) (h1.pair h2) orPoly

/-- The xor of three booleans, as a sign flip. -/
def xor3 (p : Bool × Bool × Bool) : Bool := xorTag (xorTag (p.1, p.2.1), p.2.2)

@[fun_prop]
theorem xor3_poly : Poly (fun p : Bool × Bool × Bool => xor3 p) := by
  unfold xor3
  have hinner : Poly (fun p : Bool × Bool × Bool => xorTag (p.1, p.2.1)) :=
    Poly.compose (f := fun p : Bool × Bool × Bool => (p.1, p.2.1)) (g := xorTag)
      (by fun_prop) xorTag_poly
  have hpair : Poly (fun p : Bool × Bool × Bool => (xorTag (p.1, p.2.1), p.2.2)) :=
    hinner.pair (by fun_prop)
  exact Poly.compose (f := fun p : Bool × Bool × Bool => (xorTag (p.1, p.2.1), p.2.2))
    (g := xorTag) hpair xorTag_poly

/-- The zero test on a unary number. -/
def zeroTally (v : Tally) : Bool := decide (v.length = 0)

@[fun_prop]
theorem zeroTally_easy : Easy (fun v : Tally => zeroTally v) := by
  simpa [zeroTally] using isEmptyTally_easy

@[fun_prop]
theorem zeroTally_poly : Poly (fun v : Tally => zeroTally v) := zeroTally_easy.poly

/-! ## 3. The exact unreduced Schur fraction, read off the fused tape output -/

/-- Signed fraction: sign, unary numerator magnitude, unary denominator. -/
abbrev FracEnc := (Bool × Tally) × Tally

/-- The value of the encoded fraction: one division in `ℚ`, not executed by the tape. -/
def fracValue (f : FracEnc) : ℚ :=
  (if f.1.1 then -(((f.1.2).length : ℕ) : ℚ) else (((f.1.2).length : ℕ) : ℚ)) /
    (((f.2).length : ℕ) : ℚ)

/-- The positive product `x * w`. -/
def fracPos (p : LiveEntryInput) : Tally := mulTally (fusedX p, fusedW p)

/-- The negative product `y * z`. -/
def fracNeg (p : LiveEntryInput) : Tally := mulTally (fusedY p, fusedZ p)

/-- The numerator magnitude `|x*w - y*z|`. -/
def fracMag (p : LiveEntryInput) : Tally :=
  bif rowLt (fracPos p) (fracNeg p) then subTally (fracNeg p, fracPos p)
    else subTally (fracPos p, fracNeg p)

/-- The numerator sign: the two swap signs together with the sign of `x*w - y*z`. -/
def fracSign (p : LiveEntryInput) : Bool :=
  xor3 (fusedRowNeg p, fusedColNeg p, rowLt (fracPos p) (fracNeg p))

/-- **The exact unreduced Schur fraction on the tape.**  Numerator `±(x*w - y*z)` and
denominator `w`; when the pivot read `w` is zero the total encoding is `0/1`. -/
def schurFrac (p : LiveEntryInput) : FracEnc :=
  bif zeroTally (fusedW p) then ((false, ([] : Tally)), tally 1)
    else ((fracSign p, fracMag p), fusedW p)

@[fun_prop]
theorem rowLt_poly : Poly (fun p : Tally × Tally => rowLt p.1 p.2) := rowLtPoly

@[fun_prop]
theorem fracPos_poly : Poly fracPos := by
  have h : Poly (fun p : LiveEntryInput => (fusedX p, fusedW p)) := by fun_prop
  exact Poly.compose (f := fun p : LiveEntryInput => (fusedX p, fusedW p))
    (g := mulTally) h mulTally_poly

@[fun_prop]
theorem fracNeg_poly : Poly fracNeg := by
  have h : Poly (fun p : LiveEntryInput => (fusedY p, fusedZ p)) := by fun_prop
  exact Poly.compose (f := fun p : LiveEntryInput => (fusedY p, fusedZ p))
    (g := mulTally) h mulTally_poly

@[fun_prop]
theorem fracMag_poly : Poly fracMag := by
  unfold fracMag
  fun_prop

@[fun_prop]
theorem fracSign_poly : Poly fracSign := by
  unfold fracSign
  fun_prop

@[fun_prop]
theorem schurFrac_poly : Poly schurFrac := by
  unfold schurFrac
  fun_prop

theorem schurFrac_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (schurFrac p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := schurFrac_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 4. The numeric core: the encoded fraction is the sign-scaled Schur value -/

/-- The three-way sign flip is the product of the three sign flips. -/
theorem xor3_sign_prod (a b c : Bool) :
    (if xor3 (a, b, c) then (-1 : ℚ) else 1) =
      (if a then (-1 : ℚ) else 1) * (if b then (-1 : ℚ) else 1) *
        (if c then (-1 : ℚ) else 1) := by
  cases a <;> cases b <;> cases c <;> simp [xor3, xorTag]

/-- A sign flip times a magnitude is the signed magnitude. -/
theorem if_neg_mag (b : Bool) (m : ℕ) :
    (if b then -((m : ℚ)) else ((m : ℚ))) = (if b then (-1 : ℚ) else 1) * (m : ℚ) := by
  cases b <;> simp

/-- The comparison sign times the truncated difference is the difference. -/
theorem cmp_sign_mag (A B : ℕ) :
    (if A < B then (-1 : ℚ) else 1) * (((if A < B then B - A else A - B : ℕ)) : ℚ)
      = (A : ℚ) - (B : ℚ) := by
  by_cases h : A < B
  · simp only [h, ite_true]
    push_cast [h.le]
    ring
  · simp only [h, ite_false]
    have hle : B ≤ A := by omega
    push_cast [hle]
    ring

/-- A flag is `true` exactly when its sign flip is `-1`. -/
theorem flag_neg_iff (b : Bool) : b = true ↔ (if b then (-1 : ℚ) else 1) = -1 := by
  cases b
  · simp only [Bool.false_eq_true, false_iff, ite_false]
    norm_num
  · simp

/-- A sign flip is `1` or `-1`. -/
theorem flag_pm (b : Bool) :
    (if b then (-1 : ℚ) else 1) = 1 ∨ (if b then (-1 : ℚ) else 1) = -1 := by
  cases b <;> simp

/-- **The numeric core.**  The unreduced encoding `±(A - B)/w` with sign flags that agree
with two signs `σ`, `τ` evaluates to `σ * τ * (A - B) / w`. -/
theorem fracValue_core (A B w : ℕ) (bσ bτ : Bool) (σ τ : ℚ)
    (hσ : bσ = true ↔ σ = -1) (hτ : bτ = true ↔ τ = -1)
    (hσpm : σ = 1 ∨ σ = -1) (hτpm : τ = 1 ∨ τ = -1) (hw : w ≠ 0) :
    fracValue ((xor3 (bσ, bτ, decide (A < B)),
        ((if A < B then tally (B - A) else tally (A - B)))), tally w)
      = σ * τ * (((A : ℚ) - (B : ℚ)) / (w : ℚ)) := by
  have hw' : ((w : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hw
  have hσ' : (if bσ then (-1 : ℚ) else 1) = σ := by
    by_cases hb : bσ
    · rw [ite_eq_left hb]; exact (hσ.mp hb).symm
    · rw [ite_eq_right hb]
      rcases hσpm with h1 | h1
      · exact h1.symm
      · exact absurd h1 (fun hs => hb (hσ.mpr hs))
  have hτ' : (if bτ then (-1 : ℚ) else 1) = τ := by
    by_cases hb : bτ
    · rw [ite_eq_left hb]; exact (hτ.mp hb).symm
    · rw [ite_eq_right hb]
      rcases hτpm with h1 | h1
      · exact h1.symm
      · exact absurd h1 (fun hs => hb (hτ.mpr hs))
  have hmags : ((if A < B then tally (B - A) else tally (A - B)) : Tally).length
      = (if A < B then B - A else A - B) := by
    by_cases h : A < B <;> simp [h]
  have hsc : (if decide (A < B) then (-1 : ℚ) else 1)
      = (if A < B then (-1 : ℚ) else 1) := by
    by_cases h : A < B <;> simp [h]
  unfold fracValue
  simp only [hmags]
  rw [if_neg_mag, xor3_sign_prod, hσ', hτ', hsc]
  have hgroup : σ * τ * (if A < B then (-1 : ℚ) else 1) *
        ((if A < B then B - A else A - B : ℕ) : ℚ)
      = σ * τ * ((if A < B then (-1 : ℚ) else 1) *
        ((if A < B then B - A else A - B : ℕ) : ℚ)) := by
    ring
  rw [hgroup, cmp_sign_mag, tally_length, mul_div_assoc]

/-! ## 5. The readback: the encoded fraction is the fused value on the reachable tuple -/

/-- **The pivot read is nonzero on a nonzero stage matrix.** -/
theorem fusedW_ne_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r) :
    (fusedW (fusedInput p u r t i j)).length ≠ 0 := by
  have hbest := fusedScan_best_ne p u r t i j hnz
  have hnz' : ∃ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hnz
    refine ⟨finSuccSumUnit r a, finSuccSumUnit r b, ?_⟩
    rw [stepMatrix_finSucc, liveStageRat_ne_zero_iff p u (r + 1) t a.1 b.1 a.2 b.2]
    exact hab
  obtain ⟨a0, b0, hsel0, hne0, -⟩ :=
    selectLeastPivot_spec (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) hnz'
  obtain ⟨ρ, hselp, hrow, hcol⟩ := stepMatrix_pivot_from_scan p u t hnz
  have hi0 : stepScanRow p u r t = ρ.index.1 :=
    Fin.ext (by rw [stepScanRow_val p u r t hbest]; exact hrow)
  have hj0 : stepScanCol p u r t = ρ.index.2 :=
    Fin.ext (by rw [stepScanCol_val p u r t hbest]; exact hcol)
  have h2 : (a0, b0) = (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) := by
    have h1 : some (a0, b0) = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) := by
      rw [← hsel0, hselp]
    exact Option.some.inj h1
  have ha0 : a0 = finSuccSumUnit r (stepScanRow p u r t) := by
    rw [show a0 = finSuccSumUnit r ρ.index.1 from by simpa using congrArg Prod.fst h2, hi0]
  have hb0 : b0 = finSuccSumUnit r (stepScanCol p u r t) := by
    rw [show b0 = finSuccSumUnit r ρ.index.2 from by simpa using congrArg Prod.snd h2, hj0]
  have hne' : stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) ≠ 0 := by
    rw [← ha0, ← hb0]
    exact hne0
  have hv : ((fusedW (fusedInput p u r t i j)).length : ℚ) =
      stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t)) := by
    rw [fusedW_length p u r t i j hbest, stepMatrix_entry_stageMatrix,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  intro h0
  refine hne' ?_
  rw [← hv, h0]
  simp

/-- **The encoding of the numerator magnitude**, as a unary tally. -/
theorem fracMag_eq (p : Packet) (u : PacketAddress p) (r' t : ℕ) (i j : Fin r') :
    fracMag (fusedInput p u r' t i j) =
      (if (fusedX (fusedInput p u r' t i j)).length * (fusedW (fusedInput p u r' t i j)).length
          < (fusedY (fusedInput p u r' t i j)).length * (fusedZ (fusedInput p u r' t i j)).length
        then tally ((fusedY (fusedInput p u r' t i j)).length *
            (fusedZ (fusedInput p u r' t i j)).length -
          (fusedX (fusedInput p u r' t i j)).length * (fusedW (fusedInput p u r' t i j)).length)
        else tally ((fusedX (fusedInput p u r' t i j)).length *
            (fusedW (fusedInput p u r' t i j)).length -
          (fusedY (fusedInput p u r' t i j)).length * (fusedZ (fusedInput p u r' t i j)).length)) := by
  have hpos : (fracPos (fusedInput p u r' t i j)).length =
      (fusedX (fusedInput p u r' t i j)).length * (fusedW (fusedInput p u r' t i j)).length := by
    simp only [fracPos, mulTally_length]
    rw [Nat.mul_comm]
  have hneg : (fracNeg (fusedInput p u r' t i j)).length =
      (fusedY (fusedInput p u r' t i j)).length * (fusedZ (fusedInput p u r' t i j)).length := by
    simp only [fracNeg, mulTally_length]
    rw [Nat.mul_comm]
  have hbif : (bif rowLt (fracPos (fusedInput p u r' t i j)) (fracNeg (fusedInput p u r' t i j)) then
        subTally (fracNeg (fusedInput p u r' t i j), fracPos (fusedInput p u r' t i j))
      else subTally (fracPos (fusedInput p u r' t i j), fracNeg (fusedInput p u r' t i j))).length
      = (if (fracPos (fusedInput p u r' t i j)).length < (fracNeg (fusedInput p u r' t i j)).length
        then (fracNeg (fusedInput p u r' t i j)).length - (fracPos (fusedInput p u r' t i j)).length
        else (fracPos (fusedInput p u r' t i j)).length - (fracNeg (fusedInput p u r' t i j)).length) := by
    by_cases h : (fracPos (fusedInput p u r' t i j)).length <
        (fracNeg (fusedInput p u r' t i j)).length
    · rw [rowLt_eq, decide_eq_true h, ite_eq_left h]
      show (subTally (fracNeg (fusedInput p u r' t i j), fracPos (fusedInput p u r' t i j))).length
        = (fracNeg (fusedInput p u r' t i j)).length - (fracPos (fusedInput p u r' t i j)).length
      rw [subTally_length]
    · rw [rowLt_eq, decide_eq_false h, ite_eq_right h]
      show (subTally (fracPos (fusedInput p u r' t i j), fracNeg (fusedInput p u r' t i j))).length
        = (fracPos (fusedInput p u r' t i j)).length - (fracNeg (fusedInput p u r' t i j)).length
      rw [subTally_length]
  rw [← tally_length_eq (fracMag (fusedInput p u r' t i j))]
  unfold fracMag
  rw [hbif, hpos, hneg]
  by_cases h : (fusedX (fusedInput p u r' t i j)).length * (fusedW (fusedInput p u r' t i j)).length
      < (fusedY (fusedInput p u r' t i j)).length * (fusedZ (fusedInput p u r' t i j)).length
  · simp only [h, ite_true]
  · simp only [h, ite_false]

/-- **The exact readback on the reachable tuple.**  On a nonzero live stage matrix the
unreduced fraction the tape emits — numerator `±(x*w - y*z)`, denominator `w` — evaluates to
the fused value, i.e. to the next pivot-input block entry.  Nothing is supplied: the pivot,
the entries and the signs are all read from the input's own mask word. -/
theorem fracValue_schurFrac {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r) :
    fracValue (schurFrac (fusedInput p u r t i j)) = nextEntry p u r t i j := by
  have hbest := fusedScan_best_ne p u r t i j hnz
  have hw := fusedW_ne_zero p u t hnz i j
  have hbranch : schurFrac (fusedInput p u r t i j) =
      ((fracSign (fusedInput p u r t i j), fracMag (fusedInput p u r t i j)),
        fusedW (fusedInput p u r t i j)) := by
    unfold schurFrac zeroTally
    rw [decide_eq_false hw]
    simp
  rw [hbranch, ← fusedValue_eq_nextEntry p u t hnz i j, fusedValue_fusedNext]
  have hmag := fracMag_eq p u r t i j
  have hsign : fracSign (fusedInput p u r t i j) =
      xor3 (fusedRowNeg (fusedInput p u r t i j), fusedColNeg (fusedInput p u r t i j),
        decide ((fusedX (fusedInput p u r t i j)).length * (fusedW (fusedInput p u r t i j)).length
          < (fusedY (fusedInput p u r t i j)).length * (fusedZ (fusedInput p u r t i j)).length)) := by
    have hpos : (fracPos (fusedInput p u r t i j)).length =
        (fusedX (fusedInput p u r t i j)).length * (fusedW (fusedInput p u r t i j)).length := by
      simp only [fracPos, mulTally_length]
      rw [Nat.mul_comm]
    have hneg : (fracNeg (fusedInput p u r t i j)).length =
        (fusedY (fusedInput p u r t i j)).length * (fusedZ (fusedInput p u r t i j)).length := by
      simp only [fracNeg, mulTally_length]
      rw [Nat.mul_comm]
    unfold fracSign
    rw [rowLt_eq, hpos, hneg]
  rw [hsign, hmag, ← tally_length_eq (fusedW (fusedInput p u r t i j))]
  simp only [tally_length]
  have hcore := fracValue_core
    ((fusedX (fusedInput p u r t i j)).length * (fusedW (fusedInput p u r t i j)).length)
    ((fusedY (fusedInput p u r t i j)).length * (fusedZ (fusedInput p u r t i j)).length)
    ((fusedW (fusedInput p u r t i j)).length)
    (fusedRowNeg (fusedInput p u r t i j)) (fusedColNeg (fusedInput p u r t i j))
    (if fusedRowNeg (fusedInput p u r t i j) then (-1 : ℚ) else 1)
    (if fusedColNeg (fusedInput p u r t i j) then (-1 : ℚ) else 1)
    (flag_neg_iff _) (flag_neg_iff _) (flag_pm _) (flag_pm _) hw
  rw [hcore]
  have hW : ((fusedW (fusedInput p u r t i j)).length : ℚ) ≠ 0 := by
    exact_mod_cast hw
  have hX : (((fusedX (fusedInput p u r t i j)).length * (fusedW (fusedInput p u r t i j)).length : ℕ) : ℚ)
      = ((fusedX (fusedInput p u r t i j)).length : ℚ) * ((fusedW (fusedInput p u r t i j)).length : ℚ) := by
    push_cast
    ring
  have hY : (((fusedY (fusedInput p u r t i j)).length * (fusedZ (fusedInput p u r t i j)).length : ℕ) : ℚ)
      = ((fusedY (fusedInput p u r t i j)).length : ℚ) * ((fusedZ (fusedInput p u r t i j)).length : ℚ) := by
    push_cast
    ring
  rw [hX, hY]
  field_simp

/-! ## 6. The total zero-pivot ABI -/

/-- On the zero pivot read the total encoding is exactly `0/1`. -/
theorem schurFrac_zero (p : LiveEntryInput) (h0 : (fusedW p).length = 0) :
    schurFrac p = ((false, ([] : Tally)), tally 1) := by
  unfold schurFrac zeroTally
  rw [decide_eq_true h0]
  simp

theorem fracValue_zero : fracValue ((false, ([] : Tally)), tally 1) = 0 := by
  unfold fracValue
  simp

/-- **The zero branch**: on a zero pivot read the emitted fraction is `0/1`, of value `0`. -/
theorem fracValue_schurFrac_of_zero (p : LiveEntryInput) (h0 : (fusedW p).length = 0) :
    fracValue (schurFrac p) = 0 := by
  rw [schurFrac_zero p h0, fracValue_zero]

/-- **The encoded denominator is always positive**: the ABI is total, `0/1` on the zero
branch and the pivot read otherwise. -/
theorem schurFrac_den_ne_zero (p : LiveEntryInput) : (schurFrac p).2.length ≠ 0 := by
  by_cases h0 : (fusedW p).length = 0
  · rw [schurFrac_zero p h0]
    simp
  · unfold schurFrac zeroTally
    rw [decide_eq_false h0]
    simp [h0]

/-! ## 7. Odd normalization: stripping the common power of two -/

/-- If the `2`-adic valuation of `N` is at least that of `D`, then `2 ^ val D` divides `N`. -/
theorem pow_padicValNat_dvd_of_le {N D : ℕ} (h : padicValNat 2 D ≤ padicValNat 2 N) :
    2 ^ padicValNat 2 D ∣ N :=
  (pow_dvd_pow 2 h).trans pow_padicValNat_dvd

/-- **The stripped denominator is odd.** -/
theorem odd_div_pow_padicValNat (n : ℕ) (hn : n ≠ 0) : Odd (n / 2 ^ padicValNat 2 n) := by
  have hdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (by positivity)
  have hnot : ¬ (2 ^ 1 ∣ n / 2 ^ padicValNat 2 n) := by
    rw [padicValNat_dvd_iff_le (p := 2) (a := n / 2 ^ padicValNat 2 n) (n := 1) hpos.ne',
      padicValNat.div_pow hdvd, Nat.sub_self]
    omega
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact hnot

/-- **Halving numerator and denominator by the same power of two preserves the value.** -/
theorem frac_div_cancel (N D k : ℕ) (hN : 2 ^ k ∣ N) (hD : 2 ^ k ∣ D) :
    ((N / 2 ^ k : ℕ) : ℚ) / ((D / 2 ^ k : ℕ) : ℚ) = (N : ℚ) / D :=
  Nat.cast_div_div_div_cancel_right hD hN

/-- The `2`-adic valuation of a natural number read as a rational. -/
theorem padicValRat_natCast_le_iff (N D : ℕ) :
    padicValRat 2 (N : ℚ) ≤ padicValRat 2 (D : ℚ) ↔ padicValNat 2 N ≤ padicValNat 2 D := by
  rw [← padicValRat_of_nat (p := 2) N, ← padicValRat_of_nat (p := 2) D, Nat.cast_le]

/-- **Least valuation gives the common power of two** at the level of natural numbers. -/
theorem pow_padicValNat_dvd_of_padicValRat_le {N D : ℕ}
    (h : padicValRat 2 (N : ℚ) ≤ padicValRat 2 (D : ℚ)) : 2 ^ padicValNat 2 N ∣ D :=
  pow_padicValNat_dvd_of_le ((padicValRat_natCast_le_iff N D).1 h)

/-- Two multiples of `2 ^ v` that agree modulo both `2 ^ v` factors have the same valuation
lower bound, hence the difference is still a multiple. -/
theorem pow_dvd_mul_sub {v a b : ℕ} (ha : 2 ^ v ∣ a) (hb : 2 ^ v ∣ b) : 2 ^ v ∣ a - b :=
  Nat.dvd_sub ha hb

theorem pow_dvd_mul_right {v a b : ℕ} (hb : 2 ^ v ∣ b) : 2 ^ v ∣ a * b :=
  dvd_mul_of_dvd_right hb a

/-- **Odd-denominator normal form of an unreduced fraction.** Once the `2`-adic valuation of the
denominator divides the numerator, halving both by it preserves the value and makes the
denominator odd. -/
theorem odd_normal_form (N D : ℕ) (hN : 2 ^ padicValNat 2 D ∣ N) (hD0 : D ≠ 0) :
    ((N / 2 ^ padicValNat 2 D : ℕ) : ℚ) / ((D / 2 ^ padicValNat 2 D : ℕ) : ℚ) = (N : ℚ) / D ∧
      Odd (D / 2 ^ padicValNat 2 D) :=
  ⟨frac_div_cancel N D _ hN pow_padicValNat_dvd, odd_div_pow_padicValNat D hD0⟩

/-- Repacking an unreduced fraction into the `tally`-shaped ABI after stripping `2 ^ k` from both
parts does not change its value. -/
theorem fracValue_div_cancel (b : Bool) (N D k : ℕ) (hN : 2 ^ k ∣ N) (hD : 2 ^ k ∣ D) :
    fracValue ((b, tally (N / 2 ^ k)), tally (D / 2 ^ k)) = fracValue ((b, tally N), tally D) := by
  have h := frac_div_cancel N D k hN hD
  unfold fracValue
  simp only [tally_length]
  cases b
  · simpa using h
  · simpa [neg_div] using congrArg Neg.neg h

/-! ## 8. The odd readback on the reachable tuple -/

/-- **The odd readback.** On a reachable tuple with a nonzero stage matrix, if the `2`-adic
valuation of the pivot read divides the numerator read, then re-encoding the stripped counts
reproduces the next-block entry exactly, and the encoded denominator is odd. -/
theorem schurFrac_odd_normalized {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r)
    (hdiv : 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length
      ∣ (fracMag (fusedInput p u r t i j)).length) :
    Odd ((fusedW (fusedInput p u r t i j)).length
        / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length) ∧
      fracValue ((fracSign (fusedInput p u r t i j),
          tally ((fracMag (fusedInput p u r t i j)).length
            / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length)),
          tally ((fusedW (fusedInput p u r t i j)).length
            / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length))
        = nextEntry p u r t i j := by
  set pin : LiveEntryInput := fusedInput p u r t i j with hpin
  have hval := fracValue_schurFrac p u t hnz i j
  rw [← hpin] at hval
  have hw : (fusedW pin).length ≠ 0 := fusedW_ne_zero p u t hnz i j
  have hbranch : schurFrac pin = ((fracSign pin, fracMag pin), fusedW pin) := by
    unfold schurFrac zeroTally
    rw [decide_eq_false hw]
    simp
  refine ⟨odd_div_pow_padicValNat _ hw, ?_⟩
  rw [fracValue_div_cancel (b := fracSign pin) (N := (fracMag pin).length)
    (D := (fusedW pin).length) (k := padicValNat 2 (fusedW pin).length) hdiv
    pow_padicValNat_dvd, tally_length_eq (fracMag pin), tally_length_eq (fusedW pin),
    ← hbranch]
  exact hval

/-! ## 8b. Least valuation: the numerator carries the pivots power of two -/

/-- **Least valuation gives the common power of two.** If the selector's pivot has least
`2`-adic valuation among the nonzero entries of `stepMatrix`, then the pivot read's power of two
divides both the numerator products, hence the signed numerator read. -/
theorem fracMag_dvd_of_min {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r)
    (hmin : ∀ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 →
      padicValRat 2 (stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t)))
        ≤ padicValRat 2 (stepMatrix p u r t a b)) :
    2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length
      ∣ (fracMag (fusedInput p u r t i j)).length := by
  set pin : LiveEntryInput := fusedInput p u r t i j with hpin
  have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
  have hW : (fusedW pin).length
      = stageMatrix p u (r + 1) t (stepScanRow p u r t).1 (stepScanCol p u r t).1 := by
    rw [fusedW_length p u r t i j hbest]
    simp
  have key : ∀ A B : Fin (r + 1), stageMatrix p u (r + 1) t A.1 B.1 ≠ 0 →
      padicValNat 2 (fusedW pin).length
        ≤ padicValNat 2 (stageMatrix p u (r + 1) t A.1 B.1) := by
    intro A B hne
    have hstep := hmin (finSuccSumUnit r A) (finSuccSumUnit r B) (by
      rw [stepMatrix_entry_stageMatrix]
      simp only [Equiv.symm_apply_apply]
      exact Nat.cast_ne_zero.2 hne)
    rw [stepMatrix_entry_stageMatrix, stepMatrix_entry_stageMatrix] at hstep
    simp only [Equiv.symm_apply_apply] at hstep
    rw [← hW] at hstep
    exact (padicValRat_natCast_le_iff _ _).1 hstep
  have hx : 2 ^ padicValNat 2 (fusedW pin).length
      ∣ (fusedX pin).length * (fusedW pin).length :=
    dvd_mul_of_dvd_right pow_padicValNat_dvd _
  have hy : 2 ^ padicValNat 2 (fusedW pin).length ∣ (fusedY pin).length := by
    rw [fusedY_length p u r t i j hbest]
    generalize hY : stageMatrix p u (r + 1) t
      ((finSuccSumUnit r).symm
        (reachPerm (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i))).1
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t))).1 = E
    by_cases h0 : E = 0
    · rw [h0]
      exact dvd_zero _
    · rw [← hY] at h0 ⊢
      exact pow_padicValNat_dvd_of_le (key _ _ h0)
  have hz : 2 ^ padicValNat 2 (fusedW pin).length ∣ (fusedZ pin).length := by
    rw [fusedZ_length p u r t i j hbest]
    generalize hZ : stageMatrix p u (r + 1) t
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t))).1
      ((finSuccSumUnit r).symm
        (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j))).1 = E
    by_cases h0 : E = 0
    · rw [h0]
      exact dvd_zero _
    · rw [← hZ] at h0 ⊢
      exact pow_padicValNat_dvd_of_le (key _ _ h0)
  have hyz : 2 ^ padicValNat 2 (fusedW pin).length
      ∣ (fusedY pin).length * (fusedZ pin).length :=
    hy.trans (dvd_mul_right _ _)
  have hmag := fracMag_eq p u r t i j
  rw [← hpin] at hmag
  rw [hmag]
  by_cases hlt : (fusedX pin).length * (fusedW pin).length
      < (fusedY pin).length * (fusedZ pin).length
  · rw [ite_eq_left hlt, tally_length]
    exact Nat.dvd_sub hyz hx
  · rw [ite_eq_right hlt, tally_length]
    exact Nat.dvd_sub hx hyz

/-- **The odd readback, discharged from least valuation.** With the selector's least-valuation
comparison in hand, the odd-normalized re-encoding reproduces the next-block entry and its
denominator is odd — no pivot and no rational data supplied at the call site. -/
theorem schurFrac_odd_normalized_of_min {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r)
    (hmin : ∀ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 →
      padicValRat 2 (stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t)))
        ≤ padicValRat 2 (stepMatrix p u r t a b)) :
    Odd ((fusedW (fusedInput p u r t i j)).length
        / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length) ∧
      fracValue ((fracSign (fusedInput p u r t i j),
          tally ((fracMag (fusedInput p u r t i j)).length
            / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length)),
          tally ((fusedW (fusedInput p u r t i j)).length
            / 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length))
        = nextEntry p u r t i j :=
  schurFrac_odd_normalized p u t hnz i j (fracMag_dvd_of_min p u t hnz i j hmin)

/-! ## 9. Axiom audit -/

#print axioms mulTally_poly
#print axioms mulTally_bounded
#print axioms subTally_poly
#print axioms xor3_poly
#print axioms schurFrac_poly
#print axioms schurFrac_bounded
#print axioms fracValue_core
#print axioms fusedW_ne_zero
#print axioms fracMag_eq
#print axioms fracValue_schurFrac
#print axioms fracValue_schurFrac_of_zero
#print axioms schurFrac_den_ne_zero
#print axioms odd_div_pow_padicValNat
#print axioms frac_div_cancel
#print axioms padicValRat_natCast_le_iff
#print axioms pow_padicValNat_dvd_of_padicValRat_le
#print axioms odd_normal_form
#print axioms fracValue_div_cancel
#print axioms schurFrac_odd_normalized
#print axioms fracMag_dvd_of_min
#print axioms schurFrac_odd_normalized_of_min

end InterchangeNativeMaskLiveFrac
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

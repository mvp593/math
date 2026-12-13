/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriDose

/-! Explicit division of the dose prefix size `before` by `2^f * stride`.

For a dose source `t : Slot p k m` and axis `a`, with the stride of
`.scratch/slim13/dose/AdaptiveNativeStrokeDose.lean` redefined here
(independently of that scratch namespace),

* `.inl b`: `stride = rest b f * middle f m G * front a f` and the
  quotient is `A = front b f`, since `width b f` gives
  `front b f * 2^f * rest b f = radix p k f`, whence
  `A * 2^f * stride = before = pre true a f m G`.
* `.inr j`: `stride = (2^f)^(m-1-j.val) * G * (2^f)^m * front a f` and
  the quotient is `A = radix p k f * (2^f)^j.val`, since, for
  `j.val < m`, `(2^f)^m = (2^f)^(m-1-j.val) * 2^f * (2^f)^j.val`, whence
  again `A * 2^f * stride = before`.

Both `A` and `stride` are positive (the latter uses `0 < G`).  All of
`p k f m G`, the axis, the slot and the index vary freely. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeDivide
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AdaptiveTape.AstraPivot AdaptiveTape.AstraPivot.Digits
open OAI.Computability.IntegerMultiplication Code

noncomputable section
variable {p k f m G : ℕ}

/-- The stride of the tapped digit inside the prefix ordinal, copied
from the slim13 dose definition (not imported from there). -/
def strideD {p k m : ℕ} (t : Slot p k m) (a : AstraPivot.Axis p k) (f G : ℕ) : ℕ :=
  match t with
  | .inl b => rest b f * middle f m G * front a f
  | .inr j => (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f

/-- The explicit quotient with `headA * 2^f * strideD = before`. -/
def headA {p k m : ℕ} (t : Slot p k m) (f : ℕ) : ℕ :=
  match t with
  | .inl b => front b f
  | .inr j => radix p k f * (2 ^ f) ^ j.val

private theorem h2f : 0 < 2 ^ f := pow_pos (by norm_num) f

private theorem hfront (a : AstraPivot.Axis p k) : 0 < front a f :=
  pow_pos h2f _

private theorem hrest (a : AstraPivot.Axis p k) : 0 < rest a f :=
  pow_pos h2f _

private theorem hradix : 0 < radix p k f := pow_pos h2f _

private theorem hmiddle (hG : 0 < G) : 0 < middle f m G :=
  Nat.mul_pos (Nat.mul_pos (pow_pos h2f m) hG) (pow_pos h2f m)

theorem exists_eq (hG : 0 < G) (t : Slot p k m) (a : AstraPivot.Axis p k) :
    ∃ A : ℕ, 0 < A ∧ 0 < strideD t a f G ∧
      A * 2 ^ f * strideD t a f G = pre true a f m G := by
  cases t with
  | inl b =>
      refine ⟨front b f, hfront b, ?_, ?_⟩
      · show 0 < rest b f * middle f m G * front a f
        exact Nat.mul_pos (Nat.mul_pos (hrest b) (hmiddle hG)) (hfront a)
      · show front b f * 2 ^ f * (rest b f * middle f m G * front a f)
          = pre true a f m G
        have hw : radix p k f = front b f * 2 ^ f * rest b f :=
          (AdaptiveTape.NativeSite.AstraTri.width b f).symm
        show front b f * 2 ^ f * (rest b f * middle f m G * front a f)
          = radix p k f * middle f m G * front a f
        rw [hw]; ring
  | inr j =>
      refine ⟨radix p k f * (2 ^ f) ^ j.val,
        Nat.mul_pos hradix (pow_pos h2f _), ?_, ?_⟩
      · show 0 < (2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f
        exact Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (pow_pos h2f _) hG) (pow_pos h2f m)) (hfront a)
      · have hj : j.val < m := j.isLt
        have hpow : (2 ^ f) ^ m = (2 ^ f) ^ (m - 1 - j.val) * 2 ^ f * (2 ^ f) ^ j.val := by
          have e := pow_add (2 ^ f) (m - 1 - j.val) (j.val + 1)
          have hm_eq : m - 1 - j.val + (j.val + 1) = m := by omega
          rw [hm_eq] at e
          have e2 : (2 ^ f) ^ (j.val + 1) = 2 ^ f * (2 ^ f) ^ j.val := pow_succ' _ _
          rw [e, e2]; ring
        show (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f
            * ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)
          = pre true a f m G
        show (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f
            * ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)
          = radix p k f * middle f m G * front a f
        show (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f
            * ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)
          = radix p k f * ((2 ^ f) ^ m * G * (2 ^ f) ^ m) * front a f
        rw [hpow]; ring

/-- The same statement packaged for an actual `Dose` record, with
`A * 2^f * stride = before`. -/
theorem dose_exists_eq {A : Type} [Codec A] (i : Dose (A := A)) (hG : 0 < i.G) :
    ∃ Aq : ℕ, 0 < Aq ∧ 0 < strideD i.source i.axis i.f i.G ∧
      Aq * 2 ^ i.f * strideD i.source i.axis i.f i.G = i.before :=
  exists_eq (p := i.p) (k := i.k) (f := i.f) (m := i.m) (G := i.G) hG i.source i.axis

#print axioms exists_eq
#print axioms dose_exists_eq

end
end AdaptiveTape.NativeSite.AstraMint.StrokeDivide
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

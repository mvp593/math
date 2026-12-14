/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part52
section Src_MarkedGramAlg

namespace Distinct67.MarkedGram
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
def qpow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => q * qpow q n
def signPow (n : Nat) : Rat :=
  if n % 2 = 0 then 1 else -1
def qdivNat (a b : Nat) : Rat :=
  (a : Rat) / (b : Rat)
def sumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n
def sumFin {n : Nat} (f : Fin n → Rat) : Rat :=
  sumRange n fun k => if h : k < n then f ⟨k, h⟩ else 0
def B_diag (a p q : Nat) (th : Rat) : Rat :=
  qdivNat (fact a * fact (p + q)) (fact (a + p + q + 2)) * qpow th (a + p + q + 2)
def B_left (a p q : Nat) (th : Rat) : Rat :=
  let den := fact (a + p + q + 2)
  let s := sumRange (q + 1) fun m =>
    qdivNat (choose q m * fact (a + q - m) * fact (p + m)) den
  s * qpow th (a + p + q + 2)
def B_right (b p q : Nat) (th : Rat) : Rat :=
  B_left b q p th
def B_A1 (a b p q : Nat) (th : Rat) : Rat :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  let s := sumRange (q + 1) fun m =>
    qdivNat (choose q m * fb * fact (q - m) * fact (a + b + q - m + 1) * fact (p + m))
            (fact (b + q - m + 1) * den)
  s * qpow th (a + b + p + q + 3)
def B_A2 (a b p q : Nat) (th : Rat) : Rat :=
  B_A1 b a q p th
def B_B1 (a b p q : Nat) (th : Rat) : Rat :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  let s := sumRange (q + 1) fun m =>
    qdivNat (choose q m * fact (a + q - m) * fb * fact (p + m)) den
  s * qpow th (a + b + p + q + 3)
def B_B2 (a b p q : Nat) (th : Rat) : Rat :=
  B_B1 b a q p th
def B_B3 (a b p q : Nat) (th : Rat) : Rat :=
  qdivNat (fact a * fact b * fact (p + q)) (fact (a + b + p + q + 3)) * qpow th (a + b + p + q + 3)
def H_terms (j : Nat) : List (Nat × Rat × Nat) :=
  [(0, (j : Rat), j - 1), (1, 1, j)]
def K_terms (l : Nat) : List (Nat × Nat × Rat × Nat) :=
  [(0, 0, (l : Rat), l - 1),
   (1, 0, 1, l),
   (0, 1, 1, l),
   (1, 1, 1 / ((l + 1 : Nat) : Rat), l + 1)]
def U_pair_contrib (c1 c2 p q remB remA remC : Nat) (th : Rat) : Rat :=
  if c1 = 0 && c2 = 0 then
    if remB = 0 && remA = 0 && remC = 0 then
      qpow th (p + q + 1) / ((p + q + 1 : Nat) : Rat)
    else 0
  else if c1 > 0 && c2 = 0 then
    if remA = 0 && remC = 0 then
      let cEB := signPow remB / (fact remB : Rat)
      let t1 := cEB * B_left (c1 - 1 + remB) p q th
      let t2 := if remB = 0 then B_diag (c1 - 1) p q th else 0
      t1 - t2
    else 0
  else if c1 = 0 && c2 > 0 then
    if remB = 0 then
      if remA = 0 && remC = 0 then
        B_right (c2 - 1) p q th - B_diag (c2 - 1) p q th
      else if remA = 0 then
        (signPow remC / (fact remC : Rat)) * B_right (c2 - 1 + remC) p q th
      else if remC = 0 then
        (signPow remA / (fact remA : Rat)) * B_right (c2 - 1 + remA) p q th
      else 0
    else 0
  else
    let cEB := signPow remB / (fact remB : Rat)
    let (cW, pw) : Rat × Nat :=
      if remA = 0 && remC = 0 then (1, 0)
      else if remA = 0 then (signPow remC / (fact remC : Rat), remC)
      else if remC = 0 then (signPow remA / (fact remA : Rat), remA)
      else (0, 0)
    let tA := if cW == 0 then 0 else
      cEB * cW * (B_A1 (c1 - 1 + remB) (c2 - 1 + pw) p q th
                + B_A2 (c1 - 1 + remB) (c2 - 1 + pw) p q th)
    let tB1 := if remA = 0 && remC = 0 then
      cEB * B_B1 (c1 - 1 + remB) (c2 - 1) p q th
    else 0
    let tB2 := if remB = 0 && !(cW == 0) then
      cW * B_B2 (c1 - 1) (c2 - 1 + pw) p q th
    else 0
    let tB3D := if remB = 0 && remA = 0 && remC = 0 then
      B_B3 (c1 - 1) (c2 - 1) p q th + B_diag (c1 + c2 - 1) p q th
    else 0
    tA - tB1 - tB2 + tB3D
def U_coeff (j1 c1 j2 c2 : Nat) (th : Rat) (iB jA kC : Nat) : Rat :=
  (H_terms j1).foldl (fun acc1 (hiB, hc, p) =>
    if hiB > iB then acc1
    else
      let remB := iB - hiB
      (K_terms j2).foldl (fun acc2 (kjA, kkC, kc, q) =>
        if kjA > jA || kkC > kC then acc2
        else acc2 + hc * kc * U_pair_contrib c1 c2 p q remB (jA - kjA) (kC - kkC) th
      ) acc1
  ) 0
def Qf_eval (j1 c1 j2 c2 : Nat) (th : Rat) : Rat :=
  let u := U_coeff j1 c1 j2 c2 th
  let v := U_coeff j2 c2 j1 c1 th
  u 0 0 0 / 12 + (u 0 0 1 + u 1 0 0) / 3 + (u 0 1 1 + v 0 1 1) / 2 + u 1 0 1
  + u 0 1 2 + v 0 1 2 + u 0 2 2 + v 0 2 2 + u 1 1 1 + v 1 1 1
  + u 1 1 2 + v 1 1 2 + u 2 1 1 + v 2 1 1
  - u 0 0 3 - u 0 1 3 - v 0 1 3 - u 1 0 3 - 2 * u 2 0 2 - u 3 0 0 - u 3 0 1
def Q_marked (j1 c1 j2 c2 : Nat) (th : Rat) : Rat :=
  (Qf_eval j1 c1 j2 c2 th + Qf_eval j2 c2 j1 c1 th) / 2
def D_FF (j1 j2 : Nat) (th : Rat) : Rat := Q_marked j1 0 j2 0 th
def D_GF (j1 c1 j2 : Nat) (th : Rat) : Rat := Q_marked j1 c1 j2 0 th
def D_GG (j1 c1 j2 c2 : Nat) (th : Rat) : Rat := Q_marked j1 c1 j2 c2 th
def D_FF_bhb (j1 j2 : Nat) (th : Rat) : Rat :=
  let m1 := qpow th j1 / 2 + qpow th (j1 + 1) / ((j1 + 1 : Nat) : Rat)
  let m2 := qpow th j2 / 2 + qpow th (j2 + 1) / ((j2 + 1 : Nat) : Rat)
  let int_df_dg := (j1 : Rat) * (j2 : Rat) * qpow th (j1 + j2 - 1) / ((j1 + j2 - 1 : Nat) : Rat)
  m1 * m2 + (qpow th (j1 + j2) + int_df_dg) / 12
def S_int : Nat := 4420149959600432328858402816000000
private theorem S_int_ne_zero : (S_int : Rat) ≠ 0 := by decide +kernel
def ScaledOK (x : Int × Bool) (r : Rat) : Prop :=
  x.2 = true → (x.1 : Rat) = (S_int : Rat) * r
def sZero : Int × Bool := (0, true)
def sAdd (x y : Int × Bool) : Int × Bool := (x.1 + y.1, x.2 && y.2)
def sSub (x y : Int × Bool) : Int × Bool := (x.1 - y.1, x.2 && y.2)
def sMulInt (c : Int) (x : Int × Bool) : Int × Bool := (c * x.1, x.2)
def sDivNat (x : Int × Bool) (d : Nat) : Int × Bool :=
  (x.1 / (d : Int), x.2 && (d != 0) && (x.1 % (d : Int) == 0))
def sOfNatDiv (a b : Nat) : Int × Bool :=
  sDivNat (((a * S_int : Nat) : Int), true) b
def sPowHalf (x : Int × Bool) (e : Nat) : Int × Bool :=
  sDivNat x (2 ^ e)
def sSumRange (n : Nat) (f : Nat → Int × Bool) : Int × Bool :=
  match n with
  | 0 => sZero
  | n + 1 => sAdd (sSumRange n f) (f n)
def sEqRat (x : Int × Bool) (q : Rat) : Bool :=
  x.2 && (x.1 * (q.den : Int) == q.num * (S_int : Int))
def sEqScaled (x y : Int × Bool) : Bool :=
  x.2 && y.2 && (x.1 == y.1)
private theorem rat_mul_left_cancel {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : c⁻¹ * (c * a) = c⁻¹ * (c * b) := congrArg (c⁻¹ * ·) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm c⁻¹ c, Rat.mul_inv_cancel c hc,
      Rat.one_mul, Rat.one_mul] at h1
  exact h1
private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rat_natCast_eq_intCast (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl
private theorem rat_natCast_ne_zero {n : Nat} (hn : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro h
  have : n = 0 := Rat.natCast_inj.mp (by simpa using h)
  exact hn this
private theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    simpa [Rat.divInt] using Rat.divInt_eq_div q.num q.den
  exact h
private theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb, Rat.mul_one]
private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem qpow_half_mul (e : Nat) : qpow (1 / 2) e * ((2 ^ e : Nat) : Rat) = 1 := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
    simp only [qpow, Nat.pow_succ]
    have h2 : (((2 ^ e * 2 : Nat) : Rat)) = ((2 ^ e : Nat) : Rat) * (2 : Rat) := by
      rw [← rat_natCast_eq_intCast (2 ^ e * 2), Int.natCast_mul, Rat.intCast_mul]; rfl
    rw [h2]
    have hhalf : ((1 : Rat) / 2) * (2 : Rat) = 1 := by decide +kernel
    calc ((1 : Rat) / 2) * qpow (1 / 2) e * (((2 ^ e : Nat) : Rat) * (2 : Rat))
        = ((1 : Rat) / 2) * (qpow (1 / 2) e * ((2 ^ e : Nat) : Rat)) * (2 : Rat) := by
          simp only [Rat.mul_assoc]
      _ = ((1 : Rat) / 2) * 1 * (2 : Rat) := by rw [ih]
      _ = ((1 : Rat) / 2) * (2 : Rat) := by rw [Rat.mul_one]
      _ = 1 := hhalf
private theorem qpow_half (e : Nat) : qpow (1 / 2) e = (1 : Rat) / ((2 ^ e : Nat) : Rat) := by
  have hne : ((2 ^ e : Nat) : Rat) ≠ 0 :=
    rat_natCast_ne_zero (Nat.ne_of_gt (Nat.pow_pos (a := 2) (n := e) (by decide)))
  have h1 : ((2 ^ e : Nat) : Rat) * qpow (1 / 2) e = ((2 ^ e : Nat) : Rat) * ((1 : Rat) / ((2 ^ e : Nat) : Rat)) := by
    rw [Rat.mul_comm, qpow_half_mul, Rat.mul_comm, rat_div_mul_cancel hne]
  exact rat_mul_left_cancel hne h1
private theorem qpow_two (e : Nat) : qpow 2 e = ((2 ^ e : Nat) : Rat) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [qpow, ih, Nat.pow_succ]
    rw [← rat_natCast_eq_intCast (2 ^ e * 2), Int.natCast_mul, Rat.intCast_mul,
        rat_natCast_eq_intCast, Rat.mul_comm]
    rfl
private theorem ScaledOK.zero : ScaledOK sZero 0 := by
  intro _; simp only [sZero, Rat.intCast_zero, Rat.mul_zero]
private theorem ScaledOK.add {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK x r₁) (hy : ScaledOK y r₂) : ScaledOK (sAdd x y) (r₁ + r₂) := by
  intro h
  simp only [sAdd, Bool.and_eq_true] at h ⊢
  rw [Rat.intCast_add, hx h.1, hy h.2, Rat.mul_add]
private theorem ScaledOK.sub {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK x r₁) (hy : ScaledOK y r₂) : ScaledOK (sSub x y) (r₁ - r₂) := by
  intro h
  simp only [sSub, Bool.and_eq_true] at h ⊢
  rw [Rat.intCast_sub, hx h.1, hy h.2, rat_mul_sub]
private theorem ScaledOK.mulInt (c : Int) {x : Int × Bool} {r : Rat}
    (hx : ScaledOK x r) : ScaledOK (sMulInt c x) ((c : Rat) * r) := by
  intro h
  simp only [sMulInt] at h ⊢
  rw [Rat.intCast_mul, hx h, ← Rat.mul_assoc, Rat.mul_comm (c : Rat) (S_int : Rat), Rat.mul_assoc]
private theorem ScaledOK.divNat {x : Int × Bool} {r : Rat} (d : Nat)
    (hx : ScaledOK x r) : ScaledOK (sDivNat x d) (r / (d : Rat)) := by
  intro h
  simp only [sDivNat, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨hx2, hd0⟩, hmod⟩ := h
  have hdvd : (d : Int) ∣ x.1 := Int.dvd_iff_emod_eq_zero.mpr hmod
  have hmul : x.1 / (d : Int) * (d : Int) = x.1 := Int.ediv_mul_cancel hdvd
  have hcast : ((x.1 / (d : Int) : Int) : Rat) * (d : Rat) = (x.1 : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hmul
    simpa only [Rat.intCast_mul, rat_natCast_eq_intCast] using this
  have hdR : (d : Rat) ≠ 0 := rat_natCast_ne_zero hd0
  have h1 : ((x.1 / (d : Int) : Int) : Rat) = (x.1 : Rat) / (d : Rat) := by
    rw [← hcast, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hdR, Rat.mul_one]
  rw [h1, hx hx2, rat_mul_div_assoc]
private theorem ScaledOK.ofNatDiv (a b : Nat) : ScaledOK (sOfNatDiv a b) (qdivNat a b) := by
  have hbase : ScaledOK (((a * S_int : Nat) : Int), true) (a : Rat) := by
    intro _
    rw [Int.natCast_mul, Rat.intCast_mul, rat_natCast_eq_intCast, rat_natCast_eq_intCast, Rat.mul_comm]
  exact ScaledOK.divNat b hbase
private theorem ScaledOK.powHalf {x : Int × Bool} {r : Rat} (e : Nat)
    (hx : ScaledOK x r) : ScaledOK (sPowHalf x e) (r * qpow (1 / 2) e) := by
  rw [qpow_half, rat_mul_div_assoc, Rat.mul_one]
  exact ScaledOK.divNat (2 ^ e) hx
private theorem ScaledOK.sumRange {n : Nat} {fs : Nat → Int × Bool} {fr : Nat → Rat}
    (h : ∀ k < n, ScaledOK (fs k) (fr k)) : ScaledOK (sSumRange n fs) (sumRange n fr) := by
  induction n with
  | zero => exact ScaledOK.zero
  | succ n ih =>
    simp only [sSumRange]
    exact ScaledOK.add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))
private theorem ScaledOK.eq_rat {x : Int × Bool} {r q : Rat}
    (hx : ScaledOK x r) (hchk : sEqRat x q = true) : r = q := by
  simp only [sEqRat, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hx2, heq⟩ := hchk
  have hcast : (x.1 : Rat) * (q.den : Rat) = (q.num : Rat) * (S_int : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) heq
    simpa only [Rat.intCast_mul, rat_natCast_eq_intCast] using this
  rw [hx hx2] at hcast
  have hqden : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_nz
  have hq : (q.num : Rat) = q * (q.den : Rat) := by
    have h1 := rat_div_mul_cancel (a := (q.num : Rat)) hqden
    rw [← rat_eq_num_div_den q] at h1
    exact h1.symm
  rw [hq] at hcast
  have h2 : (S_int : Rat) * (r * (q.den : Rat)) = (S_int : Rat) * (q * (q.den : Rat)) := by
    rw [← Rat.mul_assoc, hcast, Rat.mul_comm]
  have h3 := rat_mul_left_cancel S_int_ne_zero h2
  rw [Rat.mul_comm r, Rat.mul_comm q] at h3
  exact rat_mul_left_cancel hqden h3
private theorem ScaledOK.eq_scaled {x y : Int × Bool} {r₁ r₂ : Rat}
    (hx : ScaledOK x r₁) (hy : ScaledOK y r₂) (hchk : sEqScaled x y = true) : r₁ = r₂ := by
  simp only [sEqScaled, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hx2, hy2⟩, heq⟩ := hchk
  have h1 : (S_int : Rat) * r₁ = (S_int : Rat) * r₂ := by
    rw [← hx hx2, ← hy hy2, heq]
  exact rat_mul_left_cancel S_int_ne_zero h1
def signInt (n : Nat) : Int := if n % 2 = 0 then 1 else -1
private theorem signPow_eq_int (n : Nat) : signPow n = (signInt n : Rat) := by
  unfold signPow signInt; split <;> rfl
def B_diag_s (a p q : Nat) : Int × Bool :=
  sPowHalf (sOfNatDiv (fact a * fact (p + q)) (fact (a + p + q + 2))) (a + p + q + 2)
def B_left_s (a p q : Nat) : Int × Bool :=
  let den := fact (a + p + q + 2)
  let s := sSumRange (q + 1) fun m =>
    sOfNatDiv (choose q m * fact (a + q - m) * fact (p + m)) den
  sPowHalf s (a + p + q + 2)
def B_right_s (b p q : Nat) : Int × Bool := B_left_s b q p
def B_A1_s (a b p q : Nat) : Int × Bool :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  let s := sSumRange (q + 1) fun m =>
    sOfNatDiv (choose q m * fb * fact (q - m) * fact (a + b + q - m + 1) * fact (p + m))
              (fact (b + q - m + 1) * den)
  sPowHalf s (a + b + p + q + 3)
def B_A2_s (a b p q : Nat) : Int × Bool := B_A1_s b a q p
def B_B1_s (a b p q : Nat) : Int × Bool :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  let s := sSumRange (q + 1) fun m =>
    sOfNatDiv (choose q m * fact (a + q - m) * fb * fact (p + m)) den
  sPowHalf s (a + b + p + q + 3)
def B_B2_s (a b p q : Nat) : Int × Bool := B_B1_s b a q p
def B_B3_s (a b p q : Nat) : Int × Bool :=
  sPowHalf (sOfNatDiv (fact a * fact b * fact (p + q)) (fact (a + b + p + q + 3))) (a + b + p + q + 3)
private theorem B_diag_s_ok (a p q : Nat) : ScaledOK (B_diag_s a p q) (B_diag a p q (1 / 2)) :=
  ScaledOK.powHalf _ (ScaledOK.ofNatDiv _ _)
private theorem B_left_s_ok (a p q : Nat) : ScaledOK (B_left_s a p q) (B_left a p q (1 / 2)) :=
  ScaledOK.powHalf _ (ScaledOK.sumRange fun _ _ => ScaledOK.ofNatDiv _ _)
private theorem B_right_s_ok (b p q : Nat) : ScaledOK (B_right_s b p q) (B_right b p q (1 / 2)) :=
  B_left_s_ok b q p
private theorem B_A1_s_ok (a b p q : Nat) : ScaledOK (B_A1_s a b p q) (B_A1 a b p q (1 / 2)) :=
  ScaledOK.powHalf _ (ScaledOK.sumRange fun _ _ => ScaledOK.ofNatDiv _ _)
private theorem B_A2_s_ok (a b p q : Nat) : ScaledOK (B_A2_s a b p q) (B_A2 a b p q (1 / 2)) :=
  B_A1_s_ok b a q p
private theorem B_B1_s_ok (a b p q : Nat) : ScaledOK (B_B1_s a b p q) (B_B1 a b p q (1 / 2)) :=
  ScaledOK.powHalf _ (ScaledOK.sumRange fun _ _ => ScaledOK.ofNatDiv _ _)
private theorem B_B2_s_ok (a b p q : Nat) : ScaledOK (B_B2_s a b p q) (B_B2 a b p q (1 / 2)) :=
  B_B1_s_ok b a q p
private theorem B_B3_s_ok (a b p q : Nat) : ScaledOK (B_B3_s a b p q) (B_B3 a b p q (1 / 2)) :=
  ScaledOK.powHalf _ (ScaledOK.ofNatDiv _ _)
private theorem ScaledOK.mul_signDiv (n : Nat) {x : Int × Bool} {r : Rat}
    (hx : ScaledOK x r) :
    ScaledOK (sDivNat (sMulInt (signInt n) x) (fact n)) ((signPow n / (fact n : Rat)) * r) := by
  have heq : (signPow n / (fact n : Rat)) * r = ((signInt n : Rat) * r) / (fact n : Rat) := by
    rw [signPow_eq_int, Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((fact n : Rat)⁻¹) r, ← Rat.mul_assoc]
  rw [heq]
  exact ScaledOK.divNat (fact n) (ScaledOK.mulInt (signInt n) hx)
def U_pair_s (c1 c2 p q remB remA remC : Nat) : Int × Bool :=
  if c1 = 0 && c2 = 0 then
    if remB = 0 && remA = 0 && remC = 0 then
      sDivNat (sPowHalf ((S_int : Int), true) (p + q + 1)) (p + q + 1)
    else sZero
  else if c1 > 0 && c2 = 0 then
    if remA = 0 && remC = 0 then
      let t1 := sDivNat (sMulInt (signInt remB) (B_left_s (c1 - 1 + remB) p q)) (fact remB)
      let t2 := if remB = 0 then B_diag_s (c1 - 1) p q else sZero
      sSub t1 t2
    else sZero
  else if c1 = 0 && c2 > 0 then
    if remB = 0 then
      if remA = 0 && remC = 0 then
        sSub (B_right_s (c2 - 1) p q) (B_diag_s (c2 - 1) p q)
      else if remA = 0 then
        sDivNat (sMulInt (signInt remC) (B_right_s (c2 - 1 + remC) p q)) (fact remC)
      else if remC = 0 then
        sDivNat (sMulInt (signInt remA) (B_right_s (c2 - 1 + remA) p q)) (fact remA)
      else sZero
    else sZero
  else
    let tA :=
      if remA = 0 && remC = 0 then
        sDivNat (sMulInt (signInt remB) (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1) p q)
                                              (B_A2_s (c1 - 1 + remB) (c2 - 1) p q))) (fact remB)
      else if remA = 0 then
        sDivNat (sMulInt (signInt remB) (sDivNat (sMulInt (signInt remC)
          (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1 + remC) p q)
                (B_A2_s (c1 - 1 + remB) (c2 - 1 + remC) p q))) (fact remC))) (fact remB)
      else if remC = 0 then
        sDivNat (sMulInt (signInt remB) (sDivNat (sMulInt (signInt remA)
          (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1 + remA) p q)
                (B_A2_s (c1 - 1 + remB) (c2 - 1 + remA) p q))) (fact remA))) (fact remB)
      else sZero
    let tB1 := if remA = 0 && remC = 0 then
      sDivNat (sMulInt (signInt remB) (B_B1_s (c1 - 1 + remB) (c2 - 1) p q)) (fact remB)
    else sZero
    let tB2 :=
      if remB = 0 then
        if remA = 0 && remC = 0 then B_B2_s (c1 - 1) (c2 - 1) p q
        else if remA = 0 then sDivNat (sMulInt (signInt remC) (B_B2_s (c1 - 1) (c2 - 1 + remC) p q)) (fact remC)
        else if remC = 0 then sDivNat (sMulInt (signInt remA) (B_B2_s (c1 - 1) (c2 - 1 + remA) p q)) (fact remA)
        else sZero
      else sZero
    let tB3D := if remB = 0 && remA = 0 && remC = 0 then
      sAdd (B_B3_s (c1 - 1) (c2 - 1) p q) (B_diag_s (c1 + c2 - 1) p q)
    else sZero
    sAdd (sSub (sSub tA tB1) tB2) tB3D
private theorem signPow_div_fact_ne_zero (n : Nat) : (signPow n / (fact n : Rat) == 0) = false := by
  have hfn : ∀ k : Nat, fact k ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero k) ih
  have h1 : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero (hfn n)
  have hsp : signPow n ≠ 0 := by unfold signPow; split <;> decide
  have hne : signPow n / (fact n : Rat) ≠ 0 := by
    intro hz
    have hmul : (signPow n / (fact n : Rat)) * (fact n : Rat) = 0 := by rw [hz, Rat.zero_mul]
    rw [rat_div_mul_cancel h1] at hmul
    exact hsp hmul
  cases h : (signPow n / (fact n : Rat) == 0) with
  | false => rfl
  | true => exact False.elim (hne (beq_iff_eq.mp h))
private theorem U_pair_s_ok (c1 c2 p q remB remA remC : Nat) :
    ScaledOK (U_pair_s c1 c2 p q remB remA remC) (U_pair_contrib c1 c2 p q remB remA remC (1 / 2)) := by
  unfold U_pair_s U_pair_contrib
  split
  · split
    · have h1 : ScaledOK ((S_int : Int), true) (1 : Rat) := by
        intro _; rw [rat_natCast_eq_intCast, Rat.mul_one]
      have h2 := ScaledOK.powHalf (p + q + 1) h1
      rw [Rat.one_mul] at h2
      exact ScaledOK.divNat (p + q + 1) h2
    · exact ScaledOK.zero
  · split
    · split
      · refine ScaledOK.sub (ScaledOK.mul_signDiv remB (B_left_s_ok _ _ _)) ?_
        split
        · exact B_diag_s_ok _ _ _
        · exact ScaledOK.zero
      · exact ScaledOK.zero
    · split
      · split
        · split
          · exact ScaledOK.sub (B_right_s_ok _ _ _) (B_diag_s_ok _ _ _)
          · split
            · exact ScaledOK.mul_signDiv remC (B_right_s_ok _ _ _)
            · split
              · exact ScaledOK.mul_signDiv remA (B_right_s_ok _ _ _)
              · exact ScaledOK.zero
        · exact ScaledOK.zero
      ·
        have htA : ScaledOK
            (if remA = 0 && remC = 0 then
              sDivNat (sMulInt (signInt remB) (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1) p q)
                                                    (B_A2_s (c1 - 1 + remB) (c2 - 1) p q))) (fact remB)
            else if remA = 0 then
              sDivNat (sMulInt (signInt remB) (sDivNat (sMulInt (signInt remC)
                (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1 + remC) p q)
                      (B_A2_s (c1 - 1 + remB) (c2 - 1 + remC) p q))) (fact remC))) (fact remB)
            else if remC = 0 then
              sDivNat (sMulInt (signInt remB) (sDivNat (sMulInt (signInt remA)
                (sAdd (B_A1_s (c1 - 1 + remB) (c2 - 1 + remA) p q)
                      (B_A2_s (c1 - 1 + remB) (c2 - 1 + remA) p q))) (fact remA))) (fact remB)
            else sZero)
            (let cEB := signPow remB / (fact remB : Rat)
             let (cW, pw) : Rat × Nat :=
               if remA = 0 && remC = 0 then (1, 0)
               else if remA = 0 then (signPow remC / (fact remC : Rat), remC)
               else if remC = 0 then (signPow remA / (fact remA : Rat), remA)
               else (0, 0)
             if cW == 0 then 0 else
               cEB * cW * (B_A1 (c1 - 1 + remB) (c2 - 1 + pw) p q (1 / 2)
                         + B_A2 (c1 - 1 + remB) (c2 - 1 + pw) p q (1 / 2))) := by
          by_cases hAC : (remA = 0 && remC = 0) = true
          · simp only [hAC, ↓reduceIte, Nat.add_zero, Rat.mul_one]
            have h10 : ((1 : Rat) == 0) = false := by decide
            simp only [h10, Bool.false_eq_true, ↓reduceIte]
            exact ScaledOK.mul_signDiv remB (ScaledOK.add (B_A1_s_ok _ _ _ _) (B_A2_s_ok _ _ _ _))
          · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
            by_cases hA : remA = 0
            · simp only [hA, ↓reduceIte, signPow_div_fact_ne_zero, Bool.false_eq_true, Rat.mul_assoc]
              exact ScaledOK.mul_signDiv remB
                (ScaledOK.mul_signDiv remC (ScaledOK.add (B_A1_s_ok _ _ _ _) (B_A2_s_ok _ _ _ _)))
            · simp only [hA, ↓reduceIte]
              by_cases hC : remC = 0
              · simp only [hC, ↓reduceIte, signPow_div_fact_ne_zero, Bool.false_eq_true, Rat.mul_assoc]
                exact ScaledOK.mul_signDiv remB
                  (ScaledOK.mul_signDiv remA (ScaledOK.add (B_A1_s_ok _ _ _ _) (B_A2_s_ok _ _ _ _)))
              · simp only [hC, ↓reduceIte]
                exact ScaledOK.zero
        have htB1 : ScaledOK
            (if remA = 0 && remC = 0 then
              sDivNat (sMulInt (signInt remB) (B_B1_s (c1 - 1 + remB) (c2 - 1) p q)) (fact remB)
             else sZero)
            (if remA = 0 && remC = 0 then
              (signPow remB / (fact remB : Rat)) * B_B1 (c1 - 1 + remB) (c2 - 1) p q (1 / 2)
             else 0) := by
          split
          · exact ScaledOK.mul_signDiv remB (B_B1_s_ok _ _ _ _)
          · exact ScaledOK.zero
        have htB2 : ScaledOK
            (if remB = 0 then
              if remA = 0 && remC = 0 then B_B2_s (c1 - 1) (c2 - 1) p q
              else if remA = 0 then sDivNat (sMulInt (signInt remC) (B_B2_s (c1 - 1) (c2 - 1 + remC) p q)) (fact remC)
              else if remC = 0 then sDivNat (sMulInt (signInt remA) (B_B2_s (c1 - 1) (c2 - 1 + remA) p q)) (fact remA)
              else sZero
             else sZero)
            (let (cW, pw) : Rat × Nat :=
               if remA = 0 && remC = 0 then (1, 0)
               else if remA = 0 then (signPow remC / (fact remC : Rat), remC)
               else if remC = 0 then (signPow remA / (fact remA : Rat), remA)
               else (0, 0)
             if remB = 0 && !(cW == 0) then
               cW * B_B2 (c1 - 1) (c2 - 1 + pw) p q (1 / 2)
             else 0) := by
          by_cases hB : remB = 0
          · simp only [hB, ↓reduceIte, decide_true, Bool.true_and]
            by_cases hAC : (remA = 0 && remC = 0) = true
            · simp only [hAC, ↓reduceIte, Nat.add_zero, Rat.one_mul]
              have h10 : ((1 : Rat) == 0) = false := by decide
              simp only [h10, Bool.not_false, ↓reduceIte]
              exact B_B2_s_ok _ _ _ _
            · simp only [hAC, Bool.false_eq_true, ↓reduceIte]
              by_cases hA : remA = 0
              · simp only [hA, ↓reduceIte, signPow_div_fact_ne_zero, Bool.not_false]
                exact ScaledOK.mul_signDiv remC (B_B2_s_ok _ _ _ _)
              · simp only [hA, ↓reduceIte]
                by_cases hC : remC = 0
                · simp only [hC, ↓reduceIte, signPow_div_fact_ne_zero, Bool.not_false]
                  exact ScaledOK.mul_signDiv remA (B_B2_s_ok _ _ _ _)
                · simp only [hC, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
                  exact ScaledOK.zero
          · simp only [hB, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
            exact ScaledOK.zero
        have htB3D : ScaledOK
            (if remB = 0 && remA = 0 && remC = 0 then
              sAdd (B_B3_s (c1 - 1) (c2 - 1) p q) (B_diag_s (c1 + c2 - 1) p q)
             else sZero)
            (if remB = 0 && remA = 0 && remC = 0 then
              B_B3 (c1 - 1) (c2 - 1) p q (1 / 2) + B_diag (c1 + c2 - 1) p q (1 / 2)
             else 0) := by
          split
          · exact ScaledOK.add (B_B3_s_ok _ _ _ _) (B_diag_s_ok _ _ _)
          · exact ScaledOK.zero
        exact ScaledOK.add (ScaledOK.sub (ScaledOK.sub htA htB1) htB2) htB3D
def U_k_s (c1 c2 j2 p remB jA kC : Nat) (hc : Int) (acc : Int × Bool) : Int × Bool :=
  let a0 := sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC))
  let a1 := if 1 > jA then a0 else sAdd a0 (sMulInt hc (U_pair_s c1 c2 p j2 remB (jA - 1) kC))
  let a2 := if 1 > kC then a1 else sAdd a1 (sMulInt hc (U_pair_s c1 c2 p j2 remB jA (kC - 1)))
  if 1 > jA || 1 > kC then a2
  else sAdd a2 (sDivNat (sMulInt hc (U_pair_s c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1))) (j2 + 1))
def U_coeff_s (j1 c1 j2 c2 iB jA kC : Nat) : Int × Bool :=
  let a0 := U_k_s c1 c2 j2 (j1 - 1) iB jA kC (j1 : Int) sZero
  if 1 > iB then a0 else U_k_s c1 c2 j2 j1 (iB - 1) jA kC 1 a0
private theorem U_k_s_ok (c1 c2 j2 p remB jA kC : Nat) (hc : Int)
    {acc : Int × Bool} {racc : Rat} (hacc : ScaledOK acc racc) :
    ScaledOK (U_k_s c1 c2 j2 p remB jA kC hc acc)
      ((K_terms j2).foldl (fun acc2 (kjA, kkC, kc, q) =>
        if kjA > jA || kkC > kC then acc2
        else acc2 + (hc : Rat) * kc * U_pair_contrib c1 c2 p q remB (jA - kjA) (kC - kkC) (1 / 2)) racc) := by
  unfold U_k_s K_terms
  simp only [List.foldl, Nat.not_lt_zero, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Bool.or_false]
  have h0 : ScaledOK (sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC)))
      (racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)) := by
    have hmul := ScaledOK.mulInt (hc * (j2 : Int)) (U_pair_s_ok c1 c2 p (j2 - 1) remB jA kC)
    rw [Rat.intCast_mul, rat_natCast_eq_intCast] at hmul
    exact ScaledOK.add hacc hmul
  have h1 : ScaledOK
      (if 1 > jA then sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC))
       else sAdd (sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC)))
                 (sMulInt hc (U_pair_s c1 c2 p j2 remB (jA - 1) kC)))
      (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
       else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
            + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC (1 / 2)) := by
    by_cases hja : 1 > jA
    · simp only [hja, decide_true, ↓reduceIte]; exact h0
    · simp only [hja, decide_false, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
      exact ScaledOK.add h0 (ScaledOK.mulInt hc (U_pair_s_ok c1 c2 p j2 remB (jA - 1) kC))
  have h2 : ScaledOK
      (if 1 > kC then
        (if 1 > jA then sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC))
         else sAdd (sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC)))
                   (sMulInt hc (U_pair_s c1 c2 p j2 remB (jA - 1) kC)))
       else
        sAdd (if 1 > jA then sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC))
              else sAdd (sAdd acc (sMulInt (hc * (j2 : Int)) (U_pair_s c1 c2 p (j2 - 1) remB jA kC)))
                        (sMulInt hc (U_pair_s c1 c2 p j2 remB (jA - 1) kC)))
             (sMulInt hc (U_pair_s c1 c2 p j2 remB jA (kC - 1))))
      (if decide (1 > kC) = true then
        (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
         else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
              + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC (1 / 2))
       else
        (if decide (1 > jA) = true then racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
         else racc + (hc : Rat) * (j2 : Rat) * U_pair_contrib c1 c2 p (j2 - 1) remB jA kC (1 / 2)
              + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB (jA - 1) kC (1 / 2))
        + (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) (1 / 2)) := by
    by_cases hkc : 1 > kC
    · simp only [hkc, decide_true, ↓reduceIte]; exact h1
    · simp only [hkc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmul1 : (hc : Rat) * 1 * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) (1 / 2) =
          (hc : Rat) * U_pair_contrib c1 c2 p j2 remB jA (kC - 1) (1 / 2) := by rw [Rat.mul_one]
      rw [hmul1]
      exact ScaledOK.add h1 (ScaledOK.mulInt hc (U_pair_s_ok c1 c2 p j2 remB jA (kC - 1)))
  by_cases h3 : (1 > jA || 1 > kC) = true
  · simp only [h3, ↓reduceIte]; exact h2
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
    have hdiv := ScaledOK.divNat (j2 + 1) (ScaledOK.mulInt hc (U_pair_s_ok c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1)))
    have heq : (hc : Rat) * (1 / ((j2 + 1 : Nat) : Rat)) *
          U_pair_contrib c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1) (1 / 2)
        = (hc : Rat) * U_pair_contrib c1 c2 p (j2 + 1) remB (jA - 1) (kC - 1) (1 / 2) / ((j2 + 1 : Nat) : Rat) := by
      rw [Rat.div_def (1 : Rat), Rat.one_mul, Rat.mul_assoc,
          Rat.mul_comm (((j2 + 1 : Nat) : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def]
    rw [heq]
    exact ScaledOK.add h2 hdiv
private theorem U_coeff_s_ok (j1 c1 j2 c2 iB jA kC : Nat) :
    ScaledOK (U_coeff_s j1 c1 j2 c2 iB jA kC) (U_coeff j1 c1 j2 c2 (1 / 2) iB jA kC) := by
  unfold U_coeff_s U_coeff H_terms
  simp only [List.foldl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  have h0 := U_k_s_ok c1 c2 j2 (j1 - 1) iB jA kC (j1 : Int) ScaledOK.zero
  rw [rat_natCast_eq_intCast] at h0
  split
  · exact h0
  · have h1 := U_k_s_ok c1 c2 j2 j1 (iB - 1) jA kC 1 h0
    exact h1
def Qf_eval_s (j1 c1 j2 c2 : Nat) : Int × Bool :=
  let u := U_coeff_s j1 c1 j2 c2
  let v := U_coeff_s j2 c2 j1 c1
  let s1 := sAdd (sDivNat (u 0 0 0) 12) (sDivNat (sAdd (u 0 0 1) (u 1 0 0)) 3)
  let s2 := sAdd (sAdd s1 (sDivNat (sAdd (u 0 1 1) (v 0 1 1)) 2)) (u 1 0 1)
  let s3 := sAdd (sAdd (sAdd (sAdd s2 (u 0 1 2)) (v 0 1 2)) (u 0 2 2)) (v 0 2 2)
  let s4 := sAdd (sAdd (sAdd (sAdd (sAdd (sAdd s3 (u 1 1 1)) (v 1 1 1)) (u 1 1 2)) (v 1 1 2)) (u 2 1 1)) (v 2 1 1)
  sSub (sSub (sSub (sSub (sSub (sSub (sSub s4 (u 0 0 3)) (u 0 1 3)) (v 0 1 3)) (u 1 0 3))
    (sMulInt 2 (u 2 0 2))) (u 3 0 0)) (u 3 0 1)
private theorem Qf_eval_s_ok (j1 c1 j2 c2 : Nat) :
    ScaledOK (Qf_eval_s j1 c1 j2 c2) (Qf_eval j1 c1 j2 c2 (1 / 2)) := by
  unfold Qf_eval_s Qf_eval
  have hu := fun a b c => U_coeff_s_ok j1 c1 j2 c2 a b c
  have hv := fun a b c => U_coeff_s_ok j2 c2 j1 c1 a b c
  exact ScaledOK.sub (ScaledOK.sub (ScaledOK.sub (ScaledOK.sub (ScaledOK.sub (ScaledOK.sub (ScaledOK.sub
    (ScaledOK.add (ScaledOK.add (ScaledOK.add (ScaledOK.add (ScaledOK.add (ScaledOK.add
      (ScaledOK.add (ScaledOK.add (ScaledOK.add (ScaledOK.add
        (ScaledOK.add (ScaledOK.add
          (ScaledOK.add (ScaledOK.divNat 12 (hu 0 0 0)) (ScaledOK.divNat 3 (ScaledOK.add (hu 0 0 1) (hu 1 0 0))))
          (ScaledOK.divNat 2 (ScaledOK.add (hu 0 1 1) (hv 0 1 1))))
          (hu 1 0 1))
        (hu 0 1 2)) (hv 0 1 2)) (hu 0 2 2)) (hv 0 2 2))
      (hu 1 1 1)) (hv 1 1 1)) (hu 1 1 2)) (hv 1 1 2)) (hu 2 1 1)) (hv 2 1 1))
    (hu 0 0 3)) (hu 0 1 3)) (hv 0 1 3)) (hu 1 0 3))
    (ScaledOK.mulInt 2 (hu 2 0 2))) (hu 3 0 0)) (hu 3 0 1)
def Q_marked_s (j1 c1 j2 c2 : Nat) : Int × Bool :=
  sDivNat (sAdd (Qf_eval_s j1 c1 j2 c2) (Qf_eval_s j2 c2 j1 c1)) 2
private theorem Q_marked_s_ok (j1 c1 j2 c2 : Nat) :
    ScaledOK (Q_marked_s j1 c1 j2 c2) (Q_marked j1 c1 j2 c2 (1 / 2)) :=
  ScaledOK.divNat 2 (ScaledOK.add (Qf_eval_s_ok j1 c1 j2 c2) (Qf_eval_s_ok j2 c2 j1 c1))
def markedSpecs : List (Nat × Nat) :=
  [(1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)]
def basis9 : List (Nat × Nat) :=
  [(1, 0), (2, 0), (3, 0)] ++ markedSpecs
def basis12 : List (Nat × Nat) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] ++ markedSpecs
def G12_ref_tbl : Array (Array Rat) := #[
  #[(13 : Rat) / 64, (3 : Rat) / 32, (23 : Rat) / 512, (7 : Rat) / 320, (11 : Rat) / 1024, (19 : Rat) / 3584, (-31 : Rat) / 15360, (-53 : Rat) / 86016, (-173 : Rat) / 430080, (-11 : Rat) / 107520, (-23 : Rat) / 229376, (-451 : Rat) / 20643840],
  #[(3 : Rat) / 32, (3 : Rat) / 64, (3 : Rat) / 128, (3 : Rat) / 256, (3 : Rat) / 512, (3 : Rat) / 1024, (-1 : Rat) / 4096, (-17 : Rat) / 143360, (-3 : Rat) / 71680, (-1 : Rat) / 57344, (-3 : Rat) / 327680, (-23 : Rat) / 6881280],
  #[(23 : Rat) / 512, (3 : Rat) / 128, (743 : Rat) / 61440, (19 : Rat) / 3072, (541 : Rat) / 172032, (137 : Rat) / 86016, (1 : Rat) / 43008, (-151 : Rat) / 4423680, (949 : Rat) / 30965760, (1 : Rat) / 3096576, (2573 : Rat) / 206438400, (1181 : Rat) / 1089994752],
  #[(7 : Rat) / 320, (3 : Rat) / 256, (19 : Rat) / 3072, (577 : Rat) / 179200, (17 : Rat) / 10240, (1097 : Rat) / 1290240, (3371 : Rat) / 77414400, (-187 : Rat) / 12902400, (611 : Rat) / 19353600, (11 : Rat) / 4423680, (57293 : Rat) / 4541644800, (2821 : Rat) / 1946419200],
  #[(11 : Rat) / 1024, (3 : Rat) / 512, (541 : Rat) / 172032, (17 : Rat) / 10240, (383 : Rat) / 442368, (11 : Rat) / 24576, (113 : Rat) / 3870720, (-1739 : Rat) / 227082240, (43069 : Rat) / 2043740160, (269 : Rat) / 145981440, (15769 : Rat) / 1816657920, (28999 : Rat) / 28339863552],
  #[(19 : Rat) / 3584, (3 : Rat) / 1024, (137 : Rat) / 86016, (1097 : Rat) / 1290240, (11 : Rat) / 24576, (6179 : Rat) / 26492928, (11101 : Rat) / 681246720, (-2951 : Rat) / 681246720, (1399 : Rat) / 113541120, (10229 : Rat) / 9537454080, (576817 : Rat) / 110210580480, (606611 : Rat) / 991895224320],
  #[(-31 : Rat) / 15360, (-1 : Rat) / 4096, (1 : Rat) / 43008, (3371 : Rat) / 77414400, (113 : Rat) / 3870720, (11101 : Rat) / 681246720, (9323 : Rat) / 46448640, (1001 : Rat) / 16588800, (15863 : Rat) / 464486400, (9301 : Rat) / 1021870080, (9629 : Rat) / 1362493440, (20077 : Rat) / 11678515200],
  #[(-53 : Rat) / 86016, (-17 : Rat) / 143360, (-151 : Rat) / 4423680, (-187 : Rat) / 12902400, (-1739 : Rat) / 227082240, (-2951 : Rat) / 681246720, (1001 : Rat) / 16588800, (529 : Rat) / 25804800, (41869 : Rat) / 5109350400, (13241 : Rat) / 5109350400, (1721 : Rat) / 1362493440, (855167 : Rat) / 2125489766400],
  #[(-173 : Rat) / 430080, (-3 : Rat) / 71680, (949 : Rat) / 30965760, (611 : Rat) / 19353600, (43069 : Rat) / 2043740160, (1399 : Rat) / 113541120, (15863 : Rat) / 464486400, (41869 : Rat) / 5109350400, (25273 : Rat) / 2554675200, (135413 : Rat) / 61312204800, (179 : Rat) / 63866880, (151783 : Rat) / 265686220800],
  #[(-11 : Rat) / 107520, (-1 : Rat) / 57344, (1 : Rat) / 3096576, (11 : Rat) / 4423680, (269 : Rat) / 145981440, (10229 : Rat) / 9537454080, (9301 : Rat) / 1021870080, (13241 : Rat) / 5109350400, (135413 : Rat) / 61312204800, (989 : Rat) / 1703116800, (8999 : Rat) / 16868966400, (3871289 : Rat) / 29756856729600],
  #[(-23 : Rat) / 229376, (-3 : Rat) / 327680, (2573 : Rat) / 206438400, (57293 : Rat) / 4541644800, (15769 : Rat) / 1816657920, (576817 : Rat) / 110210580480, (9629 : Rat) / 1362493440, (1721 : Rat) / 1362493440, (179 : Rat) / 63866880, (8999 : Rat) / 16868966400, (338909 : Rat) / 354248294400, (67987 : Rat) / 396758089728],
  #[(-451 : Rat) / 20643840, (-23 : Rat) / 6881280, (1181 : Rat) / 1089994752, (2821 : Rat) / 1946419200, (28999 : Rat) / 28339863552, (606611 : Rat) / 991895224320, (20077 : Rat) / 11678515200, (855167 : Rat) / 2125489766400, (151783 : Rat) / 265686220800, (3871289 : Rat) / 29756856729600, (67987 : Rat) / 396758089728, (5407343 : Rat) / 148784283648000],
]
def G12_ref (i j : Fin 12) : Rat := (G12_ref_tbl[i.val]!)[j.val]!
private theorem G12_ref_symm : ∀ a b : Fin 12, G12_ref a b = G12_ref b a := by decide +kernel
private theorem Qf_eq_G12_ref_chk_std :
    ∀ a b : Fin 12, a.val < 6 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by
  decide +kernel
private theorem Qf_eq_G12_ref_chk_6 :
    ∀ a b : Fin 12, a.val = 6 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
private theorem Qf_eq_G12_ref_chk_7 :
    ∀ a b : Fin 12, a.val = 7 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
private theorem Qf_eq_G12_ref_chk_8 :
    ∀ a b : Fin 12, a.val = 8 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
private theorem Qf_eq_G12_ref_chk_9 :
    ∀ a b : Fin 12, a.val = 9 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
private theorem Qf_eq_G12_ref_chk_10 :
    ∀ a b : Fin 12, a.val = 10 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
private theorem Qf_eq_G12_ref_chk_11 :
    ∀ a b : Fin 12, a.val = 11 →
      sEqRat (Qf_eval_s (basis12[a.val]!).1 (basis12[a.val]!).2
                        (basis12[b.val]!).1 (basis12[b.val]!).2) (G12_ref a b) = true := by decide +kernel
theorem Qf_eq_G12_ref (a b : Fin 12) :
    Qf_eval (basis12[a.val]!).1 (basis12[a.val]!).2
            (basis12[b.val]!).1 (basis12[b.val]!).2 (1 / 2) = G12_ref a b := by
  refine ScaledOK.eq_rat (Qf_eval_s_ok _ _ _ _) ?_
  by_cases h0 : a.val < 6
  · exact Qf_eq_G12_ref_chk_std a b h0
  · by_cases h6 : a.val = 6
    · exact Qf_eq_G12_ref_chk_6 a b h6
    · by_cases h7 : a.val = 7
      · exact Qf_eq_G12_ref_chk_7 a b h7
      · by_cases h8 : a.val = 8
        · exact Qf_eq_G12_ref_chk_8 a b h8
        · by_cases h9 : a.val = 9
          · exact Qf_eq_G12_ref_chk_9 a b h9
          · by_cases h10 : a.val = 10
            · exact Qf_eq_G12_ref_chk_10 a b h10
            · exact Qf_eq_G12_ref_chk_11 a b (by omega)
theorem Qf_symmetric_basis12 (a b : Fin 12) :
    let (j1, c1) := basis12[a.val]!
    let (j2, c2) := basis12[b.val]!
    Qf_eval j1 c1 j2 c2 (1 / 2) = Qf_eval j2 c2 j1 c1 (1 / 2) := by
  show Qf_eval (basis12[a.val]!).1 (basis12[a.val]!).2 (basis12[b.val]!).1 (basis12[b.val]!).2 (1 / 2) =
       Qf_eval (basis12[b.val]!).1 (basis12[b.val]!).2 (basis12[a.val]!).1 (basis12[a.val]!).2 (1 / 2)
  rw [Qf_eq_G12_ref a b, Qf_eq_G12_ref b a, G12_ref_symm a b]
private theorem rat_add_self_div_two (r : Rat) : (r + r) / 2 = r := by
  have h2 : (1 : Rat) + 1 = 2 := by decide +kernel
  have hne : (2 : Rat) ≠ 0 := by decide +kernel
  calc (r + r) / 2 = (r * 1 + r * 1) / 2 := by rw [Rat.mul_one]
    _ = (r * (1 + 1)) / 2 := by rw [← Rat.mul_add]
    _ = (r * 2) / 2 := by rw [h2]
    _ = r := by rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 hne, Rat.mul_one]
theorem Q_marked_basis12_eq (a b : Fin 12) :
    Q_marked (basis12[a.val]!).1 (basis12[a.val]!).2
             (basis12[b.val]!).1 (basis12[b.val]!).2 (1 / 2) = G12_ref a b := by
  unfold Q_marked
  rw [Qf_eq_G12_ref a b, Qf_eq_G12_ref b a, G12_ref_symm b a, rat_add_self_div_two]
private theorem G12_ref_eq_bhb_chk :
    ∀ i l : Fin 6,
      G12_ref ⟨i.val, by omega⟩ ⟨l.val, by omega⟩ = D_FF_bhb (i.val + 1) (l.val + 1) (1 / 2) := by
  decide +kernel
private theorem basis12_std_eq : ∀ i : Fin 6, basis12[i.val]! = (i.val + 1, 0) := by intro i; fin_cases i <;> rfl
private theorem basis12_mk_eq : ∀ a : Fin 6, basis12[a.val + 6]! = markedSpecs[a.val]! := by intro a; fin_cases a <;> rfl
theorem D_FF_eq_bhb_half :
    ∀ j1 ∈ [1, 2, 3, 4, 5, 6], ∀ j2 ∈ [1, 2, 3, 4, 5, 6],
      D_FF j1 j2 (1 / 2) = D_FF_bhb j1 j2 (1 / 2) := by
  intro j1 hj1 j2 hj2
  have h1 : 1 ≤ j1 ∧ j1 ≤ 6 := by simp at hj1; omega
  have h2 : 1 ≤ j2 ∧ j2 ≤ 6 := by simp at hj2; omega
  let a : Fin 6 := ⟨j1 - 1, by omega⟩
  let b : Fin 6 := ⟨j2 - 1, by omega⟩
  have ha_v : a.val + 1 = j1 := by dsimp [a]; omega
  have hb_v : b.val + 1 = j2 := by dsimp [b]; omega
  have hq := Q_marked_basis12_eq ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  rw [basis12_std_eq a, basis12_std_eq b, ha_v, hb_v] at hq
  have hbhb := G12_ref_eq_bhb_chk a b
  rw [ha_v, hb_v] at hbhb
  exact hq.trans hbhb
theorem D_FF_eq_bhb_off_half :
    ∀ th ∈ [(2 : Rat) / 5, (1 : Rat) / 3],
      ∀ j1 ∈ [1, 2, 3], ∀ j2 ∈ [1, 2, 3],
        D_FF j1 j2 th = D_FF_bhb j1 j2 th := by
  decide +kernel
def distinct67_DDN : List (List Int) :=
  [[18918900, 17463600, 16735950, 16299360, 16008300, 15800400],
   [17463600, 17463600, 17463600, 17463600, 17463600, 17463600],
   [16735950, 17463600, 18021465, 18433800, 18745650, 18988200],
   [16299360, 17463600, 18433800, 19193328, 19792080, 20272560],
   [16008300, 17463600, 18745650, 19792080, 20643700, 21344400],
   [15800400, 17463600, 18988200, 20272560, 21344400, 22244400]]
private theorem G12_ref_eq_DDN_chk :
    ∀ i l : Fin 6,
      qpow 2 (i.val + 1 + (l.val + 1)) * G12_ref ⟨i.val, by omega⟩ ⟨l.val, by omega⟩ =
        (((distinct67_DDN[i.val]!)[l.val]! : Int) : Rat) / 23284800 := by
  decide +kernel
theorem D_FF_matches_Distinct67_DDN :
    ∀ i : Fin 6, ∀ l : Fin 6,
      qpow 2 (i.val + 1 + (l.val + 1)) * D_FF (i.val + 1) (l.val + 1) (1 / 2) =
        (((distinct67_DDN[i.val]!)[l.val]! : Int) : Rat) / 23284800 := by
  intro i l
  have hq := Q_marked_basis12_eq ⟨i.val, by omega⟩ ⟨l.val, by omega⟩
  rw [basis12_std_eq i, basis12_std_eq l] at hq
  show qpow 2 (i.val + 1 + (l.val + 1)) * Q_marked (i.val + 1) 0 (l.val + 1) 0 (1 / 2) = _
  rw [hq]
  exact G12_ref_eq_DDN_chk i l
def feng_GF_ref : List (List Rat) :=
  [
    [-31/15360, -1/4096, 1/43008, 3371/77414400, 113/3870720, 11101/681246720],
    [-53/86016, -17/143360, -151/4423680, -187/12902400, -1739/227082240, -2951/681246720],
    [-173/430080, -3/71680, 949/30965760, 611/19353600, 43069/2043740160, 1399/113541120],
    [-11/107520, -1/57344, 1/3096576, 11/4423680, 269/145981440, 10229/9537454080],
    [-23/229376, -3/327680, 2573/206438400, 57293/4541644800, 15769/1816657920, 576817/110210580480],
    [-451/20643840, -23/6881280, 1181/1089994752, 2821/1946419200, 28999/28339863552, 606611/991895224320] ]
def feng_GG_ref : List (List Rat) :=
  [ [9323/46448640, 1001/16588800, 15863/464486400, 9301/1021870080, 9629/1362493440, 20077/11678515200],
    [1001/16588800, 529/25804800, 41869/5109350400, 13241/5109350400, 1721/1362493440, 855167/2125489766400],
    [15863/464486400, 41869/5109350400, 25273/2554675200, 135413/61312204800, 179/63866880, 151783/265686220800],
    [9301/1021870080, 13241/5109350400, 135413/61312204800, 989/1703116800, 8999/16868966400, 3871289/29756856729600],
    [9629/1362493440, 1721/1362493440, 179/63866880, 8999/16868966400, 338909/354248294400, 67987/396758089728],
    [20077/11678515200, 855167/2125489766400, 151783/265686220800, 3871289/29756856729600, 67987/396758089728, 5407343/148784283648000] ]
private theorem G12_ref_eq_GF_chk :
    ∀ a jf : Fin 6, G12_ref ⟨a.val + 6, by omega⟩ ⟨jf.val, by omega⟩ = (feng_GF_ref[a.val]!)[jf.val]! := by
  decide +kernel
theorem D_GF_matches_feng_cache :
    ∀ a : Fin 6, ∀ jf : Fin 6,
      let (j, c) := markedSpecs[a.val]!
      D_GF j c (jf.val + 1) (1 / 2) = (feng_GF_ref[a.val]!)[jf.val]! := by
  intro a jf
  have hq := Q_marked_basis12_eq ⟨a.val + 6, by omega⟩ ⟨jf.val, by omega⟩
  rw [basis12_mk_eq a, basis12_std_eq jf] at hq
  exact hq.trans (G12_ref_eq_GF_chk a jf)
private theorem G12_ref_eq_GG_chk :
    ∀ a b : Fin 6, G12_ref ⟨a.val + 6, by omega⟩ ⟨b.val + 6, by omega⟩ = (feng_GG_ref[a.val]!)[b.val]! := by
  decide +kernel
theorem D_GG_matches_feng_cache :
    ∀ a : Fin 6, ∀ b : Fin 6,
      let (j1, c1) := markedSpecs[a.val]!
      let (j2, c2) := markedSpecs[b.val]!
      D_GG j1 c1 j2 c2 (1 / 2) = (feng_GG_ref[a.val]!)[b.val]! := by
  intro a b
  have hq := Q_marked_basis12_eq ⟨a.val + 6, by omega⟩ ⟨b.val + 6, by omega⟩
  rw [basis12_mk_eq a, basis12_mk_eq b] at hq
  exact hq.trans (G12_ref_eq_GG_chk a b)
def idx9To12 (i : Fin 9) : Fin 12 :=
  if h : i.val < 3 then ⟨i.val, by omega⟩ else ⟨i.val + 3, by omega⟩
private theorem basis9_eq_basis12 : ∀ i : Fin 9, basis9[i.val]! = basis12[(idx9To12 i).val]! := by
  intro i; fin_cases i <;> rfl
private theorem c1_id_chk_1 : ∀ b : Fin 9,
    sEqRat (Q_marked_s 1 1 (basis9[b.val]!).1 (basis9[b.val]!).2)
      (-(1 / 2 : Rat) * G12_ref ⟨0, by omega⟩ (idx9To12 b) + G12_ref ⟨1, by omega⟩ (idx9To12 b)) = true := by
  decide +kernel
private theorem c1_id_chk_2 : ∀ b : Fin 9,
    sEqRat (Q_marked_s 2 1 (basis9[b.val]!).1 (basis9[b.val]!).2)
      (-(1 / 2 : Rat) * G12_ref ⟨1, by omega⟩ (idx9To12 b) + G12_ref ⟨2, by omega⟩ (idx9To12 b)) = true := by
  decide +kernel
private theorem c1_id_chk_3 : ∀ b : Fin 9,
    sEqRat (Q_marked_s 3 1 (basis9[b.val]!).1 (basis9[b.val]!).2)
      (-(1 / 2 : Rat) * G12_ref ⟨2, by omega⟩ (idx9To12 b) + G12_ref ⟨3, by omega⟩ (idx9To12 b)) = true := by
  decide +kernel
theorem c1_identity_basis9 :
    ∀ j ∈ [1, 2, 3], ∀ b : Fin 9,
      let (j2, c2) := basis9[b.val]!
      Q_marked j 1 j2 c2 (1 / 2) =
        -(1 / 2) * Q_marked j 0 j2 c2 (1 / 2) + Q_marked (j + 1) 0 j2 c2 (1 / 2) := by
  intro j hj b
  have hjr : j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj; exact hj
  have step : ∀ jf : Fin 3,
      sEqRat (Q_marked_s (jf.val + 1) 1 (basis9[b.val]!).1 (basis9[b.val]!).2)
        (-(1 / 2 : Rat) * G12_ref ⟨jf.val, by omega⟩ (idx9To12 b)
         + G12_ref ⟨jf.val + 1, by omega⟩ (idx9To12 b)) = true →
      Q_marked (jf.val + 1) 1 (basis9[b.val]!).1 (basis9[b.val]!).2 (1 / 2) =
        -(1 / 2) * Q_marked (jf.val + 1) 0 (basis9[b.val]!).1 (basis9[b.val]!).2 (1 / 2) +
        Q_marked (jf.val + 2) 0 (basis9[b.val]!).1 (basis9[b.val]!).2 (1 / 2) := by
    intro jf hchk
    have hq1 := Q_marked_basis12_eq ⟨jf.val, by omega⟩ (idx9To12 b)
    have hq2 := Q_marked_basis12_eq ⟨jf.val + 1, by omega⟩ (idx9To12 b)
    rw [← basis9_eq_basis12 b, basis12_std_eq ⟨jf.val, by omega⟩] at hq1
    rw [← basis9_eq_basis12 b, basis12_std_eq ⟨jf.val + 1, by omega⟩] at hq2
    have hlhs := ScaledOK.eq_rat (Q_marked_s_ok (jf.val + 1) 1 (basis9[b.val]!).1 (basis9[b.val]!).2) hchk
    rw [← hq1, ← hq2] at hlhs
    exact hlhs
  rcases hjr with rfl | rfl | rfl
  · exact step ⟨0, by omega⟩ (c1_id_chk_1 b)
  · exact step ⟨1, by omega⟩ (c1_id_chk_2 b)
  · exact step ⟨2, by omega⟩ (c1_id_chk_3 b)
def quadForm {n : Nat} (G : Fin n → Fin n → Rat) (x : Fin n → Rat) : Rat :=
  sumFin fun i => sumFin fun j => x i * G i j * x j
def ldltCompute (n : Nat) (G : Fin n → Fin n → Rat) : Array (Array Rat) × Array Rat :=
  Id.run do
    let mut L : Array (Array Rat) := Array.replicate n (Array.replicate n 0)
    let mut d : Array Rat := Array.replicate n 0
    for i in [0:n] do
      if hi : i < n then
        let mut s : Rat := 0
        for k in [0:i] do
          let lik := (L[i]!)[k]!
          s := s + lik * lik * d[k]!
        let di := G ⟨i, hi⟩ ⟨i, hi⟩ - s
        d := d.set! i di
        L := L.set! i ((L[i]!).set! i 1)
        for j in [i + 1:n] do
          if hj : j < n then
            let mut s2 : Rat := 0
            for k in [0:i] do
              s2 := s2 + (L[j]!)[k]! * (L[i]!)[k]! * d[k]!
            let lji := (G ⟨j, hj⟩ ⟨i, hi⟩ - s2) / di
            L := L.set! j ((L[j]!).set! i lji)
    return (L, d)
private theorem rat_le_of_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : 0 + b ≤ a + b := (Rat.add_le_add_right (c := b)).mpr ha
  rw [Rat.zero_add] at h1
  exact Rat.le_trans hb h1
private theorem rat_add_pos_of_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b ≤ a + b := (Rat.add_le_add_right (c := b)).mpr ha
  rw [Rat.zero_add] at h1
  exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hb) h1, by
    intro h0
    have hle : b ≤ 0 := by
      rw [← h0] at h1
      exact h1
    have hlt := (Rat.lt_iff_le_and_ne).mp hb
    have heq : b = 0 := Rat.le_antisymm hle hlt.1
    exact hlt.2 heq.symm⟩
private theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [Rat.add_comm]
  exact rat_add_pos_of_nonneg_of_pos hb ha
private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := (Rat.add_le_add_right (c := -a)).mpr h
      rw [Rat.add_neg_cancel, Rat.zero_add] at this
      exact this
    have := Rat.mul_nonneg hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
private theorem rat_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_pos ((Rat.lt_iff_le_and_ne).mpr ⟨h, ha.symm⟩) ((Rat.lt_iff_le_and_ne).mpr ⟨h, ha.symm⟩)
  · have hlt : a < 0 := (Rat.lt_iff_le_and_ne).mpr ⟨h, ha⟩
    have hn : 0 < -a := by
      have := Rat.neg_lt_neg hlt
      simpa using this
    have := Rat.mul_pos hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
private theorem sumRange_add (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp only [sumRange, Rat.add_zero]
  | succ n ih =>
    simp only [sumRange, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (sumRange n g), Rat.add_comm (sumRange n g),
        Rat.add_assoc, ← Rat.add_assoc]
private theorem sumRange_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange, Rat.mul_zero]
  | succ n ih => simp only [sumRange, ih, Rat.mul_add]
private theorem sumRange_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange, Rat.zero_mul]
  | succ n ih => simp only [sumRange, ih, Rat.add_mul]
private theorem sumRange_comm (m n : Nat) (f : Nat → Nat → Rat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ n ih =>
      show (0 : Rat) = sumRange n (fun _ => 0) + 0
      rw [← ih, Rat.add_zero]
  | succ m ih =>
    simp only [sumRange, ih, sumRange_add]
private theorem sumRange_congr {n : Nat} {f g : Nat → Rat} (h : ∀ k < n, f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih, Rat.add_zero]
private theorem sumRange_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ k < n, 0 ≤ f k) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [sumRange]
    exact rat_le_of_add_nonneg (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))
private theorem sumRange_pos_of_mem {n : Nat} {f : Nat → Rat}
    (h0 : ∀ k < n, 0 ≤ f k) {i : Nat} (hi : i < n) (hpos : 0 < f i) :
    0 < sumRange n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases h : i = n
    · subst h
      exact rat_add_pos_of_nonneg_of_pos (sumRange_nonneg fun k hk => h0 k (Nat.lt_succ_of_lt hk)) hpos
    · have hi' : i < n := by omega
      exact rat_add_pos_of_pos_of_nonneg
        (ih (fun k hk => h0 k (Nat.lt_succ_of_lt hk)) hi')
        (h0 n (Nat.lt_succ_self n))
private theorem sumRange_single {n : Nat} {f : Nat → Rat} {i : Nat} (hi : i < n)
    (h0 : ∀ k < n, k ≠ i → f k = 0) : sumRange n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases h : i = n
    · subst h
      have hz : sumRange i f = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun k hk => h0 k (Nat.lt_succ_of_lt hk) (by omega))]
        exact sumRange_zero i
      rw [hz, Rat.zero_add]
    · have hi' : i < n := by omega
      rw [ih hi' (fun k hk hne => h0 k (Nat.lt_succ_of_lt hk) hne),
          h0 n (Nat.lt_succ_self n) (by omega), Rat.add_zero]
private theorem sumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumRange_congr fun k hk => by simp [hk, h]
private theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  rw [← sumRange_mul_left]
  exact sumRange_congr fun k hk => by simp [hk]
private theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  unfold sumFin
  rw [← sumRange_mul_right]
  exact sumRange_congr fun k hk => by simp [hk]
private theorem sumFin_comm {n : Nat} (f : Fin n → Fin n → Rat) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  have hL : (sumRange n fun i =>
        if hi : i < n then sumRange n fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) =
      sumRange n fun i => sumRange n fun j =>
        if hi : i < n then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 :=
    sumRange_congr fun i hi => by simp only [hi, dite_true]
  have hR : (sumRange n fun j =>
        if hj : j < n then sumRange n fun i => if hi : i < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) =
      sumRange n fun j => sumRange n fun i =>
        if hi : i < n then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
    refine sumRange_congr fun j hj => ?_
    simp only [hj, dite_true]
  rw [hL, hR, sumRange_comm]
theorem unit_lower_transpose_injective {n : Nat} (L : Fin n → Fin n → Rat)
    (hL0 : ∀ i j : Fin n, i.val < j.val → L i j = 0)
    (hL1 : ∀ i : Fin n, L i i = 1)
    (x : Fin n → Rat)
    (hx : ∀ k : Fin n, sumFin (fun i => L i k * x i) = 0) :
    ∀ i : Fin n, x i = 0 := by
  have key : ∀ m : Nat, ∀ i : Fin n, n - 1 - i.val ≤ m → x i = 0 := by
    intro m
    induction m with
    | zero =>
      intro i hm
      have hi_top : ∀ j : Fin n, j.val ≠ i.val → L j i * x j = 0 := by
        intro j hne
        have hlt : j.val < i.val := by omega
        rw [hL0 j i hlt, Rat.zero_mul]
      have hsum := hx i
      unfold sumFin at hsum
      have hsingle := sumRange_single (n := n)
        (f := fun k => if h : k < n then L ⟨k, h⟩ i * x ⟨k, h⟩ else 0) i.isLt (fun k hk hne => by
          simp only [hk, dite_true]
          exact hi_top ⟨k, hk⟩ hne)
      rw [hsingle] at hsum
      simp only [i.isLt, dite_true, hL1 i, Rat.one_mul] at hsum
      exact hsum
    | succ m ih =>
      intro i hm
      have hzero : ∀ j : Fin n, j.val ≠ i.val → L j i * x j = 0 := by
        intro j hne
        by_cases hlt : j.val < i.val
        · rw [hL0 j i hlt, Rat.zero_mul]
        · have hgt : i.val < j.val := by omega
          have hxj : x j = 0 := ih j (by omega)
          rw [hxj, Rat.mul_zero]
      have hsum := hx i
      unfold sumFin at hsum
      have hsingle := sumRange_single (n := n)
        (f := fun k => if h : k < n then L ⟨k, h⟩ i * x ⟨k, h⟩ else 0) i.isLt (fun k hk hne => by
          simp only [hk, dite_true]
          exact hzero ⟨k, hk⟩ hne)
      rw [hsingle] at hsum
      simp only [i.isLt, dite_true, hL1 i, Rat.one_mul] at hsum
      exact hsum
  intro i
  exact key (n - 1 - i.val) i (Nat.le_refl _)
theorem quadForm_pos_of_ldlt {n : Nat} (G L : Fin n → Fin n → Rat) (d : Fin n → Rat)
    (hL0 : ∀ i j : Fin n, i.val < j.val → L i j = 0)
    (hL1 : ∀ i : Fin n, L i i = 1)
    (hd : ∀ k : Fin n, 0 < d k)
    (hG : ∀ i j : Fin n, G i j = sumFin fun k => L i k * d k * L j k) :
    ∀ x : Fin n → Rat, (∃ i : Fin n, x i ≠ 0) → 0 < quadForm G x := by
  intro x ⟨i₀, hi₀⟩
  let y : Fin n → Rat := fun k => sumFin fun i => L i k * x i
  have hquad : quadForm G x = sumFin fun k => d k * (y k * y k) := by
    unfold quadForm
    have step1 : sumFin (fun i => sumFin fun j => x i * G i j * x j) =
        sumFin (fun i => sumFin fun j => sumFin fun k => d k * ((L i k * x i) * (L j k * x j))) := by
      refine sumFin_congr fun i => sumFin_congr fun j => ?_
      rw [hG i j, ← sumFin_mul_left, ← sumFin_mul_right]
      refine sumFin_congr fun k => ?_
      calc x i * (L i k * d k * L j k) * x j
          = (x i * (L i k * d k)) * (L j k * x j) := by simp only [Rat.mul_assoc]
        _ = ((L i k * d k) * x i) * (L j k * x j) := by rw [Rat.mul_comm (x i) (L i k * d k)]
        _ = ((d k * L i k) * x i) * (L j k * x j) := by rw [Rat.mul_comm (L i k) (d k)]
        _ = (d k * (L i k * x i)) * (L j k * x j) := by rw [Rat.mul_assoc (d k) (L i k) (x i)]
        _ = d k * ((L i k * x i) * (L j k * x j)) := by rw [Rat.mul_assoc]
    rw [step1]
    have step2 : sumFin (fun i => sumFin fun j => sumFin fun k => d k * ((L i k * x i) * (L j k * x j))) =
        sumFin (fun k => sumFin fun i => sumFin fun j => d k * ((L i k * x i) * (L j k * x j))) := by
      calc _ = sumFin (fun i => sumFin fun k => sumFin fun j => d k * ((L i k * x i) * (L j k * x j))) :=
            sumFin_congr fun i => sumFin_comm _
        _ = sumFin (fun k => sumFin fun i => sumFin fun j => d k * ((L i k * x i) * (L j k * x j))) :=
            sumFin_comm _
    rw [step2]
    refine sumFin_congr fun k => ?_
    have hpull : sumFin (fun i => sumFin fun j => d k * ((L i k * x i) * (L j k * x j))) =
        d k * sumFin (fun i => (L i k * x i) * sumFin (fun j => L j k * x j)) := by
      rw [← sumFin_mul_left]
      refine sumFin_congr fun i => ?_
      rw [← sumFin_mul_left, ← sumFin_mul_left]
    rw [hpull, sumFin_mul_right]
  rw [hquad]
  have hy_ne : ∃ k : Fin n, y k ≠ 0 := by
    by_cases h : ∀ k : Fin n, y k = 0
    · exact False.elim (hi₀ (unit_lower_transpose_injective L hL0 hL1 x h i₀))
    ·
      have hex : ∀ m : Nat, m ≤ n → (∃ k : Fin n, k.val < m ∧ y k ≠ 0) ∨ (∀ k : Fin n, k.val < m → y k = 0) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inr fun _ hk => absurd hk (Nat.not_lt_zero _)
        | succ m ih =>
          intro hm
          rcases ih (Nat.le_of_succ_le hm) with ⟨k, hk, hne⟩ | hall
          · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hne⟩
          · by_cases hcur : y ⟨m, hm⟩ = 0
            · exact Or.inr fun k hk => by
                by_cases heq : k.val = m
                · have : k = ⟨m, hm⟩ := Fin.ext heq
                  rw [this]; exact hcur
                · exact hall k (by omega)
            · exact Or.inl ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcur⟩
      rcases hex n (Nat.le_refl n) with ⟨k, _, hne⟩ | hall
      · exact ⟨k, hne⟩
      · exact False.elim (h fun k => hall k k.isLt)
  obtain ⟨k₀, hk₀⟩ := hy_ne
  unfold sumFin
  refine sumRange_pos_of_mem (i := k₀.val) (hi := k₀.isLt) ?_ ?_
  · intro k hk
    simp only [hk, dite_true]
    exact Rat.mul_nonneg (Rat.le_of_lt (hd ⟨k, hk⟩)) (rat_sq_nonneg _)
  · simp only [k₀.isLt, dite_true]
    exact Rat.mul_pos (hd k₀) (rat_sq_pos hk₀)
def G9 (i j : Fin 9) : Rat :=
  let (j1, c1) := basis9[i.val]!
  let (j2, c2) := basis9[j.val]!
  Q_marked j1 c1 j2 c2 (1 / 2)
def G9_ref_tbl : Array (Array Rat) := #[
  #[(13 : Rat) / 64, (3 : Rat) / 32, (23 : Rat) / 512, (-31 : Rat) / 15360, (-53 : Rat) / 86016, (-173 : Rat) / 430080, (-11 : Rat) / 107520, (-23 : Rat) / 229376, (-451 : Rat) / 20643840],
  #[(3 : Rat) / 32, (3 : Rat) / 64, (3 : Rat) / 128, (-1 : Rat) / 4096, (-17 : Rat) / 143360, (-3 : Rat) / 71680, (-1 : Rat) / 57344, (-3 : Rat) / 327680, (-23 : Rat) / 6881280],
  #[(23 : Rat) / 512, (3 : Rat) / 128, (743 : Rat) / 61440, (1 : Rat) / 43008, (-151 : Rat) / 4423680, (949 : Rat) / 30965760, (1 : Rat) / 3096576, (2573 : Rat) / 206438400, (1181 : Rat) / 1089994752],
  #[(-31 : Rat) / 15360, (-1 : Rat) / 4096, (1 : Rat) / 43008, (9323 : Rat) / 46448640, (1001 : Rat) / 16588800, (15863 : Rat) / 464486400, (9301 : Rat) / 1021870080, (9629 : Rat) / 1362493440, (20077 : Rat) / 11678515200],
  #[(-53 : Rat) / 86016, (-17 : Rat) / 143360, (-151 : Rat) / 4423680, (1001 : Rat) / 16588800, (529 : Rat) / 25804800, (41869 : Rat) / 5109350400, (13241 : Rat) / 5109350400, (1721 : Rat) / 1362493440, (855167 : Rat) / 2125489766400],
  #[(-173 : Rat) / 430080, (-3 : Rat) / 71680, (949 : Rat) / 30965760, (15863 : Rat) / 464486400, (41869 : Rat) / 5109350400, (25273 : Rat) / 2554675200, (135413 : Rat) / 61312204800, (179 : Rat) / 63866880, (151783 : Rat) / 265686220800],
  #[(-11 : Rat) / 107520, (-1 : Rat) / 57344, (1 : Rat) / 3096576, (9301 : Rat) / 1021870080, (13241 : Rat) / 5109350400, (135413 : Rat) / 61312204800, (989 : Rat) / 1703116800, (8999 : Rat) / 16868966400, (3871289 : Rat) / 29756856729600],
  #[(-23 : Rat) / 229376, (-3 : Rat) / 327680, (2573 : Rat) / 206438400, (9629 : Rat) / 1362493440, (1721 : Rat) / 1362493440, (179 : Rat) / 63866880, (8999 : Rat) / 16868966400, (338909 : Rat) / 354248294400, (67987 : Rat) / 396758089728],
  #[(-451 : Rat) / 20643840, (-23 : Rat) / 6881280, (1181 : Rat) / 1089994752, (20077 : Rat) / 11678515200, (855167 : Rat) / 2125489766400, (151783 : Rat) / 265686220800, (3871289 : Rat) / 29756856729600, (67987 : Rat) / 396758089728, (5407343 : Rat) / 148784283648000],
]
def L9_cert_tbl : Array (Array Rat) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(6 : Rat) / 13, 1, 0, 0, 0, 0, 0, 0, 0],
  #[(23 : Rat) / 104, (3 : Rat) / 4, 1, 0, 0, 0, 0, 0, 0],
  #[(-31 : Rat) / 3120, (61 : Rat) / 320, (-79 : Rat) / 224, 1, 0, 0, 0, 0, 0],
  #[(-53 : Rat) / 17472, (103 : Rat) / 2240, (-43 : Rat) / 252, (768794 : Rat) / 1739723, 1, 0, 0, 0, 0],
  #[(-173 : Rat) / 87360, (67 : Rat) / 1680, (13 : Rat) / 144, (358358 : Rat) / 1739723, (-1009780413029 : Rat) / 1023482504858, 1, 0, 0, 0],
  #[(-11 : Rat) / 21840, (37 : Rat) / 4480, (19 : Rat) / 4032, (3004363 : Rat) / 38273906, (-107134739236 : Rat) / 511741252429, (595448372754856 : Rat) / 1580115264048621, 1, 0, 0],
  #[(-23 : Rat) / 46592, (369 : Rat) / 35840, (1403 : Rat) / 26880, (795990 : Rat) / 19136953, (-4852819548105 : Rat) / 16375720077728, (15483946984285045 : Rat) / 143263783940408304, (-24974133721124674540317 : Rat) / 21475930627756126659488, 1, 0],
  #[(-451 : Rat) / 4193280, (67 : Rat) / 35840, (1171 : Rat) / 177408, (1190821 : Rat) / 76547812, (-554511044570 : Rat) / 6652636281577, (78681947744555057 : Rat) / 931214595612653976, (-370004452405088281971 : Rat) / 21475930627756126659488, (14257575362066614927934612905 : Rat) / 80154676035801302928571929859, 1],
]
def d9_cert_tbl : Array Rat := #[
  (13 : Rat) / 64, (3 : Rat) / 832, (1 : Rat) / 7680, (1739723 : Rat) / 52022476800, (46521932039 : Rat) / 67878524554444800, (2984662165425173 : Rat) / 13944881988237931315200, (51624833239798381393 : Rat) / 3729893501062772424518860800, (80154676035801302928571929859 : Rat) / 2586656010482011917213157816270848000, (600904585652072886316692477570429211 : Rat) / 1705383115868461923878644530686846980325376000
]
def G9_ref (i j : Fin 9) : Rat := (G9_ref_tbl[i.val]!)[j.val]!
def L9 (i j : Fin 9) : Rat := (L9_cert_tbl[i.val]!)[j.val]!
def d9 (k : Fin 9) : Rat := d9_cert_tbl[k.val]!
private theorem G9_ref_eq_G12_ref :
    ∀ i j : Fin 9, G9_ref i j = G12_ref (idx9To12 i) (idx9To12 j) := by
  decide +kernel
theorem G9_eq_ref : ∀ i j : Fin 9, G9 i j = G9_ref i j := by
  intro i j
  have hq := Q_marked_basis12_eq (idx9To12 i) (idx9To12 j)
  rw [← basis9_eq_basis12 i, ← basis9_eq_basis12 j] at hq
  exact hq.trans (G9_ref_eq_G12_ref i j).symm
theorem ldlt9_check :
    (∀ i j : Fin 9, i.val < j.val → L9 i j = 0) ∧
    (∀ i : Fin 9, L9 i i = 1) ∧
    (∀ k : Fin 9, 0 < d9 k) ∧
    (∀ i j : Fin 9, G9_ref i j = sumFin fun k => L9 i k * d9 k * L9 j k) := by
  decide +kernel
theorem G9_posDef : ∀ x : Fin 9 → Rat, (∃ i : Fin 9, x i ≠ 0) → 0 < quadForm G9 x :=
  quadForm_pos_of_ldlt G9 L9 d9 ldlt9_check.1 ldlt9_check.2.1 ldlt9_check.2.2.1
    (fun i j => (G9_eq_ref i j).trans (ldlt9_check.2.2.2 i j))
def G12 (i j : Fin 12) : Rat :=
  let (j1, c1) := basis12[i.val]!
  let (j2, c2) := basis12[j.val]!
  Q_marked j1 c1 j2 c2 (1 / 2)
def L12_cert_tbl : Array (Array Rat) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(6 : Rat) / 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(23 : Rat) / 104, (3 : Rat) / 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(7 : Rat) / 65, (9 : Rat) / 20, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[(11 : Rat) / 208, (1 : Rat) / 4, (5 : Rat) / 7, (5 : Rat) / 4, 1, 0, 0, 0, 0, 0, 0, 0],
  #[(19 : Rat) / 728, (15 : Rat) / 112, (25 : Rat) / 56, (25 : Rat) / 24, (3 : Rat) / 2, 1, 0, 0, 0, 0, 0, 0],
  #[(-31 : Rat) / 3120, (61 : Rat) / 320, (-79 : Rat) / 224, (-193 : Rat) / 288, (3 : Rat) / 40, (7 : Rat) / 60, 1, 0, 0, 0, 0, 0],
  #[(-53 : Rat) / 17472, (103 : Rat) / 2240, (-43 : Rat) / 252, (-41 : Rat) / 288, (9 : Rat) / 88, (2 : Rat) / 15, (196505 : Rat) / 432871, 1, 0, 0, 0, 0],
  #[(-173 : Rat) / 87360, (67 : Rat) / 1680, (13 : Rat) / 144, (-61 : Rat) / 144, (-217 : Rat) / 660, (1 : Rat) / 30, (238492 : Rat) / 1298613, (-2052090298337 : Rat) / 2420960533991, 1, 0, 0, 0],
  #[(-11 : Rat) / 21840, (37 : Rat) / 4480, (19 : Rat) / 4032, (-79 : Rat) / 576, (221 : Rat) / 2640, (13 : Rat) / 120, (186595 : Rat) / 2597226, (-380441978534 : Rat) / 2420960533991, (7606559331277789 : Rat) / 18617336579481772, 1, 0, 0],
  #[(-23 : Rat) / 46592, (369 : Rat) / 35840, (1403 : Rat) / 26880, (-67 : Rat) / 2816, (-1593 : Rat) / 3520, (-81 : Rat) / 416, (3782953 : Rat) / 90037168, (-86144363505039 : Rat) / 251779895535064, (646848763571023323 : Rat) / 1936203004266104288, (-843749545064415460943 : Rat) / 935270111082961524312, 1, 0],
  #[(-451 : Rat) / 4193280, (67 : Rat) / 35840, (1171 : Rat) / 177408, (-103 : Rat) / 4224, (-1751 : Rat) / 22880, (371 : Rat) / 2080, (3910327 : Rat) / 270111504, (-41029597649593 : Rat) / 503559791070128, (7703668373729797 : Rat) / 62458161427938848, (443333294648966537423 : Rat) / 8417430999746653718808, (665355806985629962561079005 : Rat) / 1971734527118858017325855904, 1],
]
def d12_cert_tbl : Array Rat := #[
  (13 : Rat) / 64, (3 : Rat) / 832, (1 : Rat) / 7680, (1 : Rat) / 268800, (1 : Rat) / 10838016, (1 : Rat) / 476872704, (432871 : Rat) / 13624934400, (2420960533991 : Rat) / 4087202412213043200, (423121285897313 : Rat) / 3373509728926671667200, (999220204148463167 : Rat) / 98645551510395372581683200, (6846300441384923671270333 : Rat) / 4555620322748517782214814334976000, (407881741936094766484659752521165703 : Rat) / 2013644381283899840771031032971725046284288000
]
def L12 (i j : Fin 12) : Rat := (L12_cert_tbl[i.val]!)[j.val]!
def d12 (k : Fin 12) : Rat := d12_cert_tbl[k.val]!
theorem G12_eq_ref : ∀ i j : Fin 12, G12 i j = G12_ref i j := Q_marked_basis12_eq
theorem ldlt12_check :
    (∀ i j : Fin 12, i.val < j.val → L12 i j = 0) ∧
    (∀ i : Fin 12, L12 i i = 1) ∧
    (∀ k : Fin 12, 0 < d12 k) ∧
    (∀ i j : Fin 12, G12_ref i j = sumFin fun k => L12 i k * d12 k * L12 j k) := by
  decide +kernel
theorem G12_posDef : ∀ x : Fin 12 → Rat, (∃ i : Fin 12, x i ≠ 0) → 0 < quadForm G12 x :=
  quadForm_pos_of_ldlt G12 L12 d12 ldlt12_check.1 ldlt12_check.2.1 ldlt12_check.2.2.1
    (fun i j => (G12_eq_ref i j).trans (ldlt12_check.2.2.2 i j))
def basisDeg3 : List (Nat × Nat) := [(1, 0), (2, 0), (1, 1)]
def Gdeg3 (i j : Fin 3) : Rat :=
  let (j1, c1) := basisDeg3[i.val]!
  let (j2, c2) := basisDeg3[j.val]!
  Q_marked j1 c1 j2 c2 (1 / 2)
def vDeg3 : Fin 3 → Rat
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
theorem Gdeg3_null_witness :
    (∀ i : Fin 3, sumFin (fun j => Gdeg3 i j * vDeg3 j) = 0) ∧
    quadForm Gdeg3 vDeg3 = 0 := by
  decide +kernel
structure MarkedGramAlgCert : Prop where
  ff_bhb : ∀ j1 ∈ [1, 2, 3, 4, 5, 6], ∀ j2 ∈ [1, 2, 3, 4, 5, 6],
    D_FF j1 j2 (1 / 2) = D_FF_bhb j1 j2 (1 / 2)
  ff_distinct67 : ∀ i : Fin 6, ∀ l : Fin 6,
    qpow 2 (i.val + 1 + (l.val + 1)) * D_FF (i.val + 1) (l.val + 1) (1 / 2) =
      (((distinct67_DDN[i.val]!)[l.val]! : Int) : Rat) / 23284800
  gf_cache : ∀ a : Fin 6, ∀ jf : Fin 6,
    let (j, c) := markedSpecs[a.val]!
    D_GF j c (jf.val + 1) (1 / 2) = (feng_GF_ref[a.val]!)[jf.val]!
  gg_cache : ∀ a : Fin 6, ∀ b : Fin 6,
    let (j1, c1) := markedSpecs[a.val]!
    let (j2, c2) := markedSpecs[b.val]!
    D_GG j1 c1 j2 c2 (1 / 2) = (feng_GG_ref[a.val]!)[b.val]!
  c1_id : ∀ j ∈ [1, 2, 3], ∀ b : Fin 9,
    let (j2, c2) := basis9[b.val]!
    Q_marked j 1 j2 c2 (1 / 2) =
      -(1 / 2) * Q_marked j 0 j2 c2 (1 / 2) + Q_marked (j + 1) 0 j2 c2 (1 / 2)
  pd9 : ∀ x : Fin 9 → Rat, (∃ i : Fin 9, x i ≠ 0) → 0 < quadForm G9 x
  pd12 : ∀ x : Fin 12 → Rat, (∃ i : Fin 12, x i ≠ 0) → 0 < quadForm G12 x
theorem markedGramAlgCert : MarkedGramAlgCert where
  ff_bhb := D_FF_eq_bhb_half
  ff_distinct67 := D_FF_matches_Distinct67_DDN
  gf_cache := D_GF_matches_feng_cache
  gg_cache := D_GG_matches_feng_cache
  c1_id := c1_identity_basis9
  pd9 := G9_posDef
  pd12 := G12_posDef
end Distinct67.MarkedGram
#print axioms Distinct67.MarkedGram.markedGramAlgCert
#print axioms Distinct67.MarkedGram.G9_posDef
#print axioms Distinct67.MarkedGram.G12_posDef
#print axioms Distinct67.MarkedGram.D_GF_matches_feng_cache
#print axioms Distinct67.MarkedGram.D_GG_matches_feng_cache
end Src_MarkedGramAlg
section Src_MarkedTransportMacro

open Lean Elab Command Meta Term
namespace Distinct67.MarkedGram.Transport
def pre : Name := `Distinct67.MarkedGram.MK
def tapType : Expr := .const `Distinct67.MarkedGram.MarkedTap []
def bases : List Name :=
  [`BHB.bcoef, `BHB.MTP.SS, `BHB.MTP.SSlead, `BHB.cM, `BHB.cP, `BHB.c2,
   `BHB.MTP.leadPoly, `BHB.MTP.Xi, `BHB.M2.kap, `BHB.MTP.AQ.GA2]
def inBHB (env : Environment) (n : Name) : Bool :=
  !pre.isPrefixOf n &&
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `BHB || (`Submission.PublicKnausgard).isPrefixOf m || (`Submission.Marked).isPrefixOf m || (`Distinct67.MarkedGram).isPrefixOf m
  | none => true
def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inBHB env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then
        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}
def subst (env : Environment) (g : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) g) else none
    | _ => none
def gfv : Expr := .fvar ⟨`_distinct67_marked_tap⟩
def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `g tapType ((subst env gfv e).abstract #[gfv]) .default
def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `g tapType ((subst env gfv e).abstract #[gfv]) .default
structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]
partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>
    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore
elab "#mk_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")
elab "#mk_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 200}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")
def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)
elab "#mk_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"
elab "mk_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)
elab "mk_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))
end Distinct67.MarkedGram.Transport
end Src_MarkedTransportMacro
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

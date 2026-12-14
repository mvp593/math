/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Bounds
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_SoundBP
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ OVB OV96 OV64
section Offset
variable (O : ℕ)
def ivO (x : Item) : ℤ := (x.2 : ℤ) - (O : ℤ)
def lfO (f : ℕ → ℤ) (l : List Item) : ℤ := (l.map fun x => ivO O x * f x.1).sum
def massO (l : List Item) : ℕ := (l.map fun x => (ivO O x).natAbs).sum
variable {O}
@[simp] theorem lfO_nil (f : ℕ → ℤ) : lfO O f [] = 0 := rfl
@[simp] theorem lfO_cons (f : ℕ → ℤ) (x : Item) (l : List Item) :
    lfO O f (x :: l) = ivO O x * f x.1 + lfO O f l := by simp [lfO]
@[simp] theorem lfO_append (f : ℕ → ℤ) (l l' : List Item) : lfO O f (l ++ l') = lfO O f l + lfO O f l' := by
  simp [lfO]
@[simp] theorem massO_nil : massO O [] = 0 := rfl
@[simp] theorem massO_cons (x : Item) (l : List Item) : massO O (x :: l) = (ivO O x).natAbs + massO O l := by
  simp [massO]
@[simp] theorem massO_append (l l' : List Item) : massO O (l ++ l') = massO O l + massO O l' := by
  simp [massO]
theorem mergeO_nil (ys : List Item) : mergeO O [] ys = ys := rfl
theorem mergeO_cons_nil (x : Item) (xs : List Item) : mergeO O (x :: xs) [] = x :: xs := rfl
theorem mergeO_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    mergeO O (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) O) :: mergeO O xs ys) (x :: mergeO O xs (y :: ys)))
      (y :: mergeO O (x :: xs) ys) := rfl
theorem mergeO_lf (f : ℕ → ℤ) :
    ∀ (xs ys : List Item), massO O xs + massO O ys ≤ O →
      lfO O f (mergeO O xs ys) = lfO O f xs + lfO O f ys ∧ massO O (mergeO O xs ys) ≤ massO O xs + massO O ys ∧
        (mergeO O xs ys).length ≤ xs.length + ys.length
  | [], ys, _ => by simp [mergeO_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [mergeO_cons_nil]
    | cons y ys ihy =>
      rw [mergeO_cons_cons]
      simp only [massO_cons] at h
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs ys (by omega)
          have hc : ivO O (x.1, Nat.sub (Nat.add x.2 y.2) O) = ivO O x + ivO O y := by
            have e : Nat.sub (Nat.add x.2 y.2) O = x.2 + y.2 - O := rfl
            unfold ivO at h ⊢
            dsimp only
            rw [e]
            omega
          refine ⟨?_, ?_, ?_⟩
          · rw [lfO_cons, hc, h1]; simp only [lfO_cons, heq]; ring
          · rw [massO_cons, hc, massO_cons, massO_cons]
            have := Int.natAbs_add_le (ivO O x) (ivO O y)
            omega
          · simp only [List.length_cons]; omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs (y :: ys) (by rw [massO_cons]; omega)
          refine ⟨?_, ?_, ?_⟩
          · simp only [lfO_cons, h1]; ring
          · simp only [massO_cons] at h2 ⊢; omega
          · simp only [List.length_cons] at h3 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2, h3⟩ := ihy (by rw [massO_cons]; omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [lfO_cons] at h1 ⊢; rw [h1]; ring
        · simp only [massO_cons] at h2 ⊢; omega
        · simp only [List.length_cons] at h3 ⊢; omega
def lfsO (f : ℕ → ℤ) (ls : List (List Item)) : ℤ := (ls.map (lfO O f)).sum
def masssO (ls : List (List Item)) : ℕ := (ls.map (massO O)).sum
def lensO (ls : List (List Item)) : ℕ := (ls.map List.length).sum
@[simp] theorem lfsO_nil (f : ℕ → ℤ) : lfsO (O := O) f [] = 0 := rfl
@[simp] theorem lfsO_cons (f : ℕ → ℤ) (l : List Item) (ls : List (List Item)) :
    lfsO (O := O) f (l :: ls) = lfO O f l + lfsO (O := O) f ls := by simp [lfsO]
@[simp] theorem masssO_nil : masssO (O := O) [] = 0 := rfl
@[simp] theorem masssO_cons (l : List Item) (ls : List (List Item)) :
    masssO (O := O) (l :: ls) = massO O l + masssO (O := O) ls := by simp [masssO]
@[simp] theorem lensO_nil : lensO [] = 0 := rfl
@[simp] theorem lensO_cons (l : List Item) (ls : List (List Item)) : lensO (l :: ls) = l.length + lensO ls := by
  simp [lensO]
def mpO (O : ℕ) (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO O a l :: ih none) o) ls
theorem mpO_lf (f : ℕ → ℤ) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masssO (O := O) (optL o) + masssO (O := O) ls ≤ O →
      lfsO (O := O) f (mpO O ls o) = lfsO (O := O) f (optL o) + lfsO (O := O) f ls ∧
        masssO (O := O) (mpO O ls o) ≤ masssO (O := O) (optL o) + masssO (O := O) ls ∧
        lensO (mpO O ls o) ≤ lensO (optL o) + lensO ls
  | [], none, _ => by simp [mpO, optL]
  | [], some a, _ => by simp [mpO, optL]
  | l :: ls, none, h => by
    have := mpO_lf f ls (some l) (by simpa [optL] using h)
    have e : mpO O (l :: ls) none = mpO O ls (some l) := rfl
    rw [e]
    simpa [optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masssO_cons, masssO_nil, add_zero] at h
    obtain ⟨h1, h2, h5⟩ := mergeO_lf (O := O) f a l (by omega)
    obtain ⟨h3, h4, h6⟩ := mpO_lf f ls none (by simp [optL]; omega)
    have e : mpO O (l :: ls) (some a) = mergeO O a l :: mpO O ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfsO_cons, lfsO_nil, masssO_cons, masssO_nil, lensO_cons, lensO_nil, zero_add,
      add_zero] at h3 h4 h6 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h3]; ring
    · omega
    · omega
theorem iterO_lf (f : ℕ → ℤ) : ∀ (k : ℕ) (ls : List (List Item)), masssO (O := O) ls ≤ O →
    lfsO (O := O) f (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) =
        lfsO (O := O) f ls ∧
      masssO (O := O) (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤
        masssO (O := O) ls ∧
      lensO (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤ lensO ls
  | 0, ls, _ => ⟨rfl, le_rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2, h3⟩ := iterO_lf f k ls h
    obtain ⟨h4, h5, h6⟩ := mpO_lf f
      (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) none
      (by simp [optL]; omega)
    simp only [optL, Option.elim, lfsO_nil, masssO_nil, lensO_nil, zero_add] at h4 h5 h6
    exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩
theorem singles_lfO (f : ℕ → ℤ) : ∀ l : List Item,
    lfsO (O := O) f (singles l) = lfO O f l ∧ masssO (O := O) (singles l) = massO O l ∧ lensO (singles l) = l.length
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2, h3⟩ := singles_lfO f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfsO_cons, masssO_cons, lensO_cons, h1, h2, h3]
    simp [add_comm]
theorem flat_lfO (f : ℕ → ℤ) : ∀ ls : List (List Item),
    lfO O f (flat ls) = lfsO (O := O) f ls ∧ massO O (flat ls) = masssO (O := O) ls ∧ (flat ls).length = lensO ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2, h3⟩ := flat_lfO f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lfO_append, massO_append, List.length_append, h1, h2, h3]
    simp
theorem msortO_eq (l : List Item) :
    msortO O l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20) :=
  rfl
theorem msortO_lf (f : ℕ → ℤ) (l : List Item) (h : massO O l ≤ O) :
    lfO O f (msortO O l) = lfO O f l ∧ (msortO O l).length ≤ l.length := by
  obtain ⟨s1, s2, s3⟩ := singles_lfO (O := O) f l
  obtain ⟨r1, r2, r3⟩ := iterO_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2, f3⟩ := flat_lfO (O := O) f
    (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20)
  rw [msortO_eq]
  exact ⟨by rw [f1, r1, s1], by rw [f3]; omega⟩
end Offset
section AddSort
def valAdd (l : List Item) : ℕ := (l.map fun x => x.2 * 2 ^ x.1).sum
@[simp] theorem valAdd_nil : valAdd [] = 0 := rfl
@[simp] theorem valAdd_cons (x : Item) (l : List Item) : valAdd (x :: l) = x.2 * 2 ^ x.1 + valAdd l := by
  simp [valAdd]
@[simp] theorem valAdd_append (l l' : List Item) : valAdd (l ++ l') = valAdd l + valAdd l' := by
  simp [valAdd]
theorem mergeAdd_nil (ys : List Item) : mergeAdd [] ys = ys := rfl
theorem mergeAdd_cons_nil (x : Item) (xs : List Item) : mergeAdd (x :: xs) [] = x :: xs := rfl
theorem mergeAdd_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    mergeAdd (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.add x.2 y.2) :: mergeAdd xs ys) (x :: mergeAdd xs (y :: ys)))
      (y :: mergeAdd (x :: xs) ys) := rfl
theorem mergeAdd_val : ∀ (xs ys : List Item),
    valAdd (mergeAdd xs ys) = valAdd xs + valAdd ys ∧ (mergeAdd xs ys).length ≤ xs.length + ys.length
  | [], ys => by simp [mergeAdd_nil]
  | x :: xs, ys => by
    induction ys with
    | nil => simp [mergeAdd_cons_nil]
    | cons y ys ihy =>
      rw [mergeAdd_cons_cons]
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, Bool.cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, Bool.cond_true]
          obtain ⟨h1, h2⟩ := mergeAdd_val xs ys
          refine ⟨?_, by simp only [List.length_cons]; omega⟩
          simp only [valAdd_cons, Nat.add_eq, h1, heq]; ring
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, Bool.cond_false]
          obtain ⟨h1, h2⟩ := mergeAdd_val xs (y :: ys)
          refine ⟨?_, by simp only [List.length_cons] at h2 ⊢; omega⟩
          simp only [valAdd_cons, h1]; ring
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, Bool.cond_false]
        obtain ⟨h1, h2⟩ := ihy
        refine ⟨?_, by simp only [List.length_cons] at h2 ⊢; omega⟩
        simp only [valAdd_cons] at h1 ⊢; rw [h1]; ring
def valsAdd (ls : List (List Item)) : ℕ := (ls.map valAdd).sum
@[simp] theorem valsAdd_nil : valsAdd [] = 0 := rfl
@[simp] theorem valsAdd_cons (l : List Item) (ls : List (List Item)) :
    valsAdd (l :: ls) = valAdd l + valsAdd ls := by simp [valsAdd]
def mpAdd (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeAdd a l :: ih none) o) ls
theorem mpAdd_val : ∀ (ls : List (List Item)) (o : Option (List Item)),
    valsAdd (mpAdd ls o) = valsAdd (optL o) + valsAdd ls ∧
      lensO (mpAdd ls o) ≤ lensO (optL o) + lensO ls
  | [], none => by simp [mpAdd, optL]
  | [], some a => by simp [mpAdd, optL]
  | l :: ls, none => by
    have := mpAdd_val ls (some l)
    have e : mpAdd (l :: ls) none = mpAdd ls (some l) := rfl
    rw [e]; simpa [optL, add_assoc] using this
  | l :: ls, some a => by
    obtain ⟨h1, h2⟩ := mergeAdd_val a l
    obtain ⟨h3, h4⟩ := mpAdd_val ls none
    have e : mpAdd (l :: ls) (some a) = mergeAdd a l :: mpAdd ls none := rfl
    rw [e]
    simp only [optL, Option.elim, valsAdd_cons, valsAdd_nil, lensO_cons, lensO_nil, zero_add, add_zero] at h3 h4 ⊢
    exact ⟨by rw [h1, h3]; ring, by omega⟩
theorem iterAdd_val : ∀ (k : ℕ) (ls : List (List Item)),
    valsAdd (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAdd ls none) k) = valsAdd ls ∧
      lensO (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAdd ls none) k) ≤ lensO ls
  | 0, _ => ⟨rfl, le_rfl⟩
  | k + 1, ls => by
    obtain ⟨h1, h2⟩ := iterAdd_val k ls
    obtain ⟨h3, h4⟩ := mpAdd_val (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAdd ls none) k) none
    simp only [optL, Option.elim, valsAdd_nil, lensO_nil, zero_add] at h3 h4
    exact ⟨h3.trans h1, h4.trans h2⟩
theorem singles_valAdd : ∀ l : List Item, valsAdd (singles l) = valAdd l ∧ lensO (singles l) = l.length
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2⟩ := singles_valAdd l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, valsAdd_cons, lensO_cons, h1, h2]; simp [add_comm]
theorem flat_valAdd : ∀ ls : List (List Item), valAdd (flat ls) = valsAdd ls ∧ (flat ls).length = lensO ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := flat_valAdd ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, valAdd_append, List.length_append, h1, h2]; simp
theorem msortAdd_val (l : List Item) : valAdd (msortAdd l) = valAdd l ∧ (msortAdd l).length ≤ l.length := by
  obtain ⟨s1, s2⟩ := singles_valAdd l
  obtain ⟨r1, r2⟩ := iterAdd_val 20 (singles l)
  obtain ⟨f1, f2⟩ := flat_valAdd (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpAdd ls none) 20)
  have e : msortAdd l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpAdd ls none) 20) := rfl
  rw [e]
  exact ⟨by rw [f1, r1, s1], by rw [f2]; omega⟩
end AddSort
theorem negOfNat_eq (m : ℕ) : Int.negOfNat m = -(m : ℤ) := by
  cases m <;> rfl
theorem OV96_mul : (OV96 : ℕ) * 2 ^ 96 = OV := by
  unfold OV96 OV; rw [shiftLeft_one, shiftLeft_one, ← pow_add]
theorem OV64_mul : (OV64 : ℕ) * 2 ^ 64 = OV := by
  unfold OV64 OV; rw [shiftLeft_one, shiftLeft_one, ← pow_add]
theorem land_mask96 (y : ℕ) : Nat.land y mask96 = y % 2 ^ 96 := by
  have hm : mask96 = 2 ^ 96 - 1 := by unfold mask96; rw [shiftLeft_one]; rfl
  rw [hm]; exact Nat.and_two_pow_sub_one_eq_mod y 96
theorem land_mask64 (y : ℕ) : Nat.land y mask64 = y % 2 ^ 64 := by
  have hm : mask64 = 2 ^ 64 - 1 := by unfold mask64; norm_num
  rw [hm]; exact Nat.and_two_pow_sub_one_eq_mod y 64
theorem subOVS_eq (y : ℕ) : (subOVS y).1 * (2 : ℤ) ^ (subOVS y).2 = (y : ℤ) - (OV : ℤ) := by
  unfold subOVS
  cases hy : Nat.beq y OV
  · simp only [Bool.cond_false]
    cases h96 : Nat.beq (Nat.land y mask96) 0
    · simp only [Bool.cond_false]
      cases h64 : Nat.beq (Nat.land y mask64) 0
      · simp only [Bool.cond_false, Int.subNatNat_eq_coe, pow_zero, mul_one]
      · simp only [Bool.cond_true, Int.subNatNat_eq_coe]
        have hmod : y % 2 ^ 64 = 0 := by rw [← land_mask64]; exact Nat.beq_eq.mp h64
        have hdiv : ((Nat.shiftRight y 64 : ℕ) : ℤ) * (2 : ℤ) ^ 64 = (y : ℤ) := by
          rw [shr_eq]; exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
        have hov : ((OV64 : ℕ) : ℤ) * (2 : ℤ) ^ 64 = (OV : ℤ) := by
          rw [← OV64_mul]; push_cast; rfl
        linarith
    · simp only [Bool.cond_true, Int.subNatNat_eq_coe]
      have hmod : y % 2 ^ 96 = 0 := by rw [← land_mask96]; exact Nat.beq_eq.mp h96
      have hdiv : ((Nat.shiftRight y 96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (y : ℤ) := by
        rw [shr_eq]; exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hov : ((OV96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (OV : ℤ) := by
        rw [← OV96_mul]; push_cast; rfl
      linarith
  · simp only [Bool.cond_true, zero_mul, Nat.beq_eq.mp hy, sub_self]
theorem strip64N_eq (n : ℕ) : (strip64N n).1 * 2 ^ (strip64N n).2 = n := by
  unfold strip64N
  cases h0 : Nat.beq n 0
  · simp only [Bool.cond_false]
    cases h1 : Nat.beq (Nat.land n mask64) 0
    · simp only [Bool.cond_false, pow_zero, mul_one]
    · simp only [Bool.cond_true]
      have hm1 : n % 2 ^ 64 = 0 := by rw [← land_mask64]; exact Nat.beq_eq.mp h1
      have hd1 : Nat.shiftRight n 64 * 2 ^ 64 = n := by
        rw [shr_eq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm1)
      cases h2 : Nat.beq (Nat.land (Nat.shiftRight n 64) mask64) 0
      · simp only [Bool.cond_false]; exact hd1
      · simp only [Bool.cond_true]
        have hm2 : Nat.shiftRight n 64 % 2 ^ 64 = 0 := by rw [← land_mask64]; exact Nat.beq_eq.mp h2
        have hd2 : Nat.shiftRight (Nat.shiftRight n 64) 64 * 2 ^ 64 = Nat.shiftRight n 64 := by
          rw [shr_eq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm2)
        calc Nat.shiftRight (Nat.shiftRight n 64) 64 * 2 ^ 128
            = Nat.shiftRight (Nat.shiftRight n 64) 64 * 2 ^ 64 * 2 ^ 64 := by rw [mul_assoc, ← pow_add]
          _ = Nat.shiftRight n 64 * 2 ^ 64 := by rw [hd2]
          _ = n := hd1
  · simp [Nat.beq_eq.mp h0]
theorem strip64I_eq (z : ℤ) : (strip64I z).1 * (2 : ℤ) ^ (strip64I z).2 = z := by
  cases z with
  | ofNat n =>
    show (Int.ofNat (strip64N n).1 : ℤ) * (2 : ℤ) ^ (strip64N n).2 = Int.ofNat n
    simp only [Int.ofNat_eq_natCast]
    exact_mod_cast strip64N_eq n
  | negSucc n =>
    show Int.negOfNat (strip64N (Nat.add n 1)).1 * (2 : ℤ) ^ (strip64N (Nat.add n 1)).2 = Int.negSucc n
    rw [negOfNat_eq, neg_mul, Int.negSucc_eq]
    have h := strip64N_eq (n + 1)
    have h' : ((strip64N (n + 1)).1 : ℤ) * (2 : ℤ) ^ (strip64N (n + 1)).2 = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast h
    simp only [Nat.add_eq]
    rw [h']; push_cast; ring
theorem shlI_eq (z : ℤ) (d : ℕ) : shlI z d = z * (2 : ℤ) ^ d := by
  cases z with
  | ofNat n =>
    show (Int.ofNat (Nat.shiftLeft n d) : ℤ) = (n : ℤ) * (2 : ℤ) ^ d
    rw [shl_eq]; simp [Int.ofNat_eq_natCast]
  | negSucc n =>
    show Int.negOfNat (Nat.shiftLeft (Nat.add n 1) d) = Int.negSucc n * (2 : ℤ) ^ d
    rw [negOfNat_eq, Nat.add_eq, shl_eq, Int.negSucc_eq]; push_cast; ring
theorem addS_eq (a b : ℤ × ℕ) :
    (addS a b).1 * (2 : ℤ) ^ (addS a b).2 = a.1 * (2 : ℤ) ^ a.2 + b.1 * (2 : ℤ) ^ b.2 := by
  unfold addS
  cases ha : Nat.beq (Int.natAbs a.1) 0
  · simp only [Bool.cond_false]
    cases hb : Nat.beq (Int.natAbs b.1) 0
    · simp only [Bool.cond_false]
      cases hle : Nat.ble a.2 b.2
      · simp only [Bool.cond_false]
        have hlt : b.2 ≤ a.2 := by
          have : ¬(a.2 ≤ b.2) := fun h => by rw [Nat.ble_eq.mpr h] at hle; cases hle
          omega
        change (shlI a.1 (a.2 - b.2) + b.1) * (2 : ℤ) ^ b.2 = _
        rw [shlI_eq, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt]
      · simp only [Bool.cond_true]
        have hle' : a.2 ≤ b.2 := Nat.ble_eq.mp hle
        change (a.1 + shlI b.1 (b.2 - a.2)) * (2 : ℤ) ^ a.2 = _
        rw [shlI_eq, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle']
    · simp only [Bool.cond_true, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp hb), zero_mul, add_zero]
  · simp only [Bool.cond_true, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp ha), zero_mul, zero_add]
theorem subS_eq (a b : ℤ × ℕ) :
    (subS a b).1 * (2 : ℤ) ^ (subS a b).2 = a.1 * (2 : ℤ) ^ a.2 - b.1 * (2 : ℤ) ^ b.2 := by
  unfold subS; rw [addS_eq]; show _ + (-b.1) * _ = _; ring
theorem uvalS_eq (qo qe x y : ℕ) :
    (uvalS qo qe x y).1 * (2 : ℤ) ^ (uvalS qo qe x y).2 =
      ((y : ℤ) - OV) + ((qo * 2 ^ qe : ℕ) : ℤ) * ((x : ℤ) - OV) := by
  unfold uvalS
  rw [addS_eq, subOVS_eq]
  congr 1
  cases hx : Nat.beq x OV
  · simp only [Bool.cond_false, Int.subNatNat_eq_coe]
    show (qo : ℤ) * ((x : ℤ) - OV) * (2 : ℤ) ^ qe = _
    push_cast; ring
  · simp only [Bool.cond_true, zero_mul, Nat.beq_eq.mp hx, sub_self, mul_zero]
theorem noK_facts {e : Ev} (h : noK e = true) : e.k0 = 0 ∧ e.k1 = 0 ∧ e.k2 = 0 := by
  unfold noK at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h.1.1), Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h.1.2),
    Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h.2)⟩
def psA {α : Type} (add : α → α → α) (l : List α) : Option α → List α :=
  List.rec (motive := fun _ => Option α → List α) (fun o => Option.rec [] (fun a => [a]) o)
    (fun t _ ih o => Option.rec (ih (some t)) (fun a => add a t :: ih none) o) l
theorem psA_sum {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) :
    ∀ (l : List α), (psA add l none).sum = l.sum ∧ (psA add l none).length * 2 ≤ l.length + 1 ∧
      ∀ a, (psA add l (some a)).sum = a + l.sum ∧ (psA add l (some a)).length * 2 ≤ l.length + 2
  | [] => by
    refine ⟨rfl, by simp [psA], fun a => ?_⟩
    have e : psA add [] (some a) = [a] := rfl
    rw [e]; simp
  | t :: l => by
    obtain ⟨h1, h2, h3⟩ := psA_sum add hadd l
    have e1 : psA add (t :: l) none = psA add l (some t) := rfl
    refine ⟨?_, ?_, fun a => ?_⟩
    · rw [e1, (h3 t).1, List.sum_cons]
    · rw [e1]; have := (h3 t).2; simp only [List.length_cons]; omega
    · have e2 : psA add (t :: l) (some a) = add a t :: psA add l none := rfl
      rw [e2, List.sum_cons, h1, hadd, List.sum_cons, add_assoc]
      refine ⟨rfl, ?_⟩
      simp only [List.length_cons]; omega
theorem bsum_iter_succ {β : Type} (s : β → β) (x : β) : ∀ k : ℕ,
    Nat.rec (motive := fun _ => β) x (fun _ y => s y) (k + 1) = Nat.rec (motive := fun _ => β) (s x) (fun _ y => s y) k
  | 0 => rfl
  | k + 1 => by
    show s (Nat.rec (motive := fun _ => β) x (fun _ y => s y) (k + 1)) = s (Nat.rec (motive := fun _ => β) (s x) (fun _ y => s y) k)
    rw [bsum_iter_succ s x k]
theorem bsum_iter {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) :
    ∀ (k : ℕ) (l : List α), l.length ≤ 2 ^ k →
      (Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) k).sum = l.sum ∧
        (Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) k).length ≤ 1
  | 0, l, h => ⟨rfl, by simpa using h⟩
  | k + 1, l, h => by
    rw [bsum_iter_succ]
    obtain ⟨h1, h2, -⟩ := psA_sum add hadd l
    have e : pairSum add l = psA add l none := rfl
    obtain ⟨h3, h4⟩ := bsum_iter add hadd k (pairSum add l) (by rw [e, pow_succ] at *; omega)
    rw [h3, e, h1]
    exact ⟨rfl, h4⟩
theorem bsum_eq_sum {α : Type} [AddCommMonoid α] (add : α → α → α) (hadd : ∀ a b, add a b = a + b) (l : List α)
    (hl : l.length ≤ 2 ^ 24) : bsum 0 add l = l.sum := by
  obtain ⟨h1, h2⟩ := bsum_iter add hadd 24 l hl
  unfold bsum
  generalize Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) 24 = r at h1 h2
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at h1 ⊢; exact h1
  · simp at h1 ⊢; exact h1
  · simp at h2
theorem sortedStrict_aux : ∀ (l : List Item) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun x _ ih lo => Nat.ble lo x.1 && ih (Nat.add x.1 1)) l) lo = true →
      (l.map Prod.fst).Pairwise (· < ·) ∧ ∀ x ∈ l, lo ≤ x.1
  | [], _, _ => by simp
  | x :: l, lo, h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : lo ≤ x.1 := Nat.ble_eq.mp h1
    obtain ⟨ih1, ih2⟩ := sortedStrict_aux l (Nat.add x.1 1) h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih1⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := ih2 y hy; rw [Nat.add_eq] at this; omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1'
      · have := ih2 y hy; rw [Nat.add_eq] at this; omega
theorem sortedStrict_pw {l : List Item} (h : sortedStrict l = true) : (l.map Prod.fst).Pairwise (· < ·) :=
  (sortedStrict_aux l 0 h).1
variable (ce : Cert) (bd : Base)
def clC : ℕ := Nat.div (Tsc ce) ce.Sloc
def cleC : ℕ := v2n (clC ce)
def cloC : ℕ := Nat.shiftRight (clC ce) (cleC ce)
def qC : ℕ := Nat.div ce.Sloc ce.Smom
def qeC : ℕ := v2n (qC ce)
def qoC : ℕ := Nat.shiftRight (qC ce) (qeC ce)
def cmC : ℕ := Nat.mul (clC ce) (qC ce)
def cmeC : ℕ := v2n (cmC ce)
def cmoC : ℕ := Nat.shiftRight (cmC ce) (cmeC ce)
noncomputable def evsC : List Ev :=
  fill (UC ce) (alignV (UC ce) (Xc ce 0)) (alignV (UC ce) (Xc ce 1)) (alignV (UC ce) (Xc ce 2))
    (alignV (UC ce) (Yc ce 0)) (alignV (UC ce) (Yc ce 1)) (alignV (UC ce) (Yc ce 2))
noncomputable def bpListC : List Item :=
  bpItemsFast (clC ce) (qC ce) (cloC ce) (cleC ce) (qoC ce) (qeC ce) (cmoC ce) (cmeC ce) (evsC ce)
noncomputable def BPC : ℤ := bsum 0 Int.add ((msortO OVB (bpListC ce)).map fun x =>
  Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))
noncomputable def EIC : ℕ :=
  Nat.add (bsum 0 Nat.add (eiKFast (clC ce) (qC ce) (evsC ce)))
    (Nat.add (Nat.mul (bsum 0 Nat.add ((msortAdd (eiLocFast (qoC ce) (qeC ce) (evsC ce))).map fun x =>
        Nat.shiftLeft x.2 x.1)) (clC ce))
      (Nat.mul (bsum 0 Nat.add (eiPureFast (evsC ce))) (cmC ce)))
noncomputable def finalOKWith (ce : Cert) (_outs : List (List Item)) : Bool :=
  Nat.ble ce.splits.length (Nat.shiftLeft 1 21)
noncomputable def finalOK (ce : Cert) : Bool := finalOKWith ce (ce.blocks.map (blockOut ce))
theorem finalOK_facts (hf : finalOK ce = true) : ce.splits.length ≤ 2 ^ 21 ∧ True := by
  have h := hf
  unfold finalOK finalOKWith at h
  exact ⟨by have := Nat.ble_eq.mp h; rwa [shiftLeft_one] at this, trivial⟩
theorem check_more_bp (hc : check ce = true) :
    sortedStrict ((UC ce).map fun e => (e.code, 0)) = true ∧
      sortedStrict (Xc ce 0) = true ∧ sortedStrict (Xc ce 1) = true ∧ sortedStrict (Xc ce 2) = true ∧
      sortedStrict (Yc ce 0) = true ∧ sortedStrict (Yc ce 1) = true ∧ sortedStrict (Yc ce 2) = true ∧
      Nat.beq (Nat.mod ce.Sloc ce.Smom) 0 = true ∧ Nat.beq (Nat.mod (Tsc ce) ce.Sloc) 0 = true ∧
      Nat.ble 1 (cmC ce) = true ∧
      (Nat.beq (Nat.shiftLeft (cmoC ce) (cmeC ce)) (cmC ce) &&
        Nat.beq (Nat.shiftLeft (cloC ce) (cleC ce)) (clC ce) &&
        Nat.beq (Nat.shiftLeft (qoC ce) (qeC ce)) (qC ce) &&
        (bpListC ce).all (fun it => Nat.ble (Int.natAbs (Int.subNatNat it.2 OVB)) (Nat.shiftLeft 1 2376))) = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2, ?_⟩
  have hb := h.1.1.1.1.1.1.1.2
  simp only [Bool.and_eq_true]
  exact hb
theorem UC_sorted (hc : check ce = true) : ((UC ce).map Ev.code).Pairwise (· < ·) := by
  have h := sortedStrict_pw (check_more_bp ce hc).1
  have e : ((UC ce).map fun e => (e.code, 0)).map Prod.fst = (UC ce).map Ev.code := by rw [List.map_map]; rfl
  rw [e] at h; exact h
theorem UC_nodup (hc : check ce = true) : ((UC ce).map Ev.code).Nodup := (UC_sorted ce hc).imp ne_of_lt
theorem UC_inj (hc : check ce = true) {e u : Ev} (he : e ∈ UC ce) (hu : u ∈ UC ce) (h : e.code = u.code) : e = u :=
  List.inj_on_of_nodup_map (UC_nodup ce hc) he hu h
theorem clq_eq (hc : check ce = true) (hs : StructOK ce) : clC ce * qC ce = cmS ce := by
  obtain ⟨-, -, -, -, -, -, -, h20, h21, -⟩ := check_more_bp ce hc
  have hd1 : ce.Sloc ∣ Tsc ce := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h21)
  have hd2 : ce.Smom ∣ ce.Sloc := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h20)
  have hp1 : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  have hp2 : 0 < ce.Sloc := hs.dims.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨b, hb⟩ := hd2
  unfold clC qC cmS
  rw [ndiv, ndiv, ndiv, ha, Nat.mul_div_cancel_left _ hp2, hb, Nat.mul_div_cancel_left _ hp1, mul_assoc,
    Nat.mul_div_cancel_left _ hp1, mul_comm]
theorem cmo_eq (hc : check ce = true) : cmoC ce * 2 ^ cmeC ce = clC ce * qC ce := by
  have h := (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.beq_eq.mp h.1.1.1
  rw [shl_eq] at h1
  rw [h1]; rfl
theorem clo_eq (hc : check ce = true) : cloC ce * 2 ^ cleC ce = clC ce := by
  have h := (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.beq_eq.mp h.1.1.2
  rwa [shl_eq] at h1
theorem qo_eq (hc : check ce = true) : qoC ce * 2 ^ qeC ce = qC ce := by
  have h := (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.beq_eq.mp h.1.2
  rwa [shl_eq] at h1
theorem bpList_bound (hc : check ce = true) : ∀ it ∈ bpListC ce, (ivO OVB it).natAbs ≤ 2 ^ 2376 := by
  have h := (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro it hit
  have h1 := Nat.ble_eq.mp (h.2 it hit)
  rw [shiftLeft_one, Int.subNatNat_eq_coe] at h1
  exact h1
theorem Tsc_pos_bp (hc : check ce = true) : 0 < Tsc ce := by
  have h := Nat.ble_eq.mp (check_more_bp ce hc).2.2.2.2.2.2.2.2.2.1
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  unfold cmC clC at h
  rw [hT, ndiv, Nat.zero_div, Nat.mul_eq, zero_mul] at h
  omega
def nval : List Item → ℕ → ℕ
  | [], _ => OV
  | x :: l, n => if x.1 = n then x.2 else nval l n
theorem nval_of_forall {l : List Item} {n : ℕ} (h : ∀ x ∈ l, x.1 ≠ n) : nval l n = OV := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [nval, if_neg (h x List.mem_cons_self)]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem valAt_zero_of_forall {l : List Item} {n : ℕ} (h : ∀ x ∈ l, x.1 ≠ n) : valAt l n = 0 := by
  unfold valAt
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simpa using h x hx)]
  rfl
theorem nval_sub {l : List Item} (hl : (l.map Prod.fst).Pairwise (· < ·)) (n : ℕ) :
    ((nval l n : ℕ) : ℤ) - (OV : ℤ) = valAt l n := by
  induction l with
  | nil => simp [nval, valAt]
  | cons x l ih =>
    rw [List.map_cons, List.pairwise_cons] at hl
    by_cases hx : x.1 = n
    · have h0 : valAt l n = 0 := valAt_zero_of_forall fun y hy => by
        have := hl.1 _ (List.mem_map_of_mem hy); omega
      simp only [nval, if_pos hx]
      unfold valAt at h0 ⊢
      rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.sum_cons, h0, add_zero]
      rfl
    · simp only [nval, if_neg hx]
      rw [ih hl.2]
      unfold valAt
      rw [List.filter_cons_of_neg (by simpa using hx)]
theorem alignV_nil' : ∀ U : List Ev, alignV U [] = U.map fun u => nval [] u.code
  | [] => rfl
  | u :: U => by
    show OV :: alignV U [] = _
    rw [alignV_nil' U]; rfl
theorem alignV_eq : ∀ (U : List Ev) (l : List Item), (U.map Ev.code).Pairwise (· < ·) →
    (l.map Prod.fst).Pairwise (· < ·) → alignOK U l = true → alignV U l = U.map fun u => nval l u.code
  | [], l, _, _, _ => rfl
  | u :: U, [], _, _, _ => alignV_nil' _
  | u :: U, x :: l, hU, hl, h => by
    have eV : alignV (u :: U) (x :: l) =
        cond (Nat.beq x.1 u.code) (x.2 :: alignV U l) (OV :: alignV U (x :: l)) := rfl
    have eO : alignOK (u :: U) (x :: l) =
        cond (Nat.beq x.1 u.code) (alignOK U l) (Nat.blt u.code x.1 && alignOK U (x :: l)) := rfl
    have hl' := hl
    rw [List.map_cons, List.pairwise_cons] at hU hl'
    rw [eV, List.map_cons]
    rw [eO] at h
    by_cases hx : x.1 = u.code
    · rw [show Nat.beq x.1 u.code = true from Nat.beq_eq.mpr hx, cond_true] at h ⊢
      rw [alignV_eq U l hU.2 hl'.2 h]
      congr 1
      · simp [nval, hx]
      · refine List.map_congr_left fun u' hu' => ?_
        have : u.code < u'.code := hU.1 _ (List.mem_map_of_mem hu')
        simp only [nval]; rw [if_neg (by omega)]
    · rw [show Nat.beq x.1 u.code = false from by
        rcases h' : Nat.beq x.1 u.code with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hx, cond_false] at h ⊢
      rw [Bool.and_eq_true] at h
      have hlt : u.code < x.1 := Nat.blt_eq.mp h.1
      rw [alignV_eq U (x :: l) hU.2 hl h.2]
      congr 1
      simp only [nval, if_neg hx]
      refine (nval_of_forall fun y hy => ?_).symm
      have := hl'.1 _ (List.mem_map_of_mem hy); omega
def withV (u : Ev) (a b c d e f : ℕ) : Ev :=
  ⟨u.code, u.cp, u.ma, u.ea, u.mb, u.eb, u.on, u.ot, u.k0, u.k1, u.k2, a, b, c, d, e, f, u.sp, u.g1c, u.g1m,
    u.g1e, u.g2c, u.g2m, u.g2e⟩
theorem fill_map (g0 g1 g2 g3 g4 g5 : Ev → ℕ) : ∀ U : List Ev,
    fill U (U.map g0) (U.map g1) (U.map g2) (U.map g3) (U.map g4) (U.map g5) =
      U.map fun u => withV u (g0 u) (g1 u) (g2 u) (g3 u) (g4 u) (g5 u)
  | [] => rfl
  | u :: U => by
    show withV u (g0 u) (g1 u) (g2 u) (g3 u) (g4 u) (g5 u) ::
      fill U (U.map g0) (U.map g1) (U.map g2) (U.map g3) (U.map g4) (U.map g5) = _
    rw [fill_map g0 g1 g2 g3 g4 g5 U]; rfl
def wv (u : Ev) : Ev := withV u (nval (Xc ce 0) u.code) (nval (Xc ce 1) u.code) (nval (Xc ce 2) u.code)
  (nval (Yc ce 0) u.code) (nval (Yc ce 1) u.code) (nval (Yc ce 2) u.code)
theorem evsC_eq (hc : check ce = true) : evsC ce = (UC ce).map (wv ce) := by
  obtain ⟨-, a0, a1, a2, b0, b1, b2, -⟩ := check_parts ce hc
  obtain ⟨-, s0, s1, s2, t0, t1, t2, -⟩ := check_more_bp ce hc
  have hU := UC_sorted ce hc
  unfold evsC
  rw [alignV_eq _ _ hU (sortedStrict_pw s0) a0, alignV_eq _ _ hU (sortedStrict_pw s1) a1,
    alignV_eq _ _ hU (sortedStrict_pw s2) a2, alignV_eq _ _ hU (sortedStrict_pw t0) b0,
    alignV_eq _ _ hU (sortedStrict_pw t1) b1, alignV_eq _ _ hU (sortedStrict_pw t2) b2, fill_map]
  rfl
theorem UC_cases {e : Ev} (he : e ∈ UC ce) :
    (∃ c ∈ cpsC ce, e.code = c.code ∧ e.cp = true ∧ e.on = c.on ∧ e.ot = c.ot ∧ e.k0 = c.k0 ∧ e.k1 = c.k1 ∧
      e.k2 = c.k2) ∨ (e.cp = false ∧ e.k0 = 0 ∧ e.k1 = 0 ∧ e.k2 = 0) := by
  rcases mergeEv_mem _ _ e he with h | h | ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem mergeEv_keep : ∀ (xs ys : List Ev), ∀ x ∈ xs, ∃ e ∈ mergeEv xs ys, e = x ∨ ∃ y, e = Ev.comb x y
  | [], ys, x, h => by simp at h
  | x :: xs, ys, z, hz => by
    induction ys with
    | nil => exact ⟨z, hz, Or.inl rfl⟩
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases hb : Nat.ble x.code y.code
      · obtain ⟨e, he, hc⟩ := ihy
        exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · cases he : Nat.beq x.code y.code
        · simp only [cond_false, cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨z, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_keep xs (y :: ys) z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
        · simp only [cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨Ev.comb z y, List.mem_cons_self, Or.inr ⟨y, rfl⟩⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_keep xs ys z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
theorem cps_nodup (hc : check ce = true) (hs : StructOK ce) : ((cpsC ce).map CPE.code).Nodup := by
  unfold cpsC
  rw [cpList_codes _ _ hs.orow]
  exact pairCodes_nodup _ (coordsOK_sorted' (check_coordsOK ce hc)) fun x hx => (hs.codes.2.1 x hx).lt_PM
theorem UC_cp_iff (hc : check ce = true) {u : Ev} (hu : u ∈ UC ce) : u.cp = true ↔ u.code ∈ cpCodes ce := by
  constructor
  · intro h
    rcases UC_cases ce hu with ⟨c, hc', hcode, -⟩ | ⟨h', -⟩
    · unfold cpCodes; rw [List.mem_toFinset, hcode]; exact List.mem_map_of_mem hc'
    · rw [h] at h'; exact absurd h' Bool.noConfusion
  · intro h
    unfold cpCodes at h
    rw [List.mem_toFinset] at h
    obtain ⟨c, hc', hcode⟩ := List.mem_map.mp h
    obtain ⟨e, he, h'⟩ := mergeEv_keep _ ((ce.splits).map (evSplit (ctC ce) (ntC ce))) (evCP c)
      (List.mem_map_of_mem hc')
    have heU : e ∈ UC ce := he
    have hpe : e.code = c.code ∧ e.cp = true := by
      rcases h' with rfl | ⟨y, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have := UC_inj ce hc heU hu (hpe.1.trans hcode)
    rw [← this]; exact hpe.2
def kF (c : ℕ) (e : Ev) : ℤ := if c = 0 then e.k0 else if c = 1 then e.k1 else e.k2
def xF (c : ℕ) (e : Ev) : ℕ := if c = 0 then e.x0 else if c = 1 then e.x1 else e.x2
def yF (c : ℕ) (e : Ev) : ℕ := if c = 0 then e.y0 else if c = 1 then e.y1 else e.y2
def Vev (cl q c : ℕ) (e : Ev) : ℤ := vval cl q (kF c e) (xF c e) (yF c e)
theorem filter_code_sum {l : List CPE} (hl : (l.map CPE.code).Nodup) {x : CPE} (hx : x ∈ l) (g : CPE → ℤ) :
    ((l.filter fun e => e.code = x.code).map g).sum = g x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
      rw [List.filter_eq_nil_iff.mpr (fun z hz => by
        simp only [decide_eq_true_eq]
        intro h; exact hl.1 (h ▸ List.mem_map_of_mem hz))]
      simp
    · have hne : y.code ≠ x.code := fun h => hl.1 (h ▸ List.mem_map_of_mem hx')
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hl.2 hx'
theorem kF_eq (hc : check ce = true) (hs : StructOK ce) {u : Ev} (hu : u ∈ UC ce) (c : ℕ) :
    kF c u = corrAt ce c u.code := by
  rcases UC_cases ce hu with ⟨x, hx, hcode, -, -, -, h0, h1, h2⟩ | ⟨hcp, h0, h1, h2⟩
  · unfold corrAt
    rw [hcode, filter_code_sum (cps_nodup ce hc hs) hx]
    unfold kF kOf; rw [h0, h1, h2]
  · have hn : u.code ∉ cpCodes ce := fun h => by
      have := (UC_cp_iff ce hc hu).mpr h; rw [hcp] at this; exact Bool.noConfusion this
    unfold corrAt
    rw [List.filter_eq_nil_iff.mpr (fun z hz => by
      simp only [decide_eq_true_eq]
      intro h; apply hn; unfold cpCodes; rw [List.mem_toFinset, ← h]; exact List.mem_map_of_mem hz)]
    unfold kF; rw [h0, h1, h2]; split_ifs <;> rfl
theorem vval_eq_sub (cl q : ℕ) (k : ℤ) (x y : ℕ) :
    vval cl q k x y = k - (cl : ℤ) * q * ((x : ℤ) - OV) - (cl : ℤ) * ((y : ℤ) - OV) := by
  unfold vval
  rw [Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
  show k - (cl : ℤ) * (((y : ℤ) - OV) + (q : ℤ) * ((x : ℤ) - OV)) = _
  ring
theorem Vev_wv (hc : check ce = true) (hs : StructOK ce) {u : Ev} (hu : u ∈ UC ce) {c : ℕ} (hc3 : c < 3) :
    Vev (clC ce) (qC ce) c (wv ce u) = Vc ce c u.code := by
  obtain ⟨-, s0, s1, s2, t0, t1, t2, -⟩ := check_more_bp ce hc
  have hk : kF c (wv ce u) = kF c u := rfl
  have hx : xF c (wv ce u) = nval (Xc ce c) u.code := by
    unfold xF wv withV
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rfl
  have hy : yF c (wv ce u) = nval (Yc ce c) u.code := by
    unfold yF wv withV
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rfl
  have hsX : ((Xc ce c).map Prod.fst).Pairwise (· < ·) := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact sortedStrict_pw s0
    · exact sortedStrict_pw s1
    · exact sortedStrict_pw s2
  have hsY : ((Yc ce c).map Prod.fst).Pairwise (· < ·) := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact sortedStrict_pw t0
    · exact sortedStrict_pw t1
    · exact sortedStrict_pw t2
  unfold Vev
  rw [vval_eq_sub, hk, hx, hy, kF_eq ce hc hs hu, nval_sub hsX, nval_sub hsY, Vc]
  have hq : ((clC ce : ℕ) : ℤ) * (qC ce : ℕ) = (cmS ce : ℕ) := by exact_mod_cast clq_eq ce hc hs
  rw [hq]
  rfl
theorem pure_facts {e : Ev} (h : e.pure = true) :
    e.y0 = OV ∧ e.y1 = OV ∧ e.y2 = OV ∧ e.k0 = 0 ∧ e.k1 = 0 ∧ e.k2 = 0 := by
  unfold Ev.pure at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h4),
    Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h5), Int.natAbs_eq_zero.mp (Nat.beq_eq.mp h6)⟩
theorem Vev_pure (cl q c : ℕ) {e : Ev} (h : e.pure = true) :
    Vev cl q c e = -(((cl * q : ℕ) : ℤ) * Int.subNatNat (xF c e) OV) := by
  obtain ⟨y0, y1, y2, k0, k1, k2⟩ := pure_facts h
  have hk : kF c e = 0 := by unfold kF; split_ifs <;> assumption
  have hy : yF c e = OV := by unfold yF; split_ifs <;> assumption
  unfold Vev
  rw [vval_eq_sub, hk, hy, Int.subNatNat_eq_coe]
  push_cast
  ring
theorem mergeEv_length : ∀ (xs ys : List Ev), (mergeEv xs ys).length ≤ xs.length + ys.length
  | [], ys => le_of_eq (by simp [show mergeEv [] ys = ys from rfl])
  | x :: xs, ys => by
    induction ys with
    | nil => simp [show mergeEv (x :: xs) [] = x :: xs from rfl]
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases Nat.ble x.code y.code
      · simp only [cond_false, List.length_cons] at ihy ⊢; omega
      · cases Nat.beq x.code y.code
        · simp only [cond_false, cond_true, List.length_cons]
          have := mergeEv_length xs (y :: ys); simp only [List.length_cons] at this; omega
        · simp only [cond_true, List.length_cons]
          have := mergeEv_length xs ys; omega
theorem cpRow_length (x : Coord) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ))
    (tail : List CPE), (cpRow x ks ys os tail).length ≤ ys.length + tail.length
  | [], ks, os, tail => le_of_eq (by simp [show cpRow x ks [] os tail = tail from rfl])
  | y :: ys, ks, [], tail => by
    rw [show cpRow x ks (y :: ys) [] tail = tail from rfl]; simp
  | y :: ys, [], o :: os, tail => by
    rw [show cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail from rfl]
    have := cpRow_length x ys [] os tail; simp only [List.length_cons]; omega
  | y :: ys, k :: ks, o :: os, tail => by
    rw [show cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail from rfl]
    have := cpRow_length x ys ks os tail; simp only [List.length_cons]; omega
theorem cpList_length : ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), (cpList cs ks).length ≤ cs.length * cs.length
  | [], ks => by simp [show cpList [] ks = [] from rfl]
  | x :: ys, ks => by
    rw [show cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) from rfl]
    have h1 := cpRow_length x (x :: ys) ks x.orow (cpList ys [])
    have h2 := cpList_length ys []
    simp only [List.length_cons] at h1 ⊢
    nlinarith
theorem coords_le_1000 (hs : StructOK ce) : ce.coords.length ≤ 1000 := by
  obtain ⟨hne, -, hmom, -, hn, -⟩ := hs.z0
  have hmem : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    cases h : ce.blocks with
    | nil => exact absurd h hne
    | cons b bs => simp
  rw [← hn]; exact (hs.mom _ hmem hmom).2.1
theorem evsC_length (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 21) :
    (evsC ce).length ≤ 2 ^ 22 := by
  rw [evsC_eq ce hc, List.length_map]
  have h1 := mergeEv_length ((cpsC ce).map evCP) (ce.splits.map (evSplit (ctC ce) (ntC ce)))
  have h2 := cpList_length ce.coords (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq)
  have h3 := coords_le_1000 ce hs
  have h4 : ce.coords.length * ce.coords.length ≤ 1000 * 1000 := Nat.mul_le_mul h3 h3
  simp only [List.length_map] at h1
  have h5 : (UC ce).length ≤ (cpsC ce).length + ce.splits.length := h1
  unfold cpsC at h5
  norm_num at hsp ⊢
  omega
theorem bp_imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem bp_iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem bp_isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem ivO_toNat (k : ℕ) (w : ℤ) (hw : w.natAbs ≤ OVB) :
    ivO OVB (k, Int.toNat (Int.add w (Int.ofNat OVB))) = w := by
  have h0 : (0 : ℤ) ≤ Int.add w (Int.ofNat OVB) := by
    show (0 : ℤ) ≤ w + (OVB : ℤ)
    omega
  unfold ivO
  dsimp only
  rw [Int.toNat_of_nonneg h0]
  show w + (OVB : ℤ) - OVB = w
  ring
theorem ivO_toNat_of_le (k : ℕ) (m : ℤ)
    (h : (ivO OVB (k, Int.toNat (Int.add m (Int.ofNat OVB)))).natAbs ≤ 2 ^ 2376) :
    ivO OVB (k, Int.toNat (Int.add m (Int.ofNat OVB))) = m := by
  have hOVB : OVB = 2 ^ 2400 := by unfold OVB; exact shiftLeft_one _
  unfold ivO at h ⊢; dsimp only at h ⊢
  have hpos : (0 : ℤ) ≤ m + OVB := by
    by_contra hneg
    have h0 : Int.toNat (Int.add m (Int.ofNat OVB)) = 0 :=
      Int.toNat_eq_zero.mpr (by show m + (OVB : ℤ) ≤ 0; omega)
    have hlt : (2 : ℕ) ^ 2376 < 2 ^ 2400 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    rw [h0, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, hOVB] at h
    omega
  rw [show Int.add m (Int.ofNat OVB) = m + OVB from rfl, Int.toNat_of_nonneg hpos]
  ring
theorem kF_zero (e : Ev) : kF 0 e = e.k0 := by unfold kF; rw [if_pos rfl]
theorem kF_one (e : Ev) : kF 1 e = e.k1 := by
  unfold kF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem kF_two (e : Ev) : kF 2 e = e.k2 := by
  unfold kF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]
theorem xF_zero (e : Ev) : xF 0 e = e.x0 := by unfold xF; rw [if_pos rfl]
theorem xF_one (e : Ev) : xF 1 e = e.x1 := by
  unfold xF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem xF_two (e : Ev) : xF 2 e = e.x2 := by
  unfold xF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]
theorem yF_zero (e : Ev) : yF 0 e = e.y0 := by unfold yF; rw [if_pos rfl]
theorem yF_one (e : Ev) : yF 1 e = e.y1 := by
  unfold yF; rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
theorem yF_two (e : Ev) : yF 2 e = e.y2 := by
  unfold yF; rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), if_neg (by norm_num : (2 : ℕ) ≠ 1)]
theorem Vev_zero (cl q : ℕ) (e : Ev) : Vev cl q 0 e = vval cl q e.k0 e.x0 e.y0 := by
  unfold Vev; rw [kF_zero, xF_zero, yF_zero]
theorem Vev_one (cl q : ℕ) (e : Ev) : Vev cl q 1 e = vval cl q e.k1 e.x1 e.y1 := by
  unfold Vev; rw [kF_one, xF_one, yF_one]
theorem Vev_two (cl q : ℕ) (e : Ev) : Vev cl q 2 e = vval cl q e.k2 e.x2 e.y2 := by
  unfold Vev; rw [kF_two, xF_two, yF_two]
theorem bpItemsFast_sound (cl q clo cle qo qe cmo cme : ℕ)
    (hcm : cmo * 2 ^ cme = cl * q) (hcl : clo * 2 ^ cle = cl) (hq : qo * 2 ^ qe = q) :
    ∀ (evs : List Ev),
      (∀ it ∈ bpItemsFast cl q clo cle qo qe cmo cme evs, (ivO OVB it).natAbs ≤ 2 ^ 2376) →
      lfO OVB (fun n => (2 : ℤ) ^ n) (bpItemsFast cl q clo cle qo qe cmo cme evs) =
        (evs.map fun e => if e.cp then Vev cl q 2 e * e.on * 2 ^ e.ot else 0).sum ∧
      (bpItemsFast cl q clo cle qo qe cmo cme evs).length ≤ evs.length
  | [], _ => by simp [bpItemsFast]
  | e :: evs, hbd => by
    have hrec : bpItemsFast cl q clo cle qo qe cmo cme (e :: evs) =
        cond (e.cp && !Nat.beq (Int.natAbs e.on) 0)
          (cond e.pure
            (cond (Nat.beq e.x2 OV) (bpItemsFast cl q clo cle qo qe cmo cme evs)
              ((Nat.add e.ot cme, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on) (Int.ofNat OVB))) ::
                bpItemsFast cl q clo cle qo qe cmo cme evs))
            (cond (noK e)
              (let us := uvalS qo qe e.x2 e.y2
               let un := strip64I us.1
               cond (Nat.beq (Int.natAbs un.1) 0) (bpItemsFast cl q clo cle qo qe cmo cme evs)
                 (let m := Int.mul (Int.neg (Int.mul (Int.ofNat clo) un.1)) e.on
                  (Nat.add (Nat.add e.ot cle) (Nat.add us.2 un.2), Int.toNat (Int.add m (Int.ofNat OVB))) ::
                    bpItemsFast cl q clo cle qo qe cmo cme evs))
              (let vn := strip64I (vval cl q e.k2 e.x2 e.y2)
               cond (Nat.beq (Int.natAbs vn.1) 0) (bpItemsFast cl q clo cle qo qe cmo cme evs)
                 ((Nat.add e.ot vn.2, Int.toNat (Int.add (Int.mul vn.1 e.on) (Int.ofNat OVB))) ::
                   bpItemsFast cl q clo cle qo qe cmo cme evs))))
          (bpItemsFast cl q clo cle qo qe cmo cme evs) := rfl
    rw [hrec] at hbd ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons]
    cases hcp : e.cp
    · simp only [hcp, Bool.false_and, Bool.cond_false] at hbd ⊢
      obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs hbd
      exact ⟨by simp [h1], by omega⟩
    · simp only [hcp, Bool.true_and, ite_true] at hbd ⊢
      cases hon : Nat.beq (Int.natAbs e.on) 0
      · simp only [hon, Bool.not_false, Bool.cond_true] at hbd ⊢
        cases hp : e.pure
        · simp only [hp, Bool.cond_false] at hbd ⊢
          cases hnk : noK e
          · simp only [hnk, Bool.cond_false] at hbd ⊢
            set vn := strip64I (vval cl q e.k2 e.x2 e.y2) with hvn
            have hvne : vn.1 * (2 : ℤ) ^ vn.2 = Vev cl q 2 e := by
              rw [hvn, strip64I_eq, Vev_two]
            cases hv0 : Nat.beq (Int.natAbs vn.1) 0
            · simp only [hv0, Bool.cond_false] at hbd ⊢
              have hhead := ivO_toNat_of_le _ _ (hbd _ List.mem_cons_self)
              obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs
                (fun it hit => hbd it (List.mem_cons_of_mem _ hit))
              refine ⟨?_, by simp only [List.length_cons]; omega⟩
              rw [lfO_cons, hhead, h1, bp_imul, Nat.add_eq, pow_add]
              linear_combination e.on * (2 : ℤ) ^ e.ot * hvne
            · simp only [hv0, Bool.cond_true] at hbd ⊢
              obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs hbd
              have hvz : Vev cl q 2 e = 0 := by
                rw [← hvne, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp hv0), zero_mul]
              exact ⟨by rw [h1, hvz]; simp, by omega⟩
          · simp only [hnk, Bool.cond_true] at hbd ⊢
            set us := uvalS qo qe e.x2 e.y2 with hus
            set un := strip64I us.1 with hun
            have hk2 : e.k2 = 0 := (noK_facts hnk).2.2
            have hV : Vev cl q 2 e = -(cl : ℤ) * (un.1 * (2 : ℤ) ^ (us.2 + un.2)) := by
              rw [Vev_two, vval_eq_sub, hk2]
              have hu := uvalS_eq qo qe e.x2 e.y2
              rw [← hus, hq] at hu
              have hst := strip64I_eq us.1
              rw [← hun] at hst
              have hu' : un.1 * (2 : ℤ) ^ (us.2 + un.2) = ((e.y2 : ℤ) - OV) + (q : ℤ) * ((e.x2 : ℤ) - OV) := by
                rw [pow_add, show un.1 * ((2 : ℤ) ^ us.2 * (2 : ℤ) ^ un.2) = (un.1 * (2 : ℤ) ^ un.2) * (2 : ℤ) ^ us.2 by ring,
                  hst, hu]
              rw [hu']; ring
            cases hu0 : Nat.beq (Int.natAbs un.1) 0
            · simp only [hu0, Bool.cond_false] at hbd ⊢
              have hhead := ivO_toNat_of_le _ _ (hbd _ List.mem_cons_self)
              obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs
                (fun it hit => hbd it (List.mem_cons_of_mem _ hit))
              refine ⟨?_, by simp only [List.length_cons]; omega⟩
              rw [lfO_cons, hhead, h1, hV]
              have hcl' : (clo : ℤ) * (2 : ℤ) ^ cle = (cl : ℤ) := by exact_mod_cast hcl
              show (-((clo : ℤ) * un.1) * e.on) * (2 : ℤ) ^ (e.ot + cle + (us.2 + un.2)) + _ = _
              rw [pow_add, pow_add]
              linear_combination -(un.1 * (2 : ℤ) ^ (us.2 + un.2) * e.on * (2 : ℤ) ^ e.ot) * hcl'
            · simp only [hu0, Bool.cond_true] at hbd ⊢
              obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs hbd
              have hvz : Vev cl q 2 e = 0 := by
                rw [hV, Int.natAbs_eq_zero.mp (Nat.beq_eq.mp hu0), zero_mul, mul_zero]
              exact ⟨by rw [h1, hvz]; simp, by omega⟩
        · simp only [hp, Bool.cond_true] at hbd ⊢
          cases hx2 : Nat.beq e.x2 OV
          · simp only [hx2, Bool.cond_false] at hbd ⊢
            have hhead := ivO_toNat_of_le _ _ (hbd _ List.mem_cons_self)
            obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs
              (fun it hit => hbd it (List.mem_cons_of_mem _ hit))
            refine ⟨?_, by simp only [List.length_cons]; omega⟩
            rw [lfO_cons, hhead, h1, Vev_pure cl q 2 hp, xF_two, bp_imul, bp_imul,
              Int.ofNat_eq_natCast, Nat.add_eq, pow_add, Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
            have hcm' : (cmo : ℤ) * (2 : ℤ) ^ cme = ((cl * q : ℕ) : ℤ) := by exact_mod_cast hcm
            linear_combination ((OV : ℤ) - e.x2) * e.on * (2 : ℤ) ^ e.ot * hcm'
          · simp only [hx2, Bool.cond_true] at hbd ⊢
            obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs hbd
            have hvz : Vev cl q 2 e = 0 := by
              rw [Vev_pure cl q 2 hp, xF_two, Nat.beq_eq.mp hx2, Int.subNatNat_eq_coe, sub_self, mul_zero, neg_zero]
            exact ⟨by rw [h1, hvz]; simp, by omega⟩
      · simp only [hon, Bool.not_true, Bool.cond_false] at hbd ⊢
        obtain ⟨h1, h2⟩ := bpItemsFast_sound cl q clo cle qo qe cmo cme hcm hcl hq evs hbd
        have hon0 : e.on = 0 := Int.natAbs_eq_zero.mp (Nat.beq_eq.mp hon)
        exact ⟨by rw [h1, hon0]; simp, by omega⟩
theorem mergeEv_cpSum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) :
    ∀ (xs ys : List Ev), (∀ x ∈ xs, x.cp = true) → (∀ y ∈ ys, y.cp = false) →
      ((mergeEv xs ys).map fun e => if e.cp then F e.code e.on e.ot else 0).sum =
        (xs.map fun e => if e.cp then F e.code e.on e.ot else 0).sum
  | [], ys, _, hy => by
    rw [show mergeEv [] ys = ys from rfl]
    simp only [List.map_nil, List.sum_nil]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hz
    rw [hy y hy']; rfl
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      have hx0 := hx x List.mem_cons_self
      have hy0 := hy y List.mem_cons_self
      cases Nat.ble x.code y.code
      · rw [cond_false, List.map_cons, List.sum_cons, ihy fun z hz => hy z (List.mem_cons_of_mem _ hz), hy0]
        simp
      · cases Nat.beq x.code y.code
        · rw [cond_true, cond_false, List.map_cons, List.sum_cons,
            mergeEv_cpSum F xs (y :: ys) (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy, List.map_cons,
            List.sum_cons]
        · rw [cond_true, cond_true, List.map_cons, List.sum_cons,
            mergeEv_cpSum F xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
              (fun z hz => hy z (List.mem_cons_of_mem _ hz)), List.map_cons, List.sum_cons]
          have h1 : (Ev.comb x y).cp = true := by simp [Ev.comb, hx0]
          have h2 : (Ev.comb x y).code = x.code := rfl
          have h3 : (Ev.comb x y).on = x.on := by simp [Ev.comb, hx0]
          have h4 : (Ev.comb x y).ot = x.ot := by simp [Ev.comb, hx0]
          rw [h1, h2, h3, h4, hx0]
theorem cpRow_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) (x : Coord) :
    ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE), os.length = ys.length →
      ((cpRow x ks ys os tail).map fun c => F c.code c.on c.ot).sum =
        (∑ j : Fin ys.length, F (pc x.code (ys.get j).code) (lget (0, 0) os j).1 (lget (0, 0) os j).2) +
          (tail.map fun c => F c.code c.on c.ot).sum
  | [], ks, os, tail, _ => by simp [Fin.sum_univ_zero, show cpRow x ks [] os tail = tail from rfl]
  | y :: ys, ks, [], tail, h => by simp at h
  | y :: ys, ks, o :: os, tail, h => by
    have e : ((cpRow x ks (y :: ys) (o :: os) tail).map fun c => F c.code c.on c.ot) =
        F (pc x.code y.code) o.1 o.2 :: ((cpRow x ks.tail ys os tail).map fun c => F c.code c.on c.ot) := by
      cases ks <;> rfl
    rw [e, List.sum_cons, cpRow_sum F x ys ks.tail os tail (by simpa using h)]
    show _ = (∑ j : Fin (ys.length + 1), F (pc x.code ((y :: ys).get j).code) (lget (0, 0) (o :: os) j).1
      (lget (0, 0) (o :: os) j).2) + _
    rw [Fin.sum_univ_succ, add_assoc]
    rfl
theorem cpList_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℤ → ℕ → M) :
    ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), OrowOK cs = true →
      ((cpList cs ks).map fun c => F c.code c.on c.ot).sum =
        ∑ a : Fin cs.length, ∑ b : Fin cs.length, if a ≤ b then
          F (pc (cs.get a).code (cs.get b).code) (lget (0, 0) (cs.get a).orow ((b : ℕ) - a)).1
            (lget (0, 0) (cs.get a).orow ((b : ℕ) - a)).2 else 0
  | [], ks, _ => by rw [show cpList [] ks = [] from rfl]; simp [Fin.sum_univ_zero]
  | x :: ys, ks, h => by
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [show cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) from rfl,
      cpRow_sum F x (x :: ys) ks x.orow _ (by rw [h.1]; rfl), cpList_sum F ys [] h.2]
    show _ = ∑ a : Fin (ys.length + 1), ∑ b : Fin (ys.length + 1), if a ≤ b then
      F (pc ((x :: ys).get a).code ((x :: ys).get b).code) (lget (0, 0) ((x :: ys).get a).orow ((b : ℕ) - a)).1
        (lget (0, 0) ((x :: ys).get a).orow ((b : ℕ) - a)).2 else 0
    rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (a.succ ≤ (0 : Fin (ys.length + 1))) := by
      rw [Fin.le_def]; simp
    rw [if_neg h0, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.succ_le_succ_iff, Fin.val_succ, Nat.add_sub_add_right]
    rfl
theorem wv_cp (u : Ev) : (wv ce u).cp = u.cp := rfl
theorem wv_on (u : Ev) : (wv ce u).on = u.on := rfl
theorem wv_ot (u : Ev) : (wv ce u).ot = u.ot := rfl
theorem wv_bnd (u : Ev) : (wv ce u).bnd = u.bnd := by unfold Ev.bnd; rfl
theorem BPC_eq (hc : check ce = true) (hs : StructOK ce) (hf : finalOK ce = true) :
    BPC ce = ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, if a ≤ b then
      Vc ce 2 (cpc ce a b) * (lget (0, 0) (ce.coords.get a).orow ((b : ℕ) - a)).1 *
        2 ^ (lget (0, 0) (ce.coords.get a).orow ((b : ℕ) - a)).2 else 0 := by
  obtain ⟨hsp, -⟩ := finalOK_facts ce hf
  have hlen := evsC_length ce hc hs hsp
  have hOVB : OVB = 2 ^ 2400 := by unfold OVB; exact shiftLeft_one _
  have hbp := bpList_bound ce hc
  obtain ⟨hbpLf, hbpLen⟩ := bpItemsFast_sound (clC ce) (qC ce) (cloC ce) (cleC ce) (qoC ce) (qeC ce) (cmoC ce) (cmeC ce)
    (cmo_eq ce hc) (clo_eq ce hc) (qo_eq ce hc) (evsC ce) hbp
  have hlen24 : (bpListC ce).length ≤ 2 ^ 24 := by
    have : (evsC ce).length ≤ 2 ^ 24 := hlen.trans (by norm_num)
    exact hbpLen.trans this
  have hmass : massO OVB (bpListC ce) ≤ OVB := by
    unfold massO
    have h2 := List.sum_le_card_nsmul ((bpListC ce).map fun x => (ivO OVB x).natAbs)
      (2 ^ 2376) (by intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hbp it hit)
    rw [List.length_map, smul_eq_mul] at h2
    calc _ ≤ (bpListC ce).length * 2 ^ 2376 := h2
      _ ≤ 2 ^ 24 * 2 ^ 2376 := Nat.mul_le_mul_right _ hlen24
      _ = OVB := by rw [hOVB, ← pow_add]
  obtain ⟨hlf, hlen'⟩ := msortO_lf (O := OVB) (fun n => (2 : ℤ) ^ n) _ hmass
  have s1 : BPC ce = lfO OVB (fun n => (2 : ℤ) ^ n) (msortO OVB (bpListC ce)) := by
    unfold BPC
    rw [bsum_eq_sum (α := ℤ) Int.add (fun _ _ => rfl) _ (by rw [List.length_map]; exact hlen'.trans hlen24)]
    unfold lfO
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [bp_imul, Int.subNatNat_eq_coe, shiftLeft_one, Int.ofNat_eq_natCast]
    unfold ivO
    push_cast
    rfl
  have s2 : lfO OVB (fun n => (2 : ℤ) ^ n) (bpListC ce) =
      ((UC ce).map fun u => if u.cp then Vc ce 2 u.code * u.on * 2 ^ u.ot else 0).sum := by
    rw [bpListC, hbpLf, evsC_eq ce hc, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp]
    rw [Vev_wv ce hc hs hu (by norm_num : 2 < 3), wv_cp, wv_on, wv_ot]
  have s3 : ((UC ce).map fun u => if u.cp then Vc ce 2 u.code * u.on * 2 ^ u.ot else 0).sum =
      ((cpsC ce).map fun c => Vc ce 2 c.code * c.on * 2 ^ c.ot).sum := by
    have := mergeEv_cpSum (fun n o t => Vc ce 2 n * o * 2 ^ t) ((cpsC ce).map evCP)
      (ce.splits.map (evSplit (ctC ce) (ntC ce)))
      (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; rfl)
      (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl)
    refine this.trans ?_
    rw [List.map_map]
    rfl
  rw [s1, hlf, s2, s3]
  unfold cpsC
  rw [cpList_sum (fun n o t => Vc ce 2 n * o * 2 ^ t) ce.coords _ hs.orow]
  rfl
theorem BP_eq_of (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (BPC ce : ℝ) / ((Tsc ce : ℝ) * ce.QO) =
      ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
        if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0 := by
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos_bp ce hc
  have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
  rw [BPC_eq ce hc hs hf]
  push_cast
  rw [Finset.sum_div]
  show _ = ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length,
    if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [hm.oval a b hab, sW]
    field_simp
  · exact zero_div _
theorem absSum_neg_mul (cp : Bool) (m : ℕ) (a b c : ℤ) :
    absSum cp (-((m : ℤ) * a)) (-((m : ℤ) * b)) (-((m : ℤ) * c)) = absSum cp a b c * m := by
  have h1 : ∀ x y : ℤ, Int.natAbs (Int.sub (-((m : ℤ) * x)) (-((m : ℤ) * y))) = Int.natAbs (Int.sub x y) * m := by
    intro x y
    have : Int.sub (-((m : ℤ) * x)) (-((m : ℤ) * y)) = -((m : ℤ) * Int.sub x y) := by
      rw [bp_isub, bp_isub]; ring
    rw [this, Int.natAbs_neg, Int.natAbs_mul, mul_comm]
    simp
  have h2 : ∀ x : ℤ, Int.natAbs (-((m : ℤ) * x)) = Int.natAbs x * m := by
    intro x; rw [Int.natAbs_neg, Int.natAbs_mul, mul_comm]; simp
  unfold absSum
  cases cp
  · simp only [cond_false, Nat.add_eq, h2]; ring
  · simp only [cond_true, Nat.add_eq, h1]; ring
theorem valAdd_strip_cons (d : ℤ × ℕ) (b : ℕ) (tail : List Item) :
    let n := strip64N (Int.natAbs d.1)
    let L := cond (Nat.beq n.1 0) tail ((Nat.add d.2 n.2, Nat.mul n.1 b) :: tail)
    valAdd L = Int.natAbs (d.1 * (2 : ℤ) ^ d.2) * b + valAdd tail ∧ L.length ≤ tail.length + 1 := by
  dsimp only
  set n := strip64N (Int.natAbs d.1) with hn
  have hne : n.1 * 2 ^ n.2 = d.1.natAbs := by rw [hn]; exact strip64N_eq d.1.natAbs
  have hda : (d.1 * (2 : ℤ) ^ d.2).natAbs = d.1.natAbs * 2 ^ d.2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  cases h0 : Nat.beq n.1 0
  · simp only [Bool.cond_false, valAdd_cons, Nat.add_eq, Nat.mul_eq, List.length_cons]
    refine ⟨?_, le_rfl⟩
    rw [hda, ← hne, pow_add]; ring
  · simp only [Bool.cond_true]
    have hz : d.1.natAbs = 0 := by rw [← hne, Nat.beq_eq.mp h0, zero_mul]
    rw [hda, hz, zero_mul, zero_mul, zero_add]
    exact ⟨rfl, Nat.le_succ _⟩
theorem eiFast_sound (cl q qo qe : ℕ) (hq : qo * 2 ^ qe = q) :
    ∀ (evs : List Ev),
      (eiKFast cl q evs).sum + valAdd (eiLocFast qo qe evs) * cl + (eiPureFast evs).sum * (cl * q) =
        (evs.map fun e => absSum e.cp (Vev cl q 0 e) (Vev cl q 1 e) (Vev cl q 2 e) * e.bnd).sum ∧
      (eiKFast cl q evs).length ≤ evs.length ∧
      (eiLocFast qo qe evs).length ≤ 3 * evs.length ∧
      (eiPureFast evs).length ≤ evs.length
  | [] => by simp [eiKFast, eiLocFast, eiPureFast]
  | e :: evs => by
    obtain ⟨ihS, ihK, ihL, ihP⟩ := eiFast_sound cl q qo qe hq evs
    have hK : eiKFast cl q (e :: evs) = cond e.pure (eiKFast cl q evs)
        (cond (noK e) (eiKFast cl q evs)
          (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd ::
            eiKFast cl q evs)) := rfl
    have hP : eiPureFast (e :: evs) = cond e.pure
        (Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd :: eiPureFast evs) (eiPureFast evs) := rfl
    have hL : eiLocFast qo qe (e :: evs) = cond e.pure (eiLocFast qo qe evs)
        (cond (noK e)
          (let b := e.bnd
           let u0 := uvalS qo qe e.x0 e.y0
           let u1 := uvalS qo qe e.x1 e.y1
           let u2 := uvalS qo qe e.x2 e.y2
           cond e.cp
             (let d0 := subS u0 u2; let n0 := strip64N (Int.natAbs d0.1)
              let d1 := subS u1 u2; let n1 := strip64N (Int.natAbs d1.1)
              let t1 := cond (Nat.beq n1.1 0) (eiLocFast qo qe evs) ((Nat.add d1.2 n1.2, Nat.mul n1.1 b) :: eiLocFast qo qe evs)
              cond (Nat.beq n0.1 0) t1 ((Nat.add d0.2 n0.2, Nat.mul n0.1 b) :: t1))
             (let n0 := strip64N (Int.natAbs u0.1)
              let n1 := strip64N (Int.natAbs u1.1)
              let n2 := strip64N (Int.natAbs u2.1)
              let t2 := cond (Nat.beq n2.1 0) (eiLocFast qo qe evs) ((Nat.add u2.2 n2.2, Nat.mul n2.1 b) :: eiLocFast qo qe evs)
              let t1 := cond (Nat.beq n1.1 0) t2 ((Nat.add u1.2 n1.2, Nat.mul n1.1 b) :: t2)
              cond (Nat.beq n0.1 0) t1 ((Nat.add u0.2 n0.2, Nat.mul n0.1 b) :: t1)))
          (eiLocFast qo qe evs)) := rfl
    rw [hK, hP, hL, List.map_cons, List.sum_cons, List.length_cons]
    cases hp : e.pure
    · simp only [Bool.cond_false]
      cases hnk : noK e
      · simp only [Bool.cond_false, List.sum_cons, List.length_cons, Nat.mul_eq]
        rw [Vev_zero, Vev_one, Vev_two]
        exact ⟨by linarith, by omega, by omega, by omega⟩
      · simp only [Bool.cond_true]
        obtain ⟨hk0, hk1, hk2⟩ := noK_facts hnk
        have hu0 : (uvalS qo qe e.x0 e.y0).1 * (2 : ℤ) ^ (uvalS qo qe e.x0 e.y0).2 =
            ((e.y0 : ℤ) - OV) + (q : ℤ) * ((e.x0 : ℤ) - OV) := by rw [uvalS_eq, hq]
        have hu1 : (uvalS qo qe e.x1 e.y1).1 * (2 : ℤ) ^ (uvalS qo qe e.x1 e.y1).2 =
            ((e.y1 : ℤ) - OV) + (q : ℤ) * ((e.x1 : ℤ) - OV) := by rw [uvalS_eq, hq]
        have hu2 : (uvalS qo qe e.x2 e.y2).1 * (2 : ℤ) ^ (uvalS qo qe e.x2 e.y2).2 =
            ((e.y2 : ℤ) - OV) + (q : ℤ) * ((e.x2 : ℤ) - OV) := by rw [uvalS_eq, hq]
        have hv0 : Vev cl q 0 e = -((cl : ℤ) * ((uvalS qo qe e.x0 e.y0).1 * (2 : ℤ) ^ (uvalS qo qe e.x0 e.y0).2)) := by
          rw [Vev_zero, vval_eq_sub, hk0, hu0]; ring
        have hv1 : Vev cl q 1 e = -((cl : ℤ) * ((uvalS qo qe e.x1 e.y1).1 * (2 : ℤ) ^ (uvalS qo qe e.x1 e.y1).2)) := by
          rw [Vev_one, vval_eq_sub, hk1, hu1]; ring
        have hv2 : Vev cl q 2 e = -((cl : ℤ) * ((uvalS qo qe e.x2 e.y2).1 * (2 : ℤ) ^ (uvalS qo qe e.x2 e.y2).2)) := by
          rw [Vev_two, vval_eq_sub, hk2, hu2]; ring
        rw [hv0, hv1, hv2, absSum_neg_mul]
        cases hcp : e.cp
        · simp only [Bool.cond_false]
          obtain ⟨h2v, h2l⟩ := valAdd_strip_cons (uvalS qo qe e.x2 e.y2) e.bnd (eiLocFast qo qe evs)
          obtain ⟨h1v, h1l⟩ := valAdd_strip_cons (uvalS qo qe e.x1 e.y1) e.bnd
            (let u2 := uvalS qo qe e.x2 e.y2; let n2 := strip64N (Int.natAbs u2.1)
             cond (Nat.beq n2.1 0) (eiLocFast qo qe evs) ((Nat.add u2.2 n2.2, Nat.mul n2.1 e.bnd) :: eiLocFast qo qe evs))
          obtain ⟨h0v, h0l⟩ := valAdd_strip_cons (uvalS qo qe e.x0 e.y0) e.bnd
            (let u1 := uvalS qo qe e.x1 e.y1; let n1 := strip64N (Int.natAbs u1.1)
             let u2 := uvalS qo qe e.x2 e.y2; let n2 := strip64N (Int.natAbs u2.1)
             let t2 := cond (Nat.beq n2.1 0) (eiLocFast qo qe evs) ((Nat.add u2.2 n2.2, Nat.mul n2.1 e.bnd) :: eiLocFast qo qe evs)
             cond (Nat.beq n1.1 0) t2 ((Nat.add u1.2 n1.2, Nat.mul n1.1 e.bnd) :: t2))
          refine ⟨?_, by omega, by dsimp only at h0l h1l h2l ⊢; omega, by omega⟩
          dsimp only at h0v h1v h2v ⊢
          rw [h0v, h1v, h2v, ← ihS]
          unfold absSum; simp only [Bool.cond_false, Nat.add_eq]
          ring
        · simp only [Bool.cond_true]
          obtain ⟨h1v, h1l⟩ := valAdd_strip_cons (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)) e.bnd (eiLocFast qo qe evs)
          obtain ⟨h0v, h0l⟩ := valAdd_strip_cons (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)) e.bnd
            (let d1 := subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2); let n1 := strip64N (Int.natAbs d1.1)
             cond (Nat.beq n1.1 0) (eiLocFast qo qe evs) ((Nat.add d1.2 n1.2, Nat.mul n1.1 e.bnd) :: eiLocFast qo qe evs))
          refine ⟨?_, by omega, by dsimp only at h0l h1l ⊢; omega, by omega⟩
          dsimp only at h0v h1v ⊢
          rw [h0v, h1v, subS_eq, subS_eq, ← ihS]
          unfold absSum; simp only [Bool.cond_true, Nat.add_eq, bp_isub]
          ring
    · simp only [Bool.cond_true, List.sum_cons, List.length_cons, Nat.mul_eq]
      rw [Vev_pure cl q 0 hp, Vev_pure cl q 1 hp, Vev_pure cl q 2 hp, xF_zero, xF_one, xF_two]
      have e0 : Int.subNatNat e.x0 OV = mval e.x0 := rfl
      have e1 : Int.subNatNat e.x1 OV = mval e.x1 := rfl
      have e2 : Int.subNatNat e.x2 OV = mval e.x2 := rfl
      rw [e0, e1, e2, absSum_neg_mul]
      exact ⟨by linarith, by omega, by omega, by omega⟩
theorem EIC_eq (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 21) :
    EIC ce = ((UC ce).map fun u => absSum u.cp (Vc ce 0 u.code) (Vc ce 1 u.code) (Vc ce 2 u.code) * u.bnd).sum := by
  have hlen := evsC_length ce hc hs hsp
  obtain ⟨hS, hK, hL, hP⟩ := eiFast_sound (clC ce) (qC ce) (qoC ce) (qeC ce) (qo_eq ce hc) (evsC ce)
  obtain ⟨hmV, hmL⟩ := msortAdd_val (eiLocFast (qoC ce) (qeC ce) (evsC ce))
  have hK24 : (eiKFast (clC ce) (qC ce) (evsC ce)).length ≤ 2 ^ 24 := by omega
  have hL24 : ((msortAdd (eiLocFast (qoC ce) (qeC ce) (evsC ce))).map fun x => Nat.shiftLeft x.2 x.1).length ≤ 2 ^ 24 := by
    rw [List.length_map]; omega
  have hP24 : (eiPureFast (evsC ce)).length ≤ 2 ^ 24 := by omega
  unfold EIC
  rw [bsum_eq_sum (α := ℕ) Nat.add (fun _ _ => rfl) _ hK24,
    bsum_eq_sum (α := ℕ) Nat.add (fun _ _ => rfl) _ hL24,
    bsum_eq_sum (α := ℕ) Nat.add (fun _ _ => rfl) _ hP24]
  have hsh : ((msortAdd (eiLocFast (qoC ce) (qeC ce) (evsC ce))).map fun x => Nat.shiftLeft x.2 x.1).sum =
      valAdd (msortAdd (eiLocFast (qoC ce) (qeC ce) (evsC ce))) := by
    unfold valAdd
    congr 1
    refine List.map_congr_left fun x _ => shl_eq x.2 x.1
  rw [hsh, hmV]
  show (eiKFast (clC ce) (qC ce) (evsC ce)).sum +
      (valAdd (eiLocFast (qoC ce) (qeC ce) (evsC ce)) * clC ce + (eiPureFast (evsC ce)).sum * cmC ce) = _
  rw [← add_assoc, show cmC ce = clC ce * qC ce from rfl, hS, evsC_eq ce hc, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp]
  rw [Vev_wv ce hc hs hu (by norm_num : 0 < 3), Vev_wv ce hc hs hu (by norm_num : 1 < 3),
    Vev_wv ce hc hs hu (by norm_num : 2 < 3), wv_cp, wv_bnd]
theorem absSum_real (cp : Bool) (a b c : ℤ) : ((absSum cp a b c : ℕ) : ℝ) =
    if cp then |(a : ℝ) - c| + |(b : ℝ) - c| else |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| := by
  unfold absSum
  cases cp
  · simp only [cond_false, Nat.add_eq, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  · simp only [cond_true, Nat.add_eq, if_true, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, bp_isub,
      Int.cast_sub]
theorem Vc_off_codes {n : ℕ} (hn : n ∉ codesC ce) {c : ℕ} (hc3 : c < 3) : Vc ce c n = 0 := by
  have hcorr : corrAt ce c n = 0 := by
    unfold corrAt
    rw [List.filter_eq_nil_iff.mpr fun e he => by
      simp only [decide_eq_true_eq]
      intro h; apply hn; unfold codesC; rw [List.mem_toFinset]
      exact List.mem_append_right _ (h ▸ List.mem_map_of_mem he)]
    rfl
  have hmem : ∀ x : Item, x ∈ Xc ce c ∨ x ∈ Yc ce c → x.1 ∈ codesC ce := by
    intro x hx
    unfold codesC; rw [List.mem_toFinset]; apply List.mem_append_left; apply List.mem_map_of_mem
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rcases hx with hx | hx <;> simp [hx]
  have hX : valAt (Xc ce c) n = 0 := valAt_zero_of_forall fun x hx h => hn (h ▸ hmem x (Or.inl hx))
  have hY : valAt (Yc ce c) n = 0 := valAt_zero_of_forall fun x hx h => hn (h ▸ hmem x (Or.inr hx))
  unfold Vc; rw [hcorr, hX, hY]; simp
theorem kapN_off_codes {n : ℕ} (hn : n ∉ codesC ce) (c : ℕ) (hc3 : c < 3) : kapN ce c n = 0 := by
  have hcp : n ∉ cpCodes ce := fun h => hn (cpCodes_sub ce h)
  unfold kapN; rw [if_neg hcp, Vc_off_codes ce hn hc3, Int.cast_zero, sub_zero, zero_div]
theorem kap_sum (hT : (0 : ℝ) < Tsc ce) (n : ℕ) :
    ∑ c : Fin 3, |kapN ce c n| = (if n ∈ cpCodes ce then |(Vc ce 0 n : ℝ) - Vc ce 2 n| + |(Vc ce 1 n : ℝ) - Vc ce 2 n|
      else |(Vc ce 0 n : ℝ)| + |(Vc ce 1 n : ℝ)| + |(Vc ce 2 n : ℝ)|) / Tsc ce := by
  rw [Fin.sum_univ_three]
  unfold kapN
  have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [e0, e1, e2, abs_div, abs_div, abs_div, abs_of_pos hT]
  split_ifs
  · rw [sub_self, abs_zero]; ring
  · simp only [sub_zero]; ring
theorem BW_nonneg (c : Fin 3) (t : Sym2 K24) : 0 ≤ BW ce c t := by
  unfold BW
  split_ifs
  · unfold bndE; positivity
  · exact le_rfl
theorem kap_lhs (hc : check ce = true) (hs : StructOK ce) (c : Fin 3) :
    ((kapW ce c).sum fun t k => |k| * BW ce c t) = ∑ n ∈ codesC ce, |kapN ce c n| * BW ce 0 (dp n) := by
  have hinj : ∀ n ∈ codesC ce, ∀ m ∈ codesC ce, dp n = dp m → n = m := fun n hn m hm h =>
    dp_injOn (codes_props ce hc hs n hn).1 (codes_props ce hc hs m hm).1 h
  have hval : ∀ n ∈ codesC ce, kapW ce c (dp n) = kapN ce c n := by
    intro n hn
    unfold kapW
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single n]
    · rw [Finsupp.single_eq_same]
    · intro m hm hmn; rw [Finsupp.single_apply, if_neg]; intro h; exact hmn (hinj m hm n hn h)
    · intro h; exact absurd hn h
  rw [Finsupp.sum_of_support_subset (kapW ce c) (s := (codesC ce).image dp) (fun t ht => by
    obtain ⟨n, hn, rfl⟩ := support_sub ce c ht
    exact Finset.mem_image_of_mem _ hn) _ (fun _ _ => by simp)]
  rw [Finset.sum_image (fun n hn m hm h => hinj n hn m hm h)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hval n hn]; rfl
theorem bp_list_sum_div {α : Type*} (L : List α) (f : α → ℝ) (D : ℝ) :
    (L.map f).sum / D = (L.map fun u => f u / D).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [add_div, ih]
theorem EI_ge_of (hc : check ce = true) (hs : StructOK ce) (hsp : ce.splits.length ≤ 2 ^ 21) :
    ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) ≤ (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) := by
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos_bp ce hc
  let H : ℕ → ℝ := fun n => (∑ c : Fin 3, |kapN ce c n|) * BW ce 0 (dp n)
  have hH0 : ∀ n, 0 ≤ H n := fun n =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (BW_nonneg ce 0 _)
  have hA : ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) = ∑ n ∈ codesC ce, H n := by
    simp only [kap_lhs ce hc hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    show _ = (∑ c : Fin 3, |kapN ce c n|) * BW ce 0 (dp n)
    rw [Finset.sum_mul]
  have hsub : codesC ce ⊆ ((UC ce).map Ev.code).toFinset := fun n hn => by
    obtain ⟨-, e, he, rfl⟩ := codes_props ce hc hs n hn
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he
  have hC : ∀ u ∈ UC ce, H u.code ≤ (∑ c : Fin 3, |kapN ce c u.code|) * bndE u := by
    intro u hu
    by_cases hn : u.code ∈ codesC ce
    · have hP := (codes_props ce hc hs _ hn).1
      have h : ∃ e ∈ UC ce, dp e.code = dp u.code ∧ PSmall 45 e.code := ⟨u, hu, rfl, hP⟩
      have hb : BW ce 0 (dp u.code) = bndE u := by
        unfold BW; rw [dif_pos h]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
        rw [UC_inj ce hc h1 hu (dp_injOn h3 hP h2)]
      show (∑ c : Fin 3, |kapN ce c u.code|) * BW ce 0 (dp u.code) ≤ _
      rw [hb]
    · have h0 : ∑ c : Fin 3, |kapN ce c u.code| = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [kapN_off_codes ce hn c c.2, abs_zero]
      show (∑ c : Fin 3, |kapN ce c u.code|) * BW ce 0 (dp u.code) ≤ _
      rw [h0, zero_mul, zero_mul]
  have hD : (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) =
      ((UC ce).map fun u => (∑ c : Fin 3, |kapN ce c u.code|) * bndE u).sum := by
    rw [EIC_eq ce hc hs hsp, Nat.cast_list_sum, List.map_map, bp_list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp]
    rw [kap_sum ce hT, Nat.cast_mul, absSum_real]
    unfold bndE
    have hcp := UC_cp_iff ce hc hu
    rcases hu' : u.cp with _ | _
    · have hn : u.code ∉ cpCodes ce := fun h => by have := hcp.mpr h; rw [hu'] at this; exact Bool.noConfusion this
      rw [if_neg hn]
      simp only [Bool.false_eq_true, if_false]
      field_simp
    · have hn : u.code ∈ cpCodes ce := hcp.mp hu'
      rw [if_pos hn]
      simp only [if_true]
      field_simp
  rw [hA, hD]
  calc ∑ n ∈ codesC ce, H n ≤ ∑ n ∈ ((UC ce).map Ev.code).toFinset, H n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hH0 n
    _ = (((UC ce).map Ev.code).map H).sum := List.sum_toFinset _ (UC_nodup ce hc)
    _ ≤ ((UC ce).map fun u => (∑ c : Fin 3, |kapN ce c u.code|) * bndE u).sum := by
        rw [List.map_map]
        exact List.sum_le_sum fun u hu => hC u hu
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundBP
section Src_Distinct67_MarkedPF_SoundFinal
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
variable (ce : Cert) (bd : Base)
def D1C : ℕ := Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64)
noncomputable def trC : ℤ := trN2 ce.coords.length ce.y1m ce.LN ce.DN
theorem check_final (hc : check ce = true) :
    Int.mul 1715120912444453 (Int.ofNat (Nat.mul (Nat.mul (D1C ce) (Tsc ce)) (Nat.shiftLeft ce.QO EB))) ≤
      Int.mul 2000000000000000 (Int.sub (Int.add (Int.mul (trC ce) (Int.ofNat (Nat.mul (Tsc ce) (Nat.shiftLeft ce.QO EB))))
        (Int.mul (BPC ce) (Int.ofNat (Nat.shiftLeft (D1C ce) EB))))
        (Int.ofNat (Nat.mul (EIC ce) (Nat.mul (D1C ce) ce.QO)))) := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2
theorem check_cm (hc : check ce = true) : 1 ≤ cmC ce := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact Nat.ble_eq.mp h.1.1.1.1.1.1.1.1.2
theorem Tsc_pos (hc : check ce = true) : 0 < Tsc ce := by
  have h := check_cm ce hc
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  unfold cmC clC at h
  rw [hT, ndiv, Nat.zero_div, Nat.mul_eq, zero_mul] at h
  omega
theorem tr_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) :
    (trC ce : ℝ) / (D1C ce : ℝ) = ∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b :=
  tr_eq_of ce bd hc hs hm hs.lnb
theorem BP_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (BPC ce : ℝ) / ((Tsc ce : ℝ) * ce.QO) =
      ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
        if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0 :=
  BP_eq_of ce bd hc hs hm hf
theorem EI_ge (hc : check ce = true) (hs : StructOK ce) (hf : finalOK ce = true) :
    ∑ c, ((kapW ce c).sum fun t k => |k| * BW ce c t) ≤ (EIC ce : ℝ) / ((Tsc ce : ℝ) * 2 ^ EB) :=
  EI_ge_of ce hc hs (finalOK_facts ce hf).1
theorem frac_ineq {tr BP EI D1 T QO E : ℝ} (hD1 : 0 < D1) (hT : 0 < T) (hQO : 0 < QO) (hE : 0 < E)
    (h : 1715120912444453 * (D1 * T * (QO * E)) ≤ 2000000000000000 * (tr * (T * (QO * E)) + BP * (D1 * E) - EI * (D1 * QO))) :
    (1715120912444453 / 2000000000000000 : ℝ) ≤ tr / D1 + BP / (T * QO) - EI / (T * E) := by
  have e : tr / D1 + BP / (T * QO) - EI / (T * E) =
      (tr * (T * (QO * E)) + BP * (D1 * E) - EI * (D1 * QO)) / (D1 * T * (QO * E)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith
theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem final_ineq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (hf : finalOK ce = true) :
    (1715120912444453 / 2000000000000000 : ℝ) ≤ betaW ce bd - ∑ c, (kapW ce c).sum fun t k => |k| * BW ce c t := by
  have h := check_final ce hc
  have hT : (0 : ℝ) < Tsc ce := by exact_mod_cast Tsc_pos ce hc
  have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
  have hD1n : 0 < D1C ce := by
    have h1 : 0 < ce.QD := hs.dims.2.2.2.2.2.2.2.2.1
    have h2 : 0 < ce.QL := hs.dims.2.2.2.2.2.2.2.1
    unfold D1C
    rw [Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, shiftLeft_one]
    positivity
  have hD1 : (0 : ℝ) < D1C ce := by exact_mod_cast hD1n
  have hE : (0 : ℝ) < 2 ^ EB := by positivity
  have hR : (1715120912444453 : ℝ) * ((D1C ce : ℝ) * Tsc ce * (ce.QO * 2 ^ EB)) ≤
      2000000000000000 * ((trC ce : ℝ) * (Tsc ce * (ce.QO * 2 ^ EB)) + (BPC ce : ℝ) * ((D1C ce : ℝ) * 2 ^ EB) -
        (EIC ce : ℝ) * ((D1C ce : ℝ) * ce.QO)) := by
    have h' := (Int.cast_le (R := ℝ)).mpr h
    simp only [imul, iadd, isub, Int.ofNat_eq_natCast, Nat.mul_eq, shl_eq] at h'
    push_cast at h'
    linarith
  have key := frac_ineq hD1 hT hQO hE hR
  rw [betaW, ← tr_eq ce bd hc hs hm, ← BP_eq ce bd hc hs hm hf]
  have hE' := EI_ge ce hc hs hf
  linarith
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundFinal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

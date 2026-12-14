/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Plain
import Submission.Marked.Checker
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_Digits
open Finset
namespace Distinct67.MarkedPF
def dg (B x k : ℕ) : ℕ := x / B ^ k % B
theorem sum_digits_lt {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (j : ℕ) (hc : ∀ i < j, c i < B) :
    ∑ i ∈ range j, c i * B ^ i < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 : c j + 1 ≤ B := hc j (by omega)
    have h3 : (c j + 1) * B ^ j ≤ B * B ^ j := Nat.mul_le_mul_right _ h2
    nlinarith [h3]
theorem dg_sum {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (L j : ℕ) (hj : j < L) (hc : ∀ i < L, c i < B) :
    dg B (∑ i ∈ range L, c i * B ^ i) j = c j := by
  unfold dg
  obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
  rw [sum_range_add, sum_range_succ']
  have hlow := sum_digits_lt hB c j (fun i hi => hc i (by omega))
  have e : ∑ x ∈ range m, c (j + (x + 1)) * B ^ (j + (x + 1)) + c (j + 0) * B ^ (j + 0) =
      B ^ j * (c j + B * ∑ x ∈ range m, c (j + (x + 1)) * B ^ x) := by
    rw [mul_add, mul_sum, mul_sum, add_comm]
    simp only [add_zero]
    congr 1
    · ring
    · refine sum_congr rfl fun x _ => ?_
      rw [pow_add, pow_succ]; ring
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j (by omega))]
theorem eq_sum_dg {B : ℕ} (hB : 0 < B) (n x : ℕ) (hx : x < B ^ n) :
    x = ∑ k ∈ range n, dg B x k * B ^ k := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx]
  | succ n ih =>
    rw [sum_range_succ']
    have hq : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at hx
    have h := ih (x / B) hq
    have e : ∀ k, dg B x (k + 1) = dg B (x / B) k := by
      intro k; unfold dg; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e, pow_succ]
    have : ∑ k ∈ range n, dg B (x / B) k * (B ^ k * B) = B * ∑ k ∈ range n, dg B (x / B) k * B ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this, ← h]
    simp only [dg, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x B
    linarith
theorem dg_eq_zero {B : ℕ} (hB : 0 < B) {n x : ℕ} (hx : x < B ^ n) {k : ℕ} (hk : n ≤ k) : dg B x k = 0 := by
  unfold dg
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hB hk)), Nat.zero_mod]
theorem mul_rev_eq (B n : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k)) =
      ∑ d ∈ range (2 * n), (∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d),
        a p.1 * b p.2) * B ^ d := by
  rw [sum_mul_sum, ← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + (n - 1 - p.2)) (t := range (2 * n))]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [← hp.2, pow_add]; ring
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_range]; omega
theorem kron_dot {B : ℕ} (hB : 0 < B) (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ)
    (hc : ∀ d < 2 * n, ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B) :
    dg B ((∑ i ∈ range n, a i * B ^ i) * (∑ k ∈ range n, b k * B ^ (n - 1 - k))) (n - 1) =
      ∑ i ∈ range n, a i * b i := by
  rw [mul_rev_eq, dg_sum hB _ _ _ (by omega) hc, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_eq_single i]
  · rw [if_pos (by omega)]
  · intro k hk hki
    rw [mem_range] at hk
    rw [if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr hi) h
theorem conv_lt {B n M : ℕ} (a b : ℕ → ℕ) (ha : ∀ i < n, a i ≤ M) (hb : ∀ k < n, b k ≤ M) (h : n * (M * M) < B)
    (d : ℕ) : ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), a p.1 * b p.2 < B := by
  refine lt_of_le_of_lt ?_ h
  have hcard : ((range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d)).card ≤ n := by
    calc _ ≤ (range n).card := by
          refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
          · rw [coe_filter] at hp
            exact (mem_product.mp hp.1).2
          · rw [coe_filter] at hp hq
            obtain ⟨hp1, hp2⟩ := hp
            obtain ⟨hq1, hq2⟩ := hq
            rw [mem_product, mem_range, mem_range] at hp1 hq1
            simp only at h
            ext <;> omega
      _ = n := card_range n
  calc _ ≤ ∑ _p ∈ (range n ×ˢ range n).filter (fun p => p.1 + (n - 1 - p.2) = d), M * M := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_filter, mem_product, mem_range, mem_range] at hp
        exact Nat.mul_le_mul (ha _ hp.1.1) (hb _ hp.1.2)
    _ ≤ n * (M * M) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_Digits
section Src_Distinct67_MarkedPF_SoundList
namespace Distinct67.MarkedPF
def iv (x : Item) : ℤ := (x.2 : ℤ) - (OV : ℤ)
def lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) : R := (l.map fun x => ((iv x : ℤ) : R) * f x.1).sum
def mass (l : List Item) : ℕ := (l.map fun x => (iv x).natAbs).sum
section Basic
variable {R : Type*} [CommRing R] (f : ℕ → R)
@[simp] theorem lf_nil : lf f [] = 0 := rfl
@[simp] theorem lf_cons (x : Item) (l : List Item) : lf f (x :: l) = ((iv x : ℤ) : R) * f x.1 + lf f l := by
  simp [lf]
@[simp] theorem lf_append (l l' : List Item) : lf f (l ++ l') = lf f l + lf f l' := by
  simp [lf]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (x : Item) (l : List Item) : mass (x :: l) = (iv x).natAbs + mass l := by
  simp [mass]
@[simp] theorem mass_append (l l' : List Item) : mass (l ++ l') = mass l + mass l' := by
  simp [mass]
theorem natAbs_le_mass {x : Item} {l : List Item} (h : x ∈ l) : (iv x).natAbs ≤ mass l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega
end Basic
theorem merge_nil (ys : List Item) : merge [] ys = ys := rfl
theorem merge_cons_nil (x : Item) (xs : List Item) : merge (x :: xs) [] = x :: xs := rfl
theorem merge_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    merge (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) OV) :: merge xs ys) (x :: merge xs (y :: ys)))
      (y :: merge (x :: xs) ys) := rfl
theorem iv_comb (c a b : ℕ) (h : (iv (0, a)).natAbs + (iv (0, b)).natAbs ≤ OV) :
    iv (c, Nat.sub (Nat.add a b) OV) = iv (0, a) + iv (0, b) := by
  unfold iv at *
  dsimp only at *
  have e : Nat.sub (Nat.add a b) OV = a + b - OV := rfl
  rw [e]
  generalize OV = O at *
  omega
theorem merge_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (xs ys : List Item), mass xs + mass ys ≤ OV →
      lf f (merge xs ys) = lf f xs + lf f ys ∧ mass (merge xs ys) ≤ mass xs + mass ys
  | [], ys, _ => by simp [merge_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [merge_cons_nil]
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx := natAbs_le_mass (List.mem_cons_self (a := x) (l := xs))
      have hy := natAbs_le_mass (List.mem_cons_self (a := y) (l := ys))
      simp only [mass_cons] at h hx hy
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2⟩ := merge_lf f xs ys (by omega)
          have hc : iv (x.1, Nat.sub (Nat.add x.2 y.2) OV) = iv x + iv y := iv_comb x.1 x.2 y.2 (by
            unfold iv at *; dsimp only at *; omega)
          refine ⟨?_, ?_⟩
          · rw [lf_cons, hc, h1]; simp only [lf_cons, heq]; push_cast; ring
          · rw [mass_cons, hc, mass_cons, mass_cons]
            have := Int.natAbs_add_le (iv x) (iv y)
            omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2⟩ := merge_lf f xs (y :: ys) (by rw [mass_cons]; omega)
          refine ⟨?_, ?_⟩
          · simp only [lf_cons, h1]; ring
          · simp only [mass_cons] at h2 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2⟩ := ihy (by rw [mass_cons]; omega)
        refine ⟨?_, ?_⟩
        · simp only [lf_cons] at h1 ⊢; rw [h1]; ring
        · simp only [mass_cons] at h2 ⊢; omega
theorem merge_codes (P : ℕ → Prop) :
    ∀ (xs ys : List Item), (∀ x ∈ xs, P x.1) → (∀ y ∈ ys, P y.1) → ∀ z ∈ merge xs ys, P z.1
  | [], ys, _, hy => by simpa [merge_nil] using hy
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => simpa [merge_cons_nil] using hx
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hx0 : P x.1 := hx x (List.mem_cons_self)
      have hy0 : P y.1 := hy y (List.mem_cons_self)
      have hxs : ∀ z ∈ xs, P z.1 := fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hys : ∀ z ∈ ys, P z.1 := fun z hz => hy z (List.mem_cons_of_mem _ hz)
      have ih1 := merge_codes P xs ys hxs hys
      have ih2 := merge_codes P xs (y :: ys) hxs hy
      have ih3 := ihy hys
      cases Nat.ble x.1 y.1 <;> cases Nat.beq x.1 y.1 <;>
        simp only [cond_true, cond_false, List.forall_mem_cons] <;>
        first
        | exact ⟨hy0, ih3⟩
        | exact ⟨hx0, ih2⟩
        | exact ⟨hx0, ih1⟩
def lfs {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) : R := (ls.map (lf f)).sum
def masss (ls : List (List Item)) : ℕ := (ls.map mass).sum
@[simp] theorem lfs_nil {R : Type*} [CommRing R] (f : ℕ → R) : lfs f [] = 0 := rfl
@[simp] theorem lfs_cons {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (ls : List (List Item)) :
    lfs f (l :: ls) = lf f l + lfs f ls := by simp [lfs]
@[simp] theorem masss_nil : masss [] = 0 := rfl
@[simp] theorem masss_cons (l : List Item) (ls : List (List Item)) : masss (l :: ls) = mass l + masss ls := by
  simp [masss]
noncomputable def mpAux (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => merge a l :: ih none) o) ls
theorem mergePairs_eq (ls : List (List Item)) : mergePairs ls = mpAux ls none := rfl
def optL (o : Option (List Item)) : List (List Item) := o.elim [] fun a => [a]
theorem mpAux_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masss (optL o) + masss ls ≤ OV →
      lfs f (mpAux ls o) = lfs f (optL o) + lfs f ls ∧ masss (mpAux ls o) ≤ masss (optL o) + masss ls
  | [], none, _ => by simp [mpAux, optL]
  | [], some a, _ => by simp [mpAux, optL]
  | l :: ls, none, h => by
    have := mpAux_lf f ls (some l) (by simpa [optL] using h)
    simpa [mpAux, optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masss_cons, masss_nil, add_zero] at h
    obtain ⟨h1, h2⟩ := merge_lf f a l (by omega)
    obtain ⟨h3, h4⟩ := mpAux_lf f ls none (by simp [optL]; omega)
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfs_cons, lfs_nil, masss_cons, masss_nil, zero_add, add_zero] at h3 h4 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; ring
    · omega
theorem mergePairs_lf {R : Type*} [CommRing R] (f : ℕ → R) (ls : List (List Item)) (h : masss ls ≤ OV) :
    lfs f (mergePairs ls) = lfs f ls ∧ masss (mergePairs ls) ≤ masss ls := by
  have := mpAux_lf f ls none (by simpa [optL] using h)
  simpa [mergePairs_eq, optL] using this
theorem sortR_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ (k : ℕ) (ls : List (List Item)), masss ls ≤ OV →
      lfs f (sortR k ls) = lfs f ls ∧ masss (sortR k ls) ≤ masss ls
  | 0, ls, _ => ⟨rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2⟩ := mergePairs_lf f ls h
    obtain ⟨h3, h4⟩ := sortR_lf f k (mergePairs ls) (h2.trans h)
    exact ⟨(show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h3.trans h1,
      (show sortR (k + 1) ls = sortR k (mergePairs ls) from rfl) ▸ h4.trans h2⟩
theorem singles_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lfs f (singles l) = lf f l ∧ masss (singles l) = mass l
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2⟩ := singles_lf f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfs_cons, masss_cons, h1, h2]
    simp
theorem flat_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ ls : List (List Item), lf f (flat ls) = lfs f ls ∧ mass (flat ls) = masss ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := flat_lf f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lf_append, mass_append, h1, h2]
    simp
theorem dropZero_lf {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ l : List Item, lf f (dropZero l) = lf f l ∧ mass (dropZero l) = mass l
  | [] => by simp [dropZero]
  | x :: l => by
    obtain ⟨h1, h2⟩ := dropZero_lf f l
    have e : dropZero (x :: l) = cond (Nat.beq x.2 OV) (dropZero l) (x :: dropZero l) := rfl
    rw [e]
    by_cases hx : x.2 = OV
    · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true, h1, h2]
      have : iv x = 0 := by unfold iv; rw [hx]; ring
      simp [this]
    · rw [show Nat.beq x.2 OV = false from by
        rcases h' : Nat.beq x.2 OV with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hx, cond_false]
      simp [h1, h2]
theorem msort_lf {R : Type*} [CommRing R] (f : ℕ → R) (l : List Item) (h : mass l ≤ OV) :
    lf f (msort l) = lf f l ∧ mass (msort l) ≤ mass l := by
  obtain ⟨s1, s2⟩ := singles_lf f l
  obtain ⟨r1, r2⟩ := sortR_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2⟩ := flat_lf f (sortR 20 (singles l))
  obtain ⟨d1, d2⟩ := dropZero_lf f (flat (sortR 20 (singles l)))
  unfold msort
  refine ⟨?_, ?_⟩
  · rw [d1, f1, r1, s1]
  · rw [d2, f2]; omega
theorem mpAux_codes (P : ℕ → Prop) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), (∀ l ∈ optL o, ∀ x ∈ l, P x.1) →
      (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ mpAux ls o, ∀ x ∈ l, P x.1
  | [], none, _, _ => by simp [mpAux]
  | [], some a, ho, _ => by simpa [mpAux, optL] using ho
  | l :: ls, none, _, hl => by
    have := mpAux_codes P ls (some l) (by simpa [optL] using hl l List.mem_cons_self)
      (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    simpa [mpAux] using this
  | l :: ls, some a, ho, hl => by
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact merge_codes P a l (by simpa [optL] using ho) (hl l List.mem_cons_self)
    · exact mpAux_codes P ls none (by simp [optL]) (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) l' hl'
theorem sortR_codes (P : ℕ → Prop) :
    ∀ (k : ℕ) (ls : List (List Item)), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ l ∈ sortR k ls, ∀ x ∈ l, P x.1
  | 0, _, h => h
  | k + 1, ls, h => sortR_codes P k (mergePairs ls) (mpAux_codes P ls none (by simp [optL]) h)
theorem singles_codes (P : ℕ → Prop) :
    ∀ l : List Item, (∀ x ∈ l, P x.1) → ∀ l' ∈ singles l, ∀ x ∈ l', P x.1
  | [], _ => by simp [singles]
  | x :: l, h => by
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e]
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · simpa using h x List.mem_cons_self
    · exact singles_codes P l (fun y hy => h y (List.mem_cons_of_mem _ hy)) l' hl'
theorem flat_codes (P : ℕ → Prop) :
    ∀ ls : List (List Item), (∀ l ∈ ls, ∀ x ∈ l, P x.1) → ∀ x ∈ flat ls, P x.1
  | [], _ => by simp [flat]
  | l :: ls, h => by
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h l List.mem_cons_self x hx
    · exact flat_codes P ls (fun l' h' => h l' (List.mem_cons_of_mem _ h')) x hx
theorem dropZero_sub : ∀ l : List Item, ∀ x ∈ dropZero l, x ∈ l
  | [] => by simp [dropZero]
  | y :: l => by
    have e : dropZero (y :: l) = cond (Nat.beq y.2 OV) (dropZero l) (y :: dropZero l) := rfl
    rw [e]
    intro x hx
    cases h : Nat.beq y.2 OV
    · rw [h, cond_false] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropZero_sub l x hx)
    · rw [h, cond_true] at hx
      exact List.mem_cons_of_mem _ (dropZero_sub l x hx)
theorem msort_codes (P : ℕ → Prop) (l : List Item) (h : ∀ x ∈ l, P x.1) : ∀ x ∈ msort l, P x.1 := by
  intro x hx
  unfold msort at hx
  exact flat_codes P _ (sortR_codes P 20 _ (singles_codes P l h)) x (dropZero_sub _ x hx)
noncomputable def selB (c : Nat) (l : Bool) (b : Block) : Bool :=
  Nat.beq b.cls c && Kind.rec (motive := fun _ => Bool) (!l) l b.kind
noncomputable def selOuts (c : Nat) (l : Bool) : List Block → List (List Item) → List (List Item)
  | b :: bs, o :: os => if selB c l b then o :: selOuts c l bs os else selOuts c l bs os
  | _, _ => []
theorem classList_nil_left (c : Nat) (l : Bool) (outs : List (List Item)) : classList c l [] outs = [] := rfl
theorem classList_cons_nil (c : Nat) (l : Bool) (b : Block) (bs : List Block) :
    classList c l (b :: bs) [] = [] := rfl
theorem classList_cons_cons (c : Nat) (l : Bool) (b : Block) (bs : List Block) (o : List Item)
    (os : List (List Item)) :
    classList c l (b :: bs) (o :: os) = cond (selB c l b) (merge o (classList c l bs os)) (classList c l bs os) :=
  rfl
theorem classList_lf {R : Type*} [CommRing R] (f : ℕ → R) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), masss outs ≤ OV →
      lf f (classList c l bs outs) = lfs f (selOuts c l bs outs) ∧
        mass (classList c l bs outs) ≤ masss (selOuts c l bs outs)
  | [], outs, _ => by cases outs <;> simp [classList_nil_left, selOuts]
  | b :: bs, [], _ => by simp [classList_cons_nil, selOuts]
  | b :: bs, o :: os, h => by
    rw [masss_cons] at h
    obtain ⟨h1, h2⟩ := classList_lf f c l bs os (by omega)
    have hsel : masss (selOuts c l bs os) ≤ masss os := by
      clear h1 h2 h
      induction bs generalizing os with
      | nil => simp [selOuts]
      | cons b' bs ih =>
        cases os with
        | nil => simp [selOuts]
        | cons o' os =>
          simp only [selOuts]
          split_ifs
          · simp only [masss_cons]; have := ih os; omega
          · simp only [masss_cons]; have := ih os; omega
    rw [classList_cons_cons]
    simp only [selOuts]
    cases hb : selB c l b
    · simp only [cond_false, Bool.false_eq_true, if_false]
      exact ⟨h1, h2⟩
    · simp only [cond_true, if_true]
      obtain ⟨h3, h4⟩ := merge_lf f o (classList c l bs os) (by omega)
      refine ⟨?_, ?_⟩
      · rw [h3, h1, lfs_cons]
      · rw [masss_cons]; omega
theorem classList_codes (P : ℕ → Prop) (c : Nat) (l : Bool) :
    ∀ (bs : List Block) (outs : List (List Item)), (∀ o ∈ outs, ∀ x ∈ o, P x.1) →
      ∀ x ∈ classList c l bs outs, P x.1
  | [], outs, _ => by cases outs <;> simp [classList_nil_left]
  | b :: bs, [], _ => by simp [classList_cons_nil]
  | b :: bs, o :: os, h => by
    rw [classList_cons_cons]
    have ih := classList_codes P c l bs os (fun o' h' => h o' (List.mem_cons_of_mem _ h'))
    cases selB c l b
    · exact ih
    · exact merge_codes P o _ (h o List.mem_cons_self) ih
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundList
section Src_Distinct67_MarkedPF_SoundCode
open Finset
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
abbrev K24 := Fin 28 →₀ ℕ
noncomputable def kd (n : ℕ) : K24 := Finsupp.equivFunOnFinite.symm fun i => dg 257 n i
@[simp] theorem kd_apply (n : ℕ) (i : Fin 28) : kd n i = dg 257 n i := rfl
def enc (K : K24) : ℕ := ∑ i : Fin 28, K i * 257 ^ (i : ℕ)
noncomputable def dp (n : ℕ) : Sym2 K24 := s(kd (n % PM), kd (n / PM))
def Small (d n : ℕ) : Prop := n < 257 ^ 28 ∧ ∀ i : Fin 28, kd n i ≤ d
instance (d n : ℕ) : Decidable (Small d n) :=
  decidable_of_iff (n < 257 ^ 28 ∧ ∀ i : Fin 28, dg 257 n i ≤ d) Iff.rfl
theorem enc_eq_range (K : K24) :
    enc K = ∑ i ∈ range 28, (if h : i < 28 then K ⟨i, h⟩ else 0) * 257 ^ i := by
  unfold enc
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
theorem kd_enc (K : K24) (hK : ∀ i, K i < 257) : kd (enc K) = K := by
  ext i
  rw [kd_apply, enc_eq_range, dg_sum (by norm_num) _ 28 i i.2]
  · rw [dif_pos i.2]
  · intro j hj; rw [dif_pos hj]; exact hK _
theorem enc_lt (K : K24) (hK : ∀ i, K i < 257) : enc K < 257 ^ 28 := by
  rw [enc_eq_range]
  refine sum_digits_lt (by norm_num) _ 28 fun j hj => ?_
  rw [dif_pos hj]; exact hK _
theorem enc_kd {n : ℕ} (hn : n < 257 ^ 28) : enc (kd n) = n := by
  rw [enc_eq_range]
  conv_rhs => rw [eq_sum_dg (by norm_num) 28 n hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos (mem_range.mp hi), kd_apply]
theorem kd_lt (n : ℕ) (i : Fin 28) : kd n i < 257 := by
  rw [kd_apply]; exact Nat.mod_lt _ (by norm_num)
theorem enc_add (K K' : K24) : enc (K + K') = enc K + enc K' := by
  unfold enc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, add_mul]
theorem kd_injOn {n n' : ℕ} (hn : n < 257 ^ 28) (hn' : n' < 257 ^ 28) (h : kd n = kd n') : n = n' := by
  rw [← enc_kd hn, ← enc_kd hn', h]
theorem kd_add {d d' a b : ℕ} (ha : Small d a) (hb : Small d' b) (hd : d + d' < 257) :
    kd (a + b) = kd a + kd b ∧ Small (d + d') (a + b) := by
  have hK : ∀ i, (kd a + kd b) i < 257 := fun i => by
    rw [Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega
  have e : a + b = enc (kd a + kd b) := by rw [enc_add, enc_kd ha.1, enc_kd hb.1]
  have h1 : kd (a + b) = kd a + kd b := by rw [e, kd_enc _ hK]
  refine ⟨h1, ?_, fun i => ?_⟩
  · rw [e]; exact enc_lt _ hK
  · rw [h1, Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega
theorem Small.mono {d d' n : ℕ} (h : Small d n) (hd : d ≤ d') : Small d' n :=
  ⟨h.1, fun i => (h.2 i).trans hd⟩
theorem small_zero (d : ℕ) : Small d 0 := ⟨by norm_num, fun i => by simp [dg]⟩
theorem pow24_lt_PM : 257 ^ 28 < PM := by unfold PM; norm_num
theorem pc_eq (a c : ℕ) : pc a c = if a ≤ c then c + a * PM else a + c * PM := by
  unfold pc
  by_cases h : a ≤ c
  · rw [if_pos h, show Nat.ble a c = true from Nat.ble_eq.mpr h, cond_true, Nat.add_eq, Nat.mul_eq]
  · rw [if_neg h, show Nat.ble a c = false from by
      rcases h' : Nat.ble a c with _ | _
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h, cond_false, Nat.add_eq, Nat.mul_eq]
theorem pc_comm (a c : ℕ) : pc a c = pc c a := by
  rw [pc_eq, pc_eq]
  by_cases h : a ≤ c
  · by_cases h' : c ≤ a
    · have : a = c := le_antisymm h h'; subst this; rfl
    · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos (not_le.mp h).le]
theorem pc_mod_div {a c : ℕ} (ha : a < PM) (hc : c < PM) :
    (pc a c % PM = max a c ∧ pc a c / PM = min a c) := by
  have hP : 0 < PM := lt_of_le_of_lt (Nat.zero_le _) ha
  rw [pc_eq]
  by_cases h : a ≤ c
  · rw [if_pos h, max_eq_right h, min_eq_left h]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hc, zero_add]
  · rw [if_neg h, max_eq_left (by omega), min_eq_right (by omega)]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, zero_add]
theorem dp_pc {a c : ℕ} (ha : a < PM) (hc : c < PM) : dp (pc a c) = s(kd a, kd c) := by
  unfold dp
  obtain ⟨h1, h2⟩ := pc_mod_div ha hc
  rw [h1, h2]
  by_cases h : a ≤ c
  · rw [max_eq_right h, min_eq_left h, Sym2.eq_swap]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]
theorem pc_mod_add_div {a c : ℕ} (ha : a < PM) (hc : c < PM) : pc a c / PM + pc a c % PM = a + c := by
  obtain ⟨h1, h2⟩ := pc_mod_div ha hc
  rw [h1, h2]; omega
def PSmall (d n : ℕ) : Prop := ∃ a c, Small d a ∧ Small d c ∧ n = pc a c
theorem Small.lt_PM {d n : ℕ} (h : Small d n) : n < PM := h.1.trans pow24_lt_PM
theorem dp_injOn {d d' n n' : ℕ} (hn : PSmall d n) (hn' : PSmall d' n') (h : dp n = dp n') : n = n' := by
  obtain ⟨a, c, ha, hc, rfl⟩ := hn
  obtain ⟨a', c', ha', hc', rfl⟩ := hn'
  rw [dp_pc ha.lt_PM hc.lt_PM, dp_pc ha'.lt_PM hc'.lt_PM] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [kd_injOn ha.1 ha'.1 h1, kd_injOn hc.1 hc'.1 h2]
  · rw [kd_injOn ha.1 hc'.1 h1, kd_injOn hc.1 ha'.1 h2, pc_comm]
def lenTab : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20]
theorem lenTab_length : lenTab.length = 28 := rfl
def flen16 (i : Fin 28) : ℕ := lenTab.get ⟨i, by rw [lenTab_length]; exact i.2⟩
theorem len16_gen (ls : List ℕ) : ∀ x : ℕ,
    (List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun l _ ih x => Nat.add (Nat.mul (Nat.mod x 257) l) (ih (Nat.div x 257))) ls) x =
      ∑ i ∈ range ls.length, dg 257 x i * ls.getD i 0 := by
  induction ls with
  | nil => intro x; simp
  | cons l ls ih =>
    intro x
    show x % 257 * l + _ = _
    rw [show Nat.div x 257 = x / 257 from rfl, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, dg, pow_zero, Nat.div_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (257 ^ i)]
theorem len16_eq (n : ℕ) : len16 n = ∑ i : Fin 28, kd n i * flen16 i := by
  refine (len16_gen lenTab n).trans ?_
  rw [lenTab_length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kd_apply, flen16, List.getD_eq_getElem _ _ (by rw [lenTab_length]; exact i.2)]
  rfl
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundCode
section Src_Distinct67_MarkedPF_SoundRow
open Finset
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
abbrev BF : ℕ := 2 ^ 78
def fint (A k : ℕ) : ℤ := (dg BF A k : ℤ) - 2 ^ 33
def zint (n A A' : ℕ) : ℤ := ∑ k ∈ range n, fint A k * fint A' k
theorem zint_comm (n A A' : ℕ) : zint n A A' = zint n A' A := by
  unfold zint; exact sum_congr rfl fun k _ => mul_comm _ _
theorem wF_eq : wF = 78 := rfl
theorem offF_eq : offF = 2 ^ 33 := by unfold offF; norm_num
theorem OZ_eq : OZ = 2 ^ 76 := by unfold OZ; norm_num
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem shiftLeft_one (w : ℕ) : Nat.shiftLeft 1 w = 2 ^ w := by
  rw [shl_eq, one_mul]
theorem rev_state (w x : ℕ) : ∀ j : ℕ,
    (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) =
      (x / (2 ^ w) ^ j, ∑ k ∈ range j, dg (2 ^ w) x k * (2 ^ w) ^ (j - 1 - k))
  | 0 => by simp
  | j + 1 => by
    show revStep w (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) = _
    rw [rev_state w x j]
    unfold revStep
    simp only [shr_eq, shl_eq, shiftLeft_one, nmod, Nat.add_eq]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · dsimp only
      rw [sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp [dg]
theorem rev_eq (w n x : ℕ) : rev w n x = ∑ k ∈ range n, dg (2 ^ w) x k * (2 ^ w) ^ (n - 1 - k) := by
  unfold rev
  rw [rev_state]
theorem ones_eq (w : ℕ) : ∀ n, ones w n = ∑ k ∈ range n, (2 ^ w) ^ k
  | 0 => rfl
  | n + 1 => by
    show Nat.add 1 (Nat.shiftLeft (ones w n) w) = _
    rw [ones_eq w n, shl_eq, sum_range_succ', pow_zero, sum_mul, Nat.add_eq, add_comm]
    simp only [pow_succ]
theorem dg_land (A M k : ℕ) : dg BF (A &&& M) k = dg BF A k &&& dg BF M k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dg, BF, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_land]
  cases decide (j < 78) <;> simp
theorem lt_of_land_mask {x : ℕ} (hx : x < 2 ^ 78) (h : x &&& (2 ^ 78 - 2 ^ 34) = 0) : x < 2 ^ 34 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj' : j < 78
  · have hm : (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by
      have : ∀ j : Fin 78, 34 ≤ (j : ℕ) → (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by decide
      exact this ⟨j, hj'⟩ hj
    have := congrArg (fun y => y.testBit j) h
    simp only [Nat.testBit_land, hm, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem rowOK_digits {n A : ℕ} (h : rowOK n A = true) : A < BF ^ n ∧ ∀ k < n, dg BF A k < 2 ^ 34 := by
  unfold rowOK at h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, shiftLeft_one, wF_eq, shiftLeft_one, shiftLeft_one] at h
  obtain ⟨h1, h2⟩ := h
  have hA : A < BF ^ n := by rw [BF, ← pow_mul]; exact h1
  refine ⟨hA, fun k hk => ?_⟩
  have hM : dg BF (ones 78 n * (2 ^ 78 - 2 ^ 34)) k = 2 ^ 78 - 2 ^ 34 := by
    have e : ones 78 n * (2 ^ 78 - 2 ^ 34) = ∑ i ∈ range n, (fun _ => 2 ^ 78 - 2 ^ 34) i * BF ^ i := by
      rw [ones_eq, sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
    rw [e]; exact dg_sum (by norm_num) _ n k hk (fun _ _ => by norm_num)
  have h3 := dg_land A (ones 78 n * (2 ^ 78 - 2 ^ 34)) k
  have h2' : A &&& (ones 78 n * (2 ^ 78 - 2 ^ 34)) = 0 := h2
  rw [h2', hM] at h3
  simp only [dg, Nat.zero_div, Nat.zero_mod] at h3
  exact lt_of_land_mask (Nat.mod_lt _ (by norm_num)) h3.symm
theorem fint_abs_le {n A : ℕ} (h : rowOK n A = true) {k : ℕ} (hk : k < n) : |fint A k| ≤ 2 ^ 33 := by
  have := (rowOK_digits h).2 k hk
  unfold fint
  rw [abs_le]
  constructor <;> push_cast <;> omega
theorem zint_abs_le {n A A' : ℕ} (h : rowOK n A = true) (h' : rowOK n A' = true) :
    |zint n A A'| ≤ n * 2 ^ 66 := by
  unfold zint
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range n, |fint A k * fint A' k| ≤ ∑ _k ∈ range n, (2 ^ 66 : ℤ) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        rw [abs_mul, show (2 ^ 66 : ℤ) = 2 ^ 33 * 2 ^ 33 by norm_num]
        exact mul_le_mul (fint_abs_le h hk) (fint_abs_le h' hk) (abs_nonneg _) (by norm_num)
    _ = n * 2 ^ 66 := by simp
theorem bconst_SH (n : ℕ) : (bconst n).SH = 78 * (n - 1) := rfl
theorem bconst_MW (n : ℕ) : (bconst n).MW = BF := by show Nat.shiftLeft 1 wF = _; rw [shiftLeft_one]; rfl
theorem bconst_C1 (n : ℕ) : (bconst n).C1 = n * 2 ^ 66 + 2 ^ 76 := by
  show Nat.add (Nat.mul n (Nat.mul offF offF)) OZ = _
  rw [Nat.add_eq, Nat.mul_eq, Nat.mul_eq, offF_eq, OZ_eq]; ring
theorem bconst_ON (n : ℕ) : (bconst n).ON = ∑ k ∈ range n, BF ^ k := ones_eq 78 n
theorem bconst_n (n : ℕ) : (bconst n).n = n := rfl
theorem shift_mod_eq_dg (n x : ℕ) (hn : 1 ≤ n) : Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = dg BF x (n - 1) := by
  rw [show Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = x >>> (78 * (n - 1)) % BF from rfl,
    Nat.shiftRight_eq_div_pow, dg, BF, pow_mul]
theorem digit_sum {n A : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) :
    dg BF (A * (bconst n).ON) (n - 1) = ∑ k ∈ range n, dg BF A k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  rw [bconst_ON]
  have e : (∑ k ∈ range n, BF ^ k) = ∑ k ∈ range n, 1 * BF ^ (n - 1 - k) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun k hk => by rw [one_mul]
  rw [e]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun _ => 1)]
  · simp
  · refine fun d _ => conv_lt (fun k => dg BF A k) (fun _ => 1) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
      (fun _ _ => by norm_num) ?_ d
    calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
      _ < BF := by norm_num
theorem digit_dot {n A A' : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) (h' : rowOK n A' = true) :
    dg BF (A * rev wF n A') (n - 1) = ∑ k ∈ range n, dg BF A k * dg BF A' k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  obtain ⟨-, hd'⟩ := rowOK_digits h'
  rw [rev_eq, wF_eq]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun k => dg BF A' k)]
  refine fun d _ => conv_lt (fun k => dg BF A k) (fun k => dg BF A' k) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
    (fun i hi => (hd' i hi).le) ?_ d
  calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
    _ < BF := by norm_num
theorem zoff_eq {n A A' : ℕ} (pw pw' : List ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true)
    (h' : rowOK n A' = true) :
    ((zoff (bconst n) (prepRow (bconst n) A pw).A (prepRow (bconst n) A pw).dsO (prepRow (bconst n) A' pw').B
      (prepRow (bconst n) A' pw').dsO : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
  show ((Nat.sub (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul A (rev wF (bconst n).n A')) (bconst n).SH) (bconst n).MW)
    (bconst n).C1) (Nat.add (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A (bconst n).ON) (bconst n).SH)
      (bconst n).MW)) (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A' (bconst n).ON) (bconst n).SH)
      (bconst n).MW))) : ℕ) : ℤ) = _
  rw [bconst_n, bconst_SH, bconst_MW, bconst_C1, shift_mod_eq_dg _ _ hn, shift_mod_eq_dg _ _ hn,
    shift_mod_eq_dg _ _ hn, show Nat.mul A (rev wF n A') = A * rev wF n A' from rfl,
    show Nat.mul A (bconst n).ON = A * (bconst n).ON from rfl,
    show Nat.mul A' (bconst n).ON = A' * (bconst n).ON from rfl,
    digit_dot hn hn2 h h', digit_sum hn hn2 h, digit_sum hn hn2 h', offF_eq]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  have key : ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
      ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
    unfold zint fint
    clear h h' hn hn2
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ] at ih ⊢
      push_cast at ih ⊢
      linear_combination ih
  have hz := zint_abs_le h h'
  have hpos : 0 ≤ zint n A A' + 2 ^ 76 := by
    have : (n : ℤ) * 2 ^ 66 ≤ 2 ^ 76 := by
      have : (n : ℤ) ≤ 1000 := by exact_mod_cast hn2
      nlinarith
    rw [abs_le] at hz; linarith [hz.1]
  have hle : 2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k ≤
      ∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) := by
    have : (0 : ℤ) ≤ ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
        ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) := by
      rw [key]; exact hpos
    exact_mod_cast sub_nonneg.mp this
  rw [Nat.cast_sub hle, key]
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundRow
section Src_Distinct67_MarkedPF_SoundMom
open Finset
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
section
variable {R : Type*} [CommRing R] (f : ℕ → R)
def sgn (a b : UTerm) : ℤ := cond (Bool.xor a.neg b.neg) (-1) 1
def tcode (a b : UTerm) : ℕ := pc (a.A + b.C) (a.C + b.A)
def Ent (u u' : List UTerm) : R := (u.map fun a => (u'.map fun b => ((sgn a b : ℤ) : R) * f (tcode a b)).sum).sum
theorem list_sum_comm {α β : Type*} (u : List α) (u' : List β) (F : α → β → R) :
    (u.map fun a => (u'.map fun b => F a b).sum).sum = (u'.map fun b => (u.map fun a => F a b).sum).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
theorem sgn_comm (a b : UTerm) : sgn a b = sgn b a := by unfold sgn; rw [Bool.xor_comm]
theorem tcode_comm (a b : UTerm) : tcode a b = tcode b a := by
  unfold tcode; rw [pc_comm, Nat.add_comm a.C, Nat.add_comm a.A]
theorem Ent_comm (u u' : List UTerm) : Ent f u u' = Ent f u' u := by
  unfold Ent; rw [list_sum_comm]; simp only [sgn_comm, tcode_comm]
theorem itm_eq (mk t : ℕ) (a b : UTerm) : (itm mk t a b).1 = tcode a b := rfl
theorem itm_snd (mk t : ℕ) (a b : UTerm) : (itm mk t a b).2 =
    cond (Bool.xor a.neg b.neg) (Nat.sub (Nat.add OV (Nat.mul mk OZ)) (Nat.mul mk t))
      (Nat.sub (Nat.add OV (Nat.mul mk t)) (Nat.mul mk OZ)) := by
  unfold itm; rfl
theorem iv_itm {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV) (a b : UTerm) :
    iv (itm mk t a b) = sgn a b * (mk * z) := by
  unfold iv sgn
  rw [itm_snd]
  rw [abs_le] at hz
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h
  · rw [h, cond_true, cond_true]
    rw [show (OV.add (mk.mul OZ)).sub (mk.mul t) = OV + mk * OZ - mk * t from rfl]
    have h1 : mk * t ≤ OV + mk * OZ := by
      have : (mk : ℤ) * t ≤ OV + mk * OZ := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
  · rw [h, cond_false, cond_false]
    rw [show (OV.add (mk.mul t)).sub (mk.mul OZ) = OV + mk * t - mk * OZ from rfl]
    have h1 : mk * OZ ≤ OV + mk * t := by
      have : (mk : ℤ) * OZ ≤ OV + mk * t := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
theorem sgn_abs (a b : UTerm) : |sgn a b| = 1 := by
  unfold sgn
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h <;> rw [h] <;> simp
theorem momItems_lf {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV)
    (uX uY : List UTerm) (hX : uX.length ≤ 2) (hY : uY.length ≤ 2) (tail : List Item) :
    lf f (momItems mk t uX uY tail) = ((mk * z : ℤ) : R) * Ent f uX uY + lf f tail ∧
      mass (momItems mk t uX uY tail) ≤ 4 * (mk * z).natAbs + mass tail := by
  have hi := fun a b => iv_itm (a := a) (b := b) ht hz
  have hm : ∀ a b, (iv (itm mk t a b)).natAbs = (mk * z).natAbs := fun a b => by
    rw [hi, Int.natAbs_mul]; have := sgn_abs a b; rw [Int.abs_eq_natAbs] at this
    rw [show (sgn a b).natAbs = 1 by omega, one_mul]
  match uX, uY, hX, hY with
  | [], _, _, _ => simp [momItems, Ent]
  | [_], [], _, _ => simp [momItems, Ent]
  | [_, _], [], _, _ => simp [momItems, Ent]
  | [a], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: tail) ≤ _
      rw [mass_cons, hm]; omega
  | [a], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a2 b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a2 b :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, mass_cons, mass_cons, hm, hm, hm, hm]; omega
  | _ :: _ :: _ :: _, _, h, _ => simp at h
  | [_], _ :: _ :: _ :: _, _, h => simp at h
  | [_, _], _ :: _ :: _ :: _, _, h => simp at h
abbrev MRow := List UTerm × ℕ
noncomputable def mkPG (bc : BConst) (p : MRow) : PGroup := ⟨0, p.1, [prepRow bc p.2 [0]]⟩
def MRowOK (n : ℕ) (p : MRow) : Prop := rowOK n p.2 = true ∧ p.1.length ≤ 2
def pairT (n k : ℕ) (p q : MRow) : R := ((k * zint n p.2 q.2 : ℤ) : R) * Ent f p.1 q.1
def TL (n k : ℕ) (L : List MRow) : R := (L.map fun p => (L.map fun q => pairT f n k p q).sum).sum
theorem pairT_comm (n k : ℕ) (p q : MRow) : pairT f n k p q = pairT f n k q p := by
  unfold pairT; rw [zint_comm, Ent_comm]
theorem entry_bound {n k : ℕ} {p q : MRow} (hp : MRowOK n p) (hq : MRowOK n q) (mk : ℕ) (hmk : mk ≤ 2 * k) :
    |(mk : ℤ) * zint n p.2 q.2| ≤ 2 * k * (n * 2 ^ 66) := by
  rw [abs_mul, Nat.abs_cast]
  have := zint_abs_le hp.1 hq.1
  have h0 : (0 : ℤ) ≤ n * 2 ^ 66 := by positivity
  calc (mk : ℤ) * |zint n p.2 q.2| ≤ (2 * k : ℤ) * (n * 2 ^ 66) :=
        mul_le_mul (by exact_mod_cast hmk) this (abs_nonneg _) (by positivity)
    _ = 2 * k * (n * 2 ^ 66) := by ring
def G1 (n k : ℕ) : List MRow → R
  | [] => 0
  | p :: L => pairT f n k p p + (L.map fun q => 2 * pairT f n k p q).sum + G1 n k L
def Cr (n k : ℕ) (L L' : List MRow) : R := (L.map fun p => (L'.map fun q => 2 * pairT f n k p q).sum).sum
theorem G1_eq_TL (n k : ℕ) : ∀ L : List MRow, G1 f n k L = TL f n k L
  | [] => rfl
  | p :: L => by
    rw [G1, G1_eq_TL n k L]
    have h1 : TL f n k (p :: L) = pairT f n k p p + (L.map fun q => pairT f n k p q).sum +
        (L.map fun q => pairT f n k q p).sum + TL f n k L := by
      unfold TL; simp only [List.map_cons, List.sum_cons, List.sum_map_add]; ring
    have h2 : (L.map fun q => pairT f n k q p).sum = (L.map fun q => pairT f n k p q).sum := by
      congr 1; exact List.map_congr_left fun q _ => pairT_comm f n k q p
    have e2 : (L.map fun q => 2 * pairT f n k p q).sum =
        (L.map fun q => pairT f n k p q).sum + (L.map fun q => pairT f n k p q).sum := by
      rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
    rw [h1, h2, e2]; ring
theorem TL_append (n k : ℕ) (C R' : List MRow) :
    TL f n k (C ++ R') = TL f n k C + Cr f n k C R' + TL f n k R' := by
  unfold TL Cr
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  have : (R'.map fun p => (C.map fun q => pairT f n k p q).sum).sum =
      (C.map fun q => (R'.map fun p => pairT f n k q p).sum).sum := by
    rw [list_sum_comm]; simp only [pairT_comm f n k]
  rw [this]
  have e2 : (C.map fun p => (R'.map fun q => 2 * pairT f n k p q).sum).sum =
      (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum +
        (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum := by
    rw [← List.sum_map_add]; congr 1; refine List.map_congr_left fun p _ => ?_
    rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
  rw [e2]; ring
variable {f}
theorem momRest_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (p : MRow) (hp : MRowOK n p) :
    ∀ (L : List MRow) (tail : List Item), (∀ q ∈ L, MRowOK n q) →
      lf f (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) =
        (L.map fun q => 2 * pairT f n k p q).sum + lf f tail ∧
      mass (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) ≤
        L.length * (8 * k * (n * 2 ^ 66)) + mass tail
  | [], tail, _ => by simp [momRest]
  | q :: L, tail, hL => by
    have hq := hL q List.mem_cons_self
    obtain ⟨h1, h2⟩ := momRest_lf hn hn2 hOV p hp L tail (fun q' h' => hL q' (List.mem_cons_of_mem _ h'))
    have e : momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0])
        ((q :: L).map (mkPG (bconst n))) tail =
      momItems (Nat.mul 2 k) (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) q.2 [0]).B (prepRow (bconst n) q.2 [0]).dsO) p.1 q.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) := rfl
    have hb := entry_bound (k := k) hp hq (Nat.mul 2 k) (by rw [Nat.mul_eq])
    obtain ⟨h3, h4⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hq.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 q.1 hp.2 hq.2 _
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, List.map_cons, List.sum_cons, pairT, Nat.mul_eq]; push_cast; ring
    · refine h4.trans ?_
      rw [List.length_cons]
      have : (((Nat.mul 2 k : ℕ) : ℤ) * zint n p.2 q.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      nlinarith
theorem momGroups_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ)) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momGroups (bconst n) k (L.map (mkPG (bconst n)))) = G1 f n k L ∧
      mass (momGroups (bconst n) k (L.map (mkPG (bconst n)))) ≤ L.length ^ 2 * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momGroups, G1]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L, MRowOK n q := fun q h => hL q (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := momGroups_lf hn hn2 hOV L hL'
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L
      (momGroups (bconst n) k (L.map (mkPG (bconst n)))) hL'
    have e : momGroups (bconst n) k ((p :: L).map (mkPG (bconst n))) =
      momItems k (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) p.2 [0]).B (prepRow (bconst n) p.2 [0]).dsO) p.1 p.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n))))) := rfl
    have hb := entry_bound (k := k) hp hp k (by omega)
    obtain ⟨h5, h6⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hp.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 p.1 hp.2 hp.2
      (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n)))))
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h5, h3, h1, G1, pairT]; ring
    · refine h6.trans ?_
      have hz : ((k : ℤ) * zint n p.2 p.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      rw [List.length_cons]
      have e0 : 4 * (2 * k * (n * 2 ^ 66)) = 8 * k * (n * 2 ^ 66) := by ring
      generalize hMb : 8 * k * (n * 2 ^ 66) = Mb at h2 h4 e0 ⊢
      have hz' : 4 * ((k : ℤ) * zint n p.2 p.2).natAbs ≤ Mb := by omega
      have e2 : (L.length + 1) ^ 2 * Mb = L.length ^ 2 * Mb + 2 * (L.length * Mb) + Mb := by ring
      omega
theorem momCross_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (L' : List MRow) (hL' : ∀ q ∈ L', MRowOK n q) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) = Cr f n k L L' ∧
      mass (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) ≤
        L.length * L'.length * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momCross, Cr]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    obtain ⟨h1, h2⟩ := momCross_lf hn hn2 hOV L' hL' L (fun q h => hL q (List.mem_cons_of_mem _ h))
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L'
      (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) hL'
    have e : momCross (bconst n) k ((p :: L).map (mkPG (bconst n))) (L'.map (mkPG (bconst n))) =
      momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L'.map (mkPG (bconst n)))
        (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, Cr, Cr, List.map_cons, List.sum_cons]
    · refine h4.trans ?_
      rw [List.length_cons]
      nlinarith
def mrow (g : Group) : MRow := (g.u, g.rows.headD 0)
theorem prepGroups_mom (bc : BConst) : ∀ gs : List Group, (∀ g ∈ gs, g.lo = 0 ∧ g.rows.length = 1) →
    prepGroups bc [[0]] gs = (gs.map mrow).map (mkPG bc)
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨h1, h2⟩ := h g List.mem_cons_self
    have ih := prepGroups_mom bc gs fun g' h' => h g' (List.mem_cons_of_mem _ h')
    obtain ⟨lo, u, rows⟩ := g
    simp only at h1 h2
    subst h1
    match rows, h2 with
    | [A], _ =>
      show (⟨0, u, prepRows bc [A] [[0]]⟩ : PGroup) :: prepGroups bc [[0]] gs = _
      rw [ih]
      rfl
theorem momOut_lf (blk : Block) (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK blk.n (mrow g))
    (hOV : ((blk.groups ++ blk.rest).length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) ≤ OV) :
    lf f (momOut blk) = TL f blk.n blk.k ((blk.groups ++ blk.rest).map mrow) ∧
      mass (momOut blk) ≤ (blk.groups ++ blk.rest).length ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) := by
  have hC : ∀ g ∈ blk.groups, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_left _ h)).1, (hg g (List.mem_append_left _ h)).2.1⟩
  have hR : ∀ g ∈ blk.rest, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_right _ h)).1, (hg g (List.mem_append_right _ h)).2.1⟩
  have hC' : ∀ q ∈ blk.groups.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_left _ hg')).2.2
  have hR' : ∀ q ∈ blk.rest.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_right _ hg')).2.2
  have hlen : (blk.groups ++ blk.rest).length = blk.groups.length + blk.rest.length := List.length_append
  rw [hlen] at hOV ⊢
  have hent : 2 * (blk.k : ℤ) * (blk.n * 2 ^ 66) ≤ OV := by
    have h0 : 2 * blk.k * (blk.n * 2 ^ 66) ≤ OV := by
      have : 1 ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc 2 * blk.k * (blk.n * 2 ^ 66) ≤ 8 * blk.k * (blk.n * 2 ^ 66) := by
            apply Nat.mul_le_mul_right; omega
        _ ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ OV := hOV
    exact_mod_cast h0
  unfold momOut
  simp only
  rw [prepGroups_mom _ _ hC, prepGroups_mom _ _ hR]
  obtain ⟨g1, g2⟩ := momGroups_lf (f := f) hn hn2 hent _ hC'
  obtain ⟨r1, r2⟩ := momGroups_lf (f := f) hn hn2 hent _ hR'
  obtain ⟨c1, c2⟩ := momCross_lf (f := f) hn hn2 hent _ hR' _ hC'
  simp only [List.length_map] at g2 r2 c2
  generalize hMb : 8 * blk.k * (blk.n * 2 ^ 66) = Mb at g2 r2 c2 hOV ⊢
  generalize hc : blk.groups.length = c at g2 r2 c2 hOV ⊢
  generalize hr : blk.rest.length = r at g2 r2 c2 hOV ⊢
  have e1 : (c + r + 1) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb + 2 * (c * Mb) + 2 * (r * Mb) + Mb := by
    ring
  have e2 : (c + r) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb := by ring
  obtain ⟨s1, s2⟩ := msort_lf f (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n)))) (by rw [mass_append]; omega)
  rw [mass_append] at s2
  obtain ⟨m1, m2⟩ := merge_lf f (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n))))
    (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))) (by omega)
  obtain ⟨d1, d2⟩ := dropZero_lf f (merge (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map
    (mkPG (bconst blk.n)))) (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))))
  refine ⟨?_, ?_⟩
  · rw [d1, m1, s1, lf_append, g1, c1, r1, G1_eq_TL, G1_eq_TL, List.map_append, TL_append]; ring
  · rw [d2]; omega
end
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundMom
section Src_Distinct67_MarkedPF_SoundPairs
open Finset
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
def pairs : List Coord → List (Coord × Coord)
  | [] => []
  | x :: ys => (x :: ys).map (fun y => (x, y)) ++ pairs ys
def pairCodes (cs : List Coord) : List ℕ := (pairs cs).map fun p => pc p.1.code p.2.code
def OrowOK : List Coord → Bool
  | [] => true
  | x :: ys => x.orow.length == ys.length + 1 && OrowOK ys
theorem cpRow_codes (x : Coord) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE),
    os.length = ys.length →
      (cpRow x ks ys os tail).map CPE.code = ys.map (fun y => pc x.code y.code) ++ tail.map CPE.code
  | [], ks, os, tail, _ => rfl
  | y :: ys, ks, [], tail, h => by simp at h
  | y :: ys, [], o :: os, tail, h => by
    have ih := cpRow_codes x ys [] os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail).map CPE.code = _
    rw [List.map_cons, ih]; rfl
  | y :: ys, k :: ks, o :: os, tail, h => by
    have ih := cpRow_codes x ys ks os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail).map
      CPE.code = _
    rw [List.map_cons, ih]; rfl
theorem cpList_codes : ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), OrowOK cs = true →
    (cpList cs ks).map CPE.code = pairCodes cs
  | [], _, _ => rfl
  | x :: ys, ks, h => by
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at h
    show (cpRow x ks (x :: ys) x.orow (cpList ys [])).map CPE.code = _
    rw [cpRow_codes x (x :: ys) ks x.orow _ (by rw [h.1]; rfl), cpList_codes ys [] h.2]
    simp [pairCodes, pairs]
theorem mem_pairs : ∀ (cs : List Coord) (p : Coord × Coord), p ∈ pairs cs → p.1 ∈ cs ∧ p.2 ∈ cs
  | [], p, h => by simp [pairs] at h
  | x :: ys, p, h => by
    rw [pairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, hy⟩
    · have := mem_pairs ys p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
theorem pairs_le : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) →
    ∀ p ∈ pairs cs, p.1.code ≤ p.2.code
  | [], _, p, h => by simp [pairs] at h
  | x :: ys, hs, p, h => by
    rw [pairs, List.mem_append] at h
    rw [List.map_cons, List.pairwise_cons] at hs
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hs.1 y.code (List.mem_map_of_mem hy)).le
    · exact pairs_le ys hs.2 p h
theorem pairCodes_pairwise : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) → (∀ x ∈ cs, x.code < PM) →
    (pairCodes cs).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: ys, hs, hP => by
    have hs' := hs
    rw [List.map_cons, List.pairwise_cons] at hs'
    have ih := pairCodes_pairwise ys hs'.2 fun y hy => hP y (List.mem_cons_of_mem _ hy)
    have hx := hP x List.mem_cons_self
    have hrow : ∀ y ∈ x :: ys, pc x.code y.code = y.code + x.code * PM := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [pc_eq, if_pos le_rfl]
      · rw [pc_eq, if_pos (hs'.1 y.code (List.mem_map_of_mem hy)).le]
    unfold pairCodes
    rw [pairs, List.map_append, List.map_map, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    ·
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hs)
      intro a b ha hb hab
      simp only [Function.comp, hrow a ha, hrow b hb]
      omega
    · intro n hn m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
      simp only [Function.comp] at *
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hp1 := (mem_pairs ys p hp).1
      have hle := pairs_le ys hs'.2 p hp
      have hlt : x.code < p.1.code := hs'.1 _ (List.mem_map_of_mem hp1)
      rw [hrow y hy, pc_eq, if_pos hle]
      have hy' := hP y hy
      have : (x.code + 1) * PM ≤ p.1.code * PM := Nat.mul_le_mul_right _ hlt
      nlinarith
theorem pairCodes_nodup (cs : List Coord) (hs : (cs.map Coord.code).Pairwise (· < ·)) (hP : ∀ x ∈ cs, x.code < PM) :
    (pairCodes cs).Nodup :=
  (pairCodes_pairwise cs hs hP).imp ne_of_lt
theorem pairs_sum {R : Type*} [AddCommMonoid R] (H : Coord → Coord → R) :
    ∀ cs : List Coord, ((pairs cs).map fun p => H p.1 p.2).sum =
      ∑ a : Fin cs.length, ∑ b : Fin cs.length, if a ≤ b then H (cs.get a) (cs.get b) else 0
  | [] => by simp [pairs, Fin.sum_univ_zero]
  | x :: ys => by
    rw [pairs, List.map_append, List.sum_append, pairs_sum H ys, List.map_map]
    show _ = ∑ a : Fin (ys.length + 1), ∑ b : Fin (ys.length + 1),
      if a ≤ b then H ((x :: ys).get a) ((x :: ys).get b) else 0
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.zero_le, if_true]
      have e := Fin.sum_univ_fun_getElem (x :: ys) (H x)
      exact e.symm
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (a.succ ≤ (0 : Fin (ys.length + 1))) := by
        rw [Fin.le_def]; simp
      rw [if_neg h0, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.succ_le_succ_iff]
      rfl
theorem coordsOK_sorted (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 20 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      (cs.map Coord.code).Pairwise (· < ·) ∧ ∀ x ∈ cs, lo ≤ x.code
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h1⟩, h2⟩ := h
    have h1' : lo ≤ c.code := Nat.ble_eq.mp h1
    obtain ⟨ih1, ih2⟩ := coordsOK_sorted QO cs (Nat.add c.code 1) h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih1⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := ih2 y hy; rw [Nat.add_eq] at this; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1'
      · have := ih2 x hx; rw [Nat.add_eq] at this; omega
theorem coordsOK_sorted' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) :
    (cs.map Coord.code).Pairwise (· < ·) := (coordsOK_sorted QO cs 0 h).1
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundPairs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

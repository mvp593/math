/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15f
section Src_Distinct67_WPF_RunX6b
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

def sumI : List Int → Int
  | [] => 0
  | x :: xs => Int.add x (sumI xs)

theorem sumI_append : ∀ (a b : List Int), sumI (a ++ b) = Int.add (sumI a) (sumI b)
  | [], b => by simp [sumI]
  | x :: xs, b => by
      show Int.add x (sumI (xs ++ b)) = Int.add (Int.add x (sumI xs)) (sumI b)
      rw [sumI_append xs b]; exact (Int.add_assoc x (sumI xs) (sumI b)).symm

theorem ps_sum : ∀ (l : List Int) (o : Option Int),
    sumI ((List.rec (motive := fun _ => Option Int → List Int)
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun t _ ih o => Option.rec (ih (some t)) (fun a => Int.add a t :: ih none) o) l) o)
    = Int.add (match o with | none => 0 | some a => a) (sumI l)
  | [], none => by simp [sumI]
  | [], some a => by simp [sumI]
  | x :: xs, none => by
      dsimp only
      have h := ps_sum xs (some x)
      rw [h]
      show Int.add x (sumI xs) = Int.add 0 (Int.add x (sumI xs))
      exact (Int.zero_add _).symm
  | x :: xs, some a => by
      dsimp only
      have h := ps_sum xs none
      show Int.add (Int.add a x) (sumI _) = Int.add a (Int.add x (sumI xs))
      rw [h]
      show Int.add (Int.add a x) (Int.add 0 (sumI xs)) = Int.add a (Int.add x (sumI xs))
      exact congrArg (Int.add (Int.add a x)) (Int.zero_add (sumI xs)) |>.trans (Int.add_assoc a x (sumI xs))

theorem sumI_pairSum : ∀ l : List Int, sumI (pairSum Int.add l) = sumI l := by
  intro l
  unfold pairSum
  have h := ps_sum l none
  simpa using h

theorem ps_head : ∀ (l : List Int) (o : Option Int),
    ((List.rec (motive := fun _ => Option Int → List Int)
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun t _ ih o => Option.rec (ih (some t)) (fun a => Int.add a t :: ih none) o) l) o).head?
    = match o, l with
      | none, [] => none
      | some a, [] => some a
      | none, x :: xs => match xs with | [] => some x | y :: _ => some (Int.add x y)
      | some a, x :: _ => some (Int.add a x)
  | [], none => rfl
  | [], some a => rfl
  | _ :: [], none => rfl
  | x :: y :: ys, none => by
      dsimp only
      have h := ps_head (y :: ys) (some x)
      simpa using h
  | x :: xs, some a => rfl

theorem pairSum_nil_iff : ∀ l : List Int, pairSum Int.add l = [] ↔ l = [] := by
  intro l
  have hhead := ps_head l none
  unfold pairSum
  constructor
  · intro hnil
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [hnil] at hhead
      cases xs with
      | nil => simp at hhead
      | cons y ys => simp at hhead
  · intro hl
    rw [hl]

theorem ps_len2 : ∀ (l : List Int) (o : Option Int),
    2 * ((List.rec (motive := fun _ => Option Int → List Int)
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun t _ ih o => Option.rec (ih (some t)) (fun a => Int.add a t :: ih none) o) l) o).length
    ≤ l.length + (match o with | none => 0 | some _ => 1) + 1
  | [], none => by simp
  | [], some a => by simp
  | x :: xs, none => by
      dsimp only
      have h := ps_len2 xs (some x)
      cases xs with
      | nil => simp at h ⊢
      | cons y ys =>
        simp only [List.length_cons] at h ⊢
        omega
  | x :: xs, some a => by
      dsimp only
      have h := ps_len2 xs none
      simp only [List.length_cons] at h ⊢
      omega

theorem pairSum_len : ∀ l : List Int, 2 * (pairSum Int.add l).length ≤ l.length + 1 := by
  intro l
  unfold pairSum
  have h := ps_len2 l none
  simpa using h

theorem iter_sum : ∀ (n : Nat) (l : List Int),
    sumI (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n) = sumI l
  | 0, l => rfl
  | k + 1, l => by
      show sumI (pairSum Int.add (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) k)) = sumI l
      rw [sumI_pairSum]
      exact iter_sum k l

theorem iter_nil_iff : ∀ (n : Nat) (l : List Int),
    (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n) = [] ↔ l = []
  | 0, l => by constructor <;> intro h <;> exact h
  | k + 1, l => by
      show (pairSum Int.add (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) k) = []) ↔ l = []
      rw [pairSum_nil_iff]
      exact iter_nil_iff k l

theorem iter_len_le : ∀ (n : Nat) (l : List Int),
    (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n).length * 2^n + 1 ≤ l.length + 2^n
  | 0, l => by simp
  | k + 1, l => by
      show (pairSum Int.add (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) k)).length * 2^(k+1) + 1 ≤ l.length + 2^(k+1)
      have h2 := pairSum_len (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) k)
      have ih := iter_len_le k l
      have hp : (2:Nat)^(k+1) = 2 * 2^k := by rw [pow_succ']
      have hpos : 0 < 2^k := by positivity
      rw [hp]
      nlinarith [h2, ih, hpos]

theorem iter_singleton : ∀ (n : Nat) (l : List Int), l.length ≤ 2^n →
    (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n).length ≤ 1 := by
  intro n l hl
  have h := iter_len_le n l
  by_contra hgt
  push_neg at hgt
  have hge : 2 ≤ (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n).length := hgt
  have hmul : 2 * 2^n ≤ (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) n).length * 2^n :=
    Nat.mul_le_mul_right _ hge
  omega

theorem bsum_eq_sumI_of_len : ∀ (l : List Int), l.length ≤ 2^24 → bsum 0 Int.add l = sumI l := by
  intro l hl
  unfold bsum
  have hlen := iter_singleton 24 l hl
  have hsum := iter_sum 24 l
  cases hiter : (Nat.rec (motive := fun _ => List Int) l (fun _ ls => pairSum Int.add ls) 24) with
  | nil =>
    simp only [List.head?_nil, Option.getD_none]
    have hnil := (iter_nil_iff 24 l).mp hiter
    rw [hiter] at hsum
    rw [hnil]
    simp [sumI] at hsum ⊢
  | cons x xs =>
    simp only [List.head?_cons, Option.getD_some]
    have hxs : xs = [] := by
      have := hlen
      rw [hiter] at this
      simp at this
      cases xs with
      | nil => rfl
      | cons y ys => simp at this
    rw [hiter, hxs] at hsum
    simp [sumI] at hsum ⊢
    exact hsum


def wsum : List Item → Int
  | [] => 0
  | x :: xs => Int.add (Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1))) (wsum xs)

theorem subNatNat_eq_sub : ∀ (a O : Nat), Int.subNatNat a O = (a : Int) - (O : Int) := by
  intro a O
  unfold Int.subNatNat
  by_cases h : a ≤ O
  · have hm : O - a = O - a := rfl
    cases hsub : O - a with
    | zero =>
      have hle : O ≤ a := by omega
      have : a = O := by omega
      rw [this]
      simp
    | succ k =>
      have hgt : a < O := by omega
      have hcast : ((O - a : Nat) : Int) = (O : Int) - (a : Int) := by
        rw [Int.ofNat_sub (Nat.le_of_lt hgt)]
      -- goal: negSucc k = ↑a - ↑O where k+1 = O-a
      have hk : ((k + 1 : Nat) : Int) = (O : Int) - (a : Int) := by
        have : k + 1 = O - a := hsub.symm
        rw [this]
        exact hcast
      simp only [Int.negSucc_eq]
      have hk2 : ((k : Nat) : Int) + 1 = (O : Int) - (a : Int) := by
        push_cast at hk ⊢
        linarith [hk]
      omega
  · have hgt : O < a := by omega
    have hsub : O - a = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hsub]
    show Int.ofNat (a - O) = (a : Int) - (O : Int)
    exact Int.ofNat_sub (Nat.le_of_lt hgt)

theorem subNatNat_sub : ∀ (a b O : Nat), O ≤ a + b → Int.subNatNat (Nat.sub (Nat.add a b) O) O
    = Int.add (Int.subNatNat a O) (Int.subNatNat b O) := by
  intro a b O h
  have hc : ((Nat.sub (a + b) O : Nat) : Int) = ((a + b : Nat) : Int) - (O : Int) := Int.ofNat_sub h
  rw [subNatNat_eq_sub, subNatNat_eq_sub, subNatNat_eq_sub]
  have hc2 : (((Nat.sub (a + b) O) : Nat) : Int) = (((Nat.add a b).sub O : Nat) : Int) := rfl
  rw [hc2] at hc
  rw [hc]
  push_cast
  have hrw : ((a:Int) + (b:Int) - (O:Int) - (O:Int)) = ((a:Int) - (O:Int)) + ((b:Int) - (O:Int)) := by ring
  exact hrw

theorem wterm_add : ∀ (k a b : Nat), OVB ≤ a + b →
    Int.mul (Int.subNatNat (Nat.sub (Nat.add a b) OVB) OVB) (Int.ofNat (Nat.shiftLeft 1 k))
    = Int.add (Int.mul (Int.subNatNat a OVB) (Int.ofNat (Nat.shiftLeft 1 k)))
        (Int.mul (Int.subNatNat b OVB) (Int.ofNat (Nat.shiftLeft 1 k))) := by
  intro k a b h
  rw [subNatNat_sub a b OVB h]
  exact Int.add_mul _ _ _


theorem wsum_append : ∀ (a b : List Item), wsum (a ++ b) = Int.add (wsum a) (wsum b)
  | [], b => by simp [wsum]
  | x :: xs, b => by
      show Int.add _ (wsum (xs ++ b)) = Int.add (Int.add _ (wsum xs)) (wsum b)
      rw [wsum_append xs b]; exact (Int.add_assoc _ _ _).symm

theorem wsum_mergeO : ∀ (xs : List Item) (ys : List Item),
    (∀ x ∈ xs, ∀ y ∈ ys, OVB ≤ x.2 + y.2) →
    wsum (mergeO OVB xs ys) = Int.add (wsum xs) (wsum ys) := by
  intro xs
  induction xs with
  | nil => intro ys _; simp [mergeO, wsum]
  | cons x xs ihx =>
    intro ys
    induction ys generalizing x with
    | nil => intro _; simp [mergeO, wsum]
    | cons y ys ihy =>
      intro hhyp
      dsimp only [mergeO]
      by_cases hle : x.1 ≤ y.1
      · have hb : Nat.ble x.1 y.1 = true := Nat.ble_eq_true_of_le hle
        simp only [hb, cond_true]
        by_cases heq : x.1 = y.1
        · have hb2 : Nat.beq x.1 y.1 = true := by rw [heq]; exact Nat.beq_refl _
          simp only [hb2, cond_true]
          have hih := ihx ys (fun x' hx' y' hy' => hhyp x' (by simp [hx']) y' (by simp [hy']))
          have hge : OVB ≤ x.2 + y.2 := hhyp x (by simp) y (by simp)
          show Int.add _ (wsum (mergeO OVB xs ys)) = _
          rw [hih, wterm_add x.1 x.2 y.2 hge]
          simp only [wsum]
          rw [← heq]
          have hrw : ∀ a b c d : Int, Int.add (Int.add a b) (Int.add c d) = Int.add (Int.add a c) (Int.add b d) := by
            intro a b c d; simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]
          exact hrw _ _ _ _
        · have hb2 : Nat.beq x.1 y.1 = false := by
            cases h : Nat.beq x.1 y.1 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
          simp only [hb2, cond_false]
          have hih := ihx (y :: ys) (fun x' hx' y' hy' => hhyp x' (by simp [hx']) y' hy')
          show Int.add _ (wsum (mergeO OVB xs (y :: ys))) = _
          rw [hih]
          simp only [wsum]
          have hrw : ∀ a b c d : Int, Int.add a (Int.add b (Int.add c d)) = Int.add (Int.add a b) (Int.add c d) := by
            intro a b c d; simp [Int.add_assoc]
          exact hrw _ _ _ _
      · have hb : Nat.ble x.1 y.1 = false := by
          cases h : Nat.ble x.1 y.1 with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true h) hle
        simp only [hb, cond_false]
        have hih := ihy x (fun x' hx' y' hy' => hhyp x' hx' y' (by simp [hy']))
        show Int.add _ (wsum (mergeO OVB (x :: xs) ys)) = _
        rw [hih]
        simp only [wsum]
        have hrw : ∀ a b c d : Int, Int.add a (Int.add (Int.add b c) d) = Int.add (Int.add b c) (Int.add a d) := by
          intro a b c d; simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]
        exact hrw _ _ _ _


def wsumL : List (List Item) → Int
  | [] => 0
  | x :: xs => Int.add (wsum x) (wsumL xs)

theorem wsumL_flat : ∀ ls : List (List Item), wsumL ls = wsum (flat ls) := by
  intro ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show Int.add (wsum l) (wsumL ls) = wsum (l ++ flat ls)
    rw [wsum_append, ih]

theorem pairs_aux : ∀ (ls : List (List Item)) (o : Option (List Item)),
    (∀ a b : List Item, ∀ x ∈ a, ∀ y ∈ b, (o = some a ∨ a ∈ ls) → (o = some b ∨ b ∈ ls) → OVB ≤ x.2 + y.2) →
    wsumL ((List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) o)
    = Int.add (match o with | none => 0 | some a => wsum a) (wsumL ls) := by
  intro ls
  induction ls with
  | nil => intro o _; cases o <;> simp [wsumL]
  | cons l ls ih =>
    intro o hhyp
    dsimp only
    cases o with
    | none =>
      have hih := ih (some l) (by
        intro a b x hx y hy ha hb
        refine hhyp a b x hx y hy ?_ ?_
        · cases ha with
          | inl h =>
            have h2 : a = l := by
              injection h with h3
              exact h3.symm
            exact Or.inr (by simp [h2])
          | inr h => exact Or.inr (by simp [h])
        · cases hb with
          | inl h =>
            have h2 : b = l := by
              injection h with h3
              exact h3.symm
            exact Or.inr (by simp [h2])
          | inr h => exact Or.inr (by simp [h]))
      rw [hih]
      simp [wsumL, Int.add_assoc]
    | some a =>
      show wsumL (mergeO OVB a l :: (List.rec (motive := fun _ => Option (List Item) → List (List Item)) (fun o => Option.rec [] (fun a => [a]) o) (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls none)) = _
      have hih := ih none (by
        intro a' b' x hx y hy ha hb
        refine hhyp a' b' x hx y hy ?_ ?_
        · cases ha with | inl h => simp at h | inr h => exact Or.inr (by simp [h])
        · cases hb with | inl h => simp at h | inr h => exact Or.inr (by simp [h]))
      simp only [wsumL]
      rw [hih]
      have hmerge := wsum_mergeO a l (by
        intro x hx y hy
        exact hhyp a l x hx y hy (by simp) (by simp))
      show Int.add (wsum (mergeO OVB a l)) (Int.add 0 (wsumL ls)) = _
      rw [hmerge]
      simp [wsumL, Int.add_assoc]

theorem wsumL_pairs_step : ∀ (ls : List (List Item)),
    (∀ a ∈ ls, ∀ b ∈ ls, ∀ x ∈ a, ∀ y ∈ b, OVB ≤ x.2 + y.2) →
    wsumL ((List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none)
    = wsumL ls := by
  intro ls hhyp
  have h := pairs_aux ls none (by
    intro a b x hx y hy ha hb
    cases ha with
    | inl h => simp at h
    | inr h => cases hb with
      | inl h' => simp at h'
      | inr h' => exact hhyp a h b h' x hx y hy)
  simpa using h

theorem mem_singles : ∀ (l : List Item) (ls : List Item) (x : Item), ls ∈ singles l → x ∈ ls → x ∈ l := by
  intro l
  induction l with
  | nil => intro ls x hls hx; simp [singles] at hls
  | cons a l ih =>
    intro ls x hls hx
    simp only [singles, List.mem_cons] at hls
    rcases hls with h | h
    · rw [h] at hx
      have hxa : x = a := by simpa using hx
      rw [hxa]; simp
    · exact List.mem_cons_of_mem _ (ih ls x h hx)

theorem mem_flat : ∀ (ls : List (List Item)) (x : Item), x ∈ flat ls → ∃ l ∈ ls, x ∈ l := by
  intro ls
  induction ls with
  | nil => intro x hx; simp [flat] at hx
  | cons l ls ih =>
    intro x hx
    simp only [flat, List.mem_append, List.mem_cons] at hx
    cases hx with
    | inl h => exact ⟨l, by simp, h⟩
    | inr h =>
      obtain ⟨l', hl', hx'⟩ := ih x h
      exact ⟨l', by simp [hl'], hx'⟩

theorem wsum_singles : ∀ l : List Item, wsum (flat (singles l)) = wsum l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show wsum ([a] ++ flat (singles l)) = _
    rw [wsum_append, ih]
    simp [wsum]

theorem pairs_step_def : ∀ ls : List (List Item),
    (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none
    = (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none := fun _ => rfl

noncomputable def pairs_step : List (List Item) → List (List Item) :=
  fun ls => (List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none

noncomputable def dummy1 : Nat := 0
theorem mem_mergeO : ∀ (xs ys : List Item) (x : Item), x ∈ mergeO OVB xs ys →
    x ∈ xs ∨ x ∈ ys ∨ (∃ a b : Item, a ∈ xs ∧ b ∈ ys ∧ x = (a.1, Nat.sub (Nat.add a.2 b.2) OVB)) := by
  intro xs
  induction xs with
  | nil => intro ys x hx; simp [mergeO] at hx; exact Or.inr (Or.inl hx)
  | cons a xs ih =>
    intro ys x hx
    induction ys generalizing a with
    | nil => simp [mergeO] at hx; exact Or.inl (by simp [hx])
    | cons b ys ihy =>
      dsimp only [mergeO] at hx
      by_cases hle : a.1 ≤ b.1
      · have hb : Nat.ble a.1 b.1 = true := Nat.ble_eq_true_of_le hle
        simp only [hb, cond_true] at hx
        by_cases heq : a.1 = b.1
        · have hb2 : Nat.beq a.1 b.1 = true := by rw [heq]; exact Nat.beq_refl _
          simp only [hb2, cond_true] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (Or.inr ⟨a, b, by simp, by simp, rfl⟩)
          · have := ih ys x hx
            rcases this with h | h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (Or.inl (by simp [h]))
            · obtain ⟨a', b', ha', hb', rfl⟩ := h
              exact Or.inr (Or.inr ⟨a', b', by simp [ha'], by simp [hb'], rfl⟩)
        · have hb2 : Nat.beq a.1 b.1 = false := by
            cases h : Nat.beq a.1 b.1 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
          simp only [hb2, cond_false] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (by simp)
          · have := ih (b :: ys) x hx
            rcases this with h | h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (Or.inl h)
            · obtain ⟨a', b', ha', hb', rfl⟩ := h
              exact Or.inr (Or.inr ⟨a', b', by simp [ha'], hb', rfl⟩)
      · have hb : Nat.ble a.1 b.1 = false := by
          cases h : Nat.ble a.1 b.1 with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true h) hle
        simp only [hb, cond_false] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inl (by simp))
        · have := ihy a hx
          rcases this with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp [h]))
          · obtain ⟨a', b', ha', hb', rfl⟩ := h
            exact Or.inr (Or.inr ⟨a', b', ha', by simp [hb'], rfl⟩)

theorem mem_pairs_step_bound : ∀ (ls : List (List Item)) (C : Nat),
    2 * C ≤ OVB →
    (∀ b ∈ ls, ∀ z ∈ b, OVB ≤ z.2 + C) →
    ∀ a ∈ pairs_step ls, ∀ z ∈ a, OVB ≤ z.2 + 2 * C := by
  intro ls C hC hbound a ha z hz
  have hmem : ∀ (ls : List (List Item)) (o : Option (List Item)) (a : List Item),
      a ∈ (List.rec (motive := fun _ => Option (List Item) → List (List Item))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) o →
      (∀ b ∈ ls, ∀ w ∈ b, OVB ≤ w.2 + C) → (∀ w : Item, w ∈ (match o with | none => ([] : List Item) | some b => b) → OVB ≤ w.2 + C) →
      ∀ w ∈ a, OVB ≤ w.2 + 2 * C := by
    intro ls
    induction ls with
    | nil =>
      intro o a ha hls ho w hw
      cases o with
      | none => simp at ha
      | some b =>
        simp only [List.mem_singleton] at ha
        rw [ha] at hw
        have h1 := ho w hw
        omega
    | cons l ls ih =>
      intro o a ha hls ho w hw
      dsimp only at ha
      cases o with
      | none =>
        have hih := ih (some l) a ha (fun b hb w hw => hls b (by simp [hb]) w hw) (by
          intro w hw; exact hls l (by simp) w hw)
        exact hih w hw
      | some b =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hm := mem_mergeO b l w hw
          rcases hm with h | h | h
          · have h1 := ho w h; omega
          · have h1 := hls l (by simp) w h; omega
          · obtain ⟨u, v, hu, hv, rfl⟩ := h
            have h1 := ho u hu
            have h2 := hls l (by simp) v hv
            have hle : OVB ≤ u.2 + v.2 := by omega
            have hsub : (Nat.sub (Nat.add u.2 v.2) OVB) + OVB = u.2 + v.2 := Nat.sub_add_cancel hle
            have hh1 : OVB ≤ u.2 + C := h1
            have hh2 : OVB ≤ v.2 + C := h2
            omega
        · have hih := ih none a ha' (fun b' hb' w hw => hls b' (by simp [hb']) w hw) (by intro w hw; simp at hw)
          exact hih w hw
  exact hmem ls none a ha hbound (by simp) z hz

theorem iter_flat_wsum : ∀ (n : Nat) (ls0 : List (List Item)),
    n ≤ 20 →
    (∀ a ∈ ls0, ∀ x ∈ a, OVB ≤ x.2 + 2^2376) →
    wsum (flat (Nat.rec (motive := fun _ => List (List Item)) ls0 (fun _ ls => pairs_step ls) n))
    = wsum (flat ls0) := by
  intro n
  induction n with
  | zero => intro ls0 _ _; rfl
  | succ k ih =>
    intro ls0 hn hbound
    have hk : k ≤ 19 := by omega
    have hbound_iter : ∀ a ∈ (Nat.rec (motive := fun _ => List (List Item)) ls0 (fun _ ls => pairs_step ls) k), ∀ x ∈ a, OVB ≤ x.2 + 2^(2376+k) := by
      have hgen : ∀ (n : Nat) (ls : List (List Item)),
          n ≤ 20 →
          (∀ b ∈ ls, ∀ x ∈ b, OVB ≤ x.2 + 2^2376) →
          ∀ a ∈ (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => pairs_step ls) n), ∀ x ∈ a, OVB ≤ x.2 + 2^(2376+n) := by
        intro n
        induction n with
        | zero => intro ls _ hb a ha x hx; exact hb a ha x hx
        | succ k ihk =>
          intro ls hn hb a ha x hx
          have hC2 : 2 * 2^(2376+k) ≤ OVB := by
            show 2 * 2^(2376+k) ≤ Nat.shiftLeft 1 2400
            have hp1 : (2:Nat) * 2^(2376+k) = 2^(2377+k) := by
              have he : 2377 + k = (2376 + k) + 1 := by omega
              rw [he, Nat.pow_succ']
            have hp2 : (2:Nat)^(2377+k) ≤ 2^2400 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hp3 : Nat.shiftLeft 1 2400 = 2^2400 := Nat.one_shiftLeft 2400
            omega
          have hstepb := mem_pairs_step_bound _ _ hC2 (ihk ls (by omega) hb) a ha x hx
          have hpow2 : (2:Nat) * 2^(2376+k) = 2^(2376+(k+1)) := by
            have he : 2376 + (k + 1) = (2376 + k) + 1 := by omega
            rw [he, Nat.pow_succ']
          omega
      exact hgen k ls0 (by omega) hbound
    have hstep : wsum (flat (pairs_step (Nat.rec (motive := fun _ => List (List Item)) ls0 (fun _ ls => pairs_step ls) k)))
        = wsum (flat (Nat.rec (motive := fun _ => List (List Item)) ls0 (fun _ ls => pairs_step ls) k)) := by
      rw [← wsumL_flat, ← wsumL_flat]
      simpa [pairs_step] using wsumL_pairs_step _ (by
        intro a ha b hb x hx y hy
        have hx2 := hbound_iter a ha x hx
        have hy2 := hbound_iter b hb y hy
        have hpow : (2:Nat)^(2376+k) ≤ 2^2399 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hOVB : OVB = 2 * 2^2399 := by
          show Nat.shiftLeft 1 2400 = 2 * 2^2399
          rw [← Nat.pow_succ']
          rfl
        omega)
    show wsum (flat (pairs_step (Nat.rec (motive := fun _ => List (List Item)) ls0 (fun _ ls => pairs_step ls) k))) = _
    rw [hstep]
    exact ih ls0 (by omega) hbound

theorem wsum_msortO : ∀ (l : List Item),
    (∀ x ∈ l, OVB ≤ x.2 + 2^2376) →
    wsum (msortO OVB l) = wsum l := by
  intro l hbound
  have heq : msortO OVB l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => pairs_step ls) 20) := by
    unfold msortO pairs_step
    rfl
  rw [heq]
  have h1 := iter_flat_wsum 20 (singles l) (by norm_num) (by
    intro a ha x hx
    exact hbound x (mem_singles l a x ha hx))
  rw [h1, wsum_singles]

end Distinct67.WPF

end Src_Distinct67_WPF_RunX6b
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

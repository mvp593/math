/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2evlen
section Src_Distinct67_WPF_RunY0
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

-- Generic Nat bsum bridge (Nat analogue of Part15g2's bsum_eq_sumI_of_len).
theorem ps_sumN : ∀ (l : List Nat) (o : Option Nat),
    ((List.rec (motive := fun _ => Option Nat → List Nat)
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun t _ ih o => Option.rec (ih (some t)) (fun a => Nat.add a t :: ih none) o) l) o).sum
    = Nat.add (match o with | none => 0 | some a => a) l.sum
  | [], none => by simp
  | [], some a => by simp
  | x :: xs, none => by
      dsimp only
      have h := ps_sumN xs (some x)
      rw [h]
      show Nat.add x xs.sum = Nat.add 0 (Nat.add x xs.sum)
      exact (Nat.zero_add _).symm
  | x :: xs, some a => by
      dsimp only
      have h := ps_sumN xs none
      show Nat.add (Nat.add a x) (List.sum _) = Nat.add a (Nat.add x xs.sum)
      rw [h]
      simp only [Nat.add_eq, Nat.zero_add]
      exact Nat.add_assoc a x xs.sum

theorem sum_pairSumN : ∀ l : List Nat, (pairSum Nat.add l).sum = l.sum := by
  intro l
  unfold pairSum
  have h := ps_sumN l none
  simpa using h

theorem ps_lenN : ∀ (l : List Nat) (o : Option Nat),
    2 * ((List.rec (motive := fun _ => Option Nat → List Nat)
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun t _ ih o => Option.rec (ih (some t)) (fun a => Nat.add a t :: ih none) o) l) o).length
    ≤ l.length + (match o with | none => 0 | some _ => 1) + 1
  | [], none => by simp
  | [], some a => by simp
  | x :: xs, none => by
      dsimp only
      have h := ps_lenN xs (some x)
      cases xs with
      | nil => simp at h ⊢
      | cons y ys =>
        simp only [List.length_cons] at h ⊢
        omega
  | x :: xs, some a => by
      dsimp only
      have h := ps_lenN xs none
      simp only [List.length_cons] at h ⊢
      omega

theorem pairSumN_len : ∀ l : List Nat, 2 * (pairSum Nat.add l).length ≤ l.length + 1 := by
  intro l
  unfold pairSum
  have h := ps_lenN l none
  simpa using h

theorem iter_sumN : ∀ (n : Nat) (l : List Nat),
    (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) n).sum = l.sum
  | 0, l => rfl
  | k + 1, l => by
      show (pairSum Nat.add (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) k)).sum = l.sum
      rw [sum_pairSumN]
      exact iter_sumN k l

theorem iter_lenN : ∀ (n : Nat) (l : List Nat),
    (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) n).length * 2^n + 1 ≤ l.length + 2^n
  | 0, l => by simp
  | k + 1, l => by
      show (pairSum Nat.add (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) k)).length * 2^(k+1) + 1 ≤ l.length + 2^(k+1)
      have h2 := pairSumN_len (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) k)
      have ih := iter_lenN k l
      have hp : (2:Nat)^(k+1) = 2 * 2^k := by rw [pow_succ']
      have hpos : 0 < 2^k := by positivity
      rw [hp]
      nlinarith [h2, ih, hpos]

theorem iter_singletonN : ∀ (n : Nat) (l : List Nat), l.length ≤ 2^n →
    (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) n).length ≤ 1 := by
  intro n l hl
  have h := iter_lenN n l
  by_contra hgt
  push Not at hgt
  have hmul : 2 * 2^n ≤ (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) n).length * 2^n :=
    Nat.mul_le_mul_right _ hgt
  omega

theorem bsumN_eq_sum : ∀ (l : List Nat), l.length ≤ 2^24 → bsum 0 Nat.add l = l.sum := by
  intro l hl
  have hlen := iter_singletonN 24 l hl
  have hsum := iter_sumN 24 l
  unfold bsum
  cases hiter : (Nat.rec (motive := fun _ => List Nat) l (fun _ ls => pairSum Nat.add ls) 24) with
  | nil =>
    simp only [List.head?_nil, Option.getD_none]
    rw [hiter] at hsum
    simp at hsum ⊢
    exact hsum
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
    simp at hsum ⊢
    exact hsum

theorem sumN_append : ∀ (a b : List Nat), (a ++ b).sum = a.sum + b.sum
  | [], _ => by simp
  | x :: xs, b => by
      simp only [List.cons_append, List.sum_cons]
      rw [sumN_append xs b]
      omega

theorem bsumN_append_of_len : ∀ (x y : List Nat),
    (x ++ y).length ≤ 2^24 → bsum 0 Nat.add (x ++ y) = bsum 0 Nat.add x + bsum 0 Nat.add y := by
  intro x y hlen
  rw [bsumN_eq_sum _ hlen, sumN_append,
    bsumN_eq_sum x (by have h2 : (x ++ y).length = x.length + y.length := List.length_append; omega),
    bsumN_eq_sum y (by have h2 : (x ++ y).length = x.length + y.length := List.length_append; omega)]

theorem take_drop_appendN : ∀ (l : List Ev) (a b : Nat),
    ((l.drop a).take b) ++ (l.drop (a + b)) = (l.drop a) := by
  intro l a b
  conv_rhs => rw [← List.take_append_drop b (l.drop a)]
  rw [List.drop_drop]

-- msortAdd preservation (analogue of Part15g2's wsum_msortO, but unconditional:
-- mergeAdd adds values, so no lower-bound hypothesis is needed).
def valAddL (l : List Item) : Nat := (l.map fun x => x.2 * 2 ^ x.1).sum

theorem valAddL_cons (x : Item) (l : List Item) :
    valAddL (x :: l) = (x.2 * 2 ^ x.1) + valAddL l := by
  simp [valAddL]

theorem valAddL_append (a b : List Item) :
    valAddL (a ++ b) = valAddL a + valAddL b := by
  simp [valAddL]

theorem mergeAdd_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    mergeAdd (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.add x.2 y.2) :: mergeAdd xs ys) (x :: mergeAdd xs (y :: ys)))
      (y :: mergeAdd (x :: xs) ys) := rfl

theorem mergeAdd_valAddL : ∀ (xs ys : List Item),
    valAddL (mergeAdd xs ys) = valAddL xs + valAddL ys := by
  intro xs
  induction xs with
  | nil => intro ys; simp [mergeAdd, valAddL]
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil => simp [mergeAdd, valAddL]
    | cons y ys ihy =>
      rw [mergeAdd_cons_cons]
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq_true_of_le hle, Bool.cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from by rw [heq]; exact Nat.beq_refl _, Bool.cond_true]
          rw [valAddL_cons, ihx ys, valAddL_cons, valAddL_cons, ← heq]
          show (x.2 + y.2) * 2 ^ x.1 + (valAddL xs + valAddL ys)
              = x.2 * 2 ^ x.1 + valAddL xs + (y.2 * 2 ^ x.1 + valAddL ys)
          rw [Nat.add_mul]
          omega
        · rw [show Nat.beq x.1 y.1 = false from by
              cases h : Nat.beq x.1 y.1 with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true h) heq, Bool.cond_false]
          rw [valAddL_cons, ihx (y :: ys), valAddL_cons, valAddL_cons]
          omega
      · rw [show Nat.ble x.1 y.1 = false from by
            cases h : Nat.ble x.1 y.1 with
            | false => rfl
            | true => exact absurd (Nat.le_of_ble_eq_true h) hle, Bool.cond_false]
        rw [valAddL_cons, ihy, valAddL_cons, valAddL_cons]
        omega

noncomputable def mpAddL (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeAdd a l :: ih none) o) ls

def valsAddL (ls : List (List Item)) : Nat := (ls.map valAddL).sum

theorem valsAddL_cons (l : List Item) (ls : List (List Item)) :
    valsAddL (l :: ls) = valAddL l + valsAddL ls := by
  simp [valsAddL]

theorem mpAddL_valAddL : ∀ (ls : List (List Item)) (o : Option (List Item)),
    valsAddL (mpAddL ls o) = (match o with | none => 0 | some a => valAddL a) + valsAddL ls
  | [], none => by simp [mpAddL, valsAddL]
  | [], some a => by simp [mpAddL, valsAddL]
  | l :: ls, none => by
      have h := mpAddL_valAddL ls (some l)
      have e : mpAddL (l :: ls) none = mpAddL ls (some l) := rfl
      rw [e, h]
      simp only [valsAddL_cons]
      omega
  | l :: ls, some a => by
      have h3 := mpAddL_valAddL ls none
      have hmerge : valAddL (mergeAdd a l) = valAddL a + valAddL l := mergeAdd_valAddL a l
      have e : mpAddL (l :: ls) (some a) = mergeAdd a l :: mpAddL ls none := rfl
      rw [e]
      simp only [valsAddL_cons] at h3 ⊢
      rw [hmerge, h3]
      omega

theorem iterAddL_valAddL : ∀ (k : Nat) (ls : List (List Item)),
    valsAddL (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAddL ls none) k) = valsAddL ls
  | 0, _ => rfl
  | k + 1, ls => by
      have h1 := iterAddL_valAddL k ls
      have h2 := mpAddL_valAddL (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpAddL ls none) k) none
      rw [h2, h1]
      simp

theorem singles_valsAddL : ∀ l : List Item, valsAddL (singles l) = valAddL l
  | [] => by simp [singles, valsAddL, valAddL]
  | x :: l => by
      have h := singles_valsAddL l
      have e : singles (x :: l) = [x] :: singles l := rfl
      rw [e, valsAddL_cons, h, valAddL_cons]
      simp [valAddL]

theorem flat_valsAddL : ∀ ls : List (List Item),
    valAddL (flat ls) = valsAddL ls := by
  intro ls
  induction ls with
  | nil => simp [flat, valsAddL, valAddL]
  | cons l ls ih =>
      have e : flat (l :: ls) = l ++ flat ls := rfl
      rw [e, valAddL_append, ih, valsAddL_cons]

theorem msortAdd_valAddL (l : List Item) : valAddL (msortAdd l) = valAddL l := by
  have e : msortAdd l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpAddL ls none) 20) := rfl
  rw [e, flat_valsAddL, iterAddL_valAddL, singles_valsAddL]

theorem shl_eq_mul_pow (x : Item) : Nat.shiftLeft x.2 x.1 = x.2 * 2 ^ x.1 :=
  Nat.shiftLeft_eq x.2 x.1

theorem eiL_sorted_eq_valAddL (l : List Item) :
    ((msortAdd l).map fun x => Nat.shiftLeft x.2 x.1).sum = valAddL l := by
  have hmap : (msortAdd l).map (fun x => Nat.shiftLeft x.2 x.1)
      = (msortAdd l).map (fun x => x.2 * 2 ^ x.1) :=
    List.map_congr_left (fun x _ => shl_eq_mul_pow x)
  rw [hmap]
  exact msortAdd_valAddL l

-- acc-fold lifts for the EI producer folds (mirror Part15g2fin's bpItemsFast_append_acc)
theorem eiPureFast_append : ∀ (x y : List Ev), eiPureFast (x ++ y) = eiPureFast x ++ eiPureFast y := by
  intro x y
  induction x with
  | nil => rfl
  | cons e x ih =>
    simp only [List.cons_append]
    dsimp only [eiPureFast]
    by_cases hpure : e.pure = true
    · simp only [hpure, Bool.cond_true, List.cons_append]
      have hih := ih
      unfold eiPureFast at hih
      rw [hih]
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      simp only [hpure', Bool.cond_false]
      have hih := ih
      unfold eiPureFast at hih
      rw [hih]

theorem eiKFast_append : ∀ (cl q : Nat) (x y : List Ev),
    eiKFast cl q (x ++ y) = eiKFast cl q x ++ eiKFast cl q y := by
  intro cl q x y
  induction x with
  | nil => rfl
  | cons e x ih =>
    simp only [List.cons_append]
    dsimp only [eiKFast]
    by_cases hpure : e.pure = true
    · simp only [hpure, Bool.cond_true]
      have hih := ih
      unfold eiKFast at hih
      rw [hih]
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      simp only [hpure', Bool.cond_false]
      by_cases hnoK : noK e = true
      · simp only [hnoK, Bool.cond_true]
        have hih := ih
        unfold eiKFast at hih
        rw [hih]
      · have hnoK' : noK e = false := by
          cases h : noK e with
          | false => rfl
          | true => exact absurd h hnoK
        simp only [hnoK', Bool.cond_false, List.cons_append]
        have hih := ih
        unfold eiKFast at hih
        rw [hih]

theorem eiLocFast_append : ∀ (qo qe : Nat) (x y : List Ev),
    eiLocFast qo qe (x ++ y) = eiLocFast qo qe x ++ eiLocFast qo qe y := by
  intro qo qe x y
  induction x with
  | nil => rfl
  | cons e x ih =>
    simp only [List.cons_append]
    dsimp only [eiLocFast]
    by_cases hpure : e.pure = true
    · simp only [hpure, Bool.cond_true]
      have hih := ih
      unfold eiLocFast at hih
      rw [hih]
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      simp only [hpure', Bool.cond_false]
      by_cases hnoK : noK e = true
      · simp only [hnoK, Bool.cond_true]
        by_cases hcp : e.cp = true
        · simp only [hcp, Bool.cond_true]
          by_cases hn1 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true
          · simp only [hn1, Bool.cond_true]
            by_cases hn0 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true
            · simp only [hn0, Bool.cond_true]
              have hih := ih
              unfold eiLocFast at hih
              rw [hih]
            · have hn0' : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = false := by
                cases h : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 with
                | false => rfl
                | true => exact absurd h hn0
              simp only [hn0', Bool.cond_false, List.cons_append]
              have hih := ih
              unfold eiLocFast at hih
              rw [hih]
          · have hn1' : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 = false := by
              cases h : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 with
              | false => rfl
              | true => exact absurd h hn1
            simp only [hn1', Bool.cond_false]
            by_cases hn0 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true
            · simp only [hn0, Bool.cond_true, List.cons_append]
              have hih := ih
              unfold eiLocFast at hih
              rw [hih]
            · have hn0' : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = false := by
                cases h : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 with
                | false => rfl
                | true => exact absurd h hn0
              simp only [hn0', Bool.cond_false, List.cons_append]
              have hih := ih
              unfold eiLocFast at hih
              rw [hih]
        · have hcp' : e.cp = false := by
            cases h : e.cp with
            | false => rfl
            | true => exact absurd h hcp
          simp only [hcp', Bool.cond_false]
          by_cases hn2 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 = true
          · simp only [hn2, Bool.cond_true]
            by_cases hn1 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = true
            · simp only [hn1, Bool.cond_true]
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true
              · simp only [hn0, Bool.cond_true]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
              · have hn0' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = false := by
                  cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 with
                  | false => rfl
                  | true => exact absurd h hn0
                simp only [hn0', Bool.cond_false, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
            · have hn1' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = false := by
                cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 with
                | false => rfl
                | true => exact absurd h hn1
              simp only [hn1', Bool.cond_false]
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true
              · simp only [hn0, Bool.cond_true, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
              · have hn0' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = false := by
                  cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 with
                  | false => rfl
                  | true => exact absurd h hn0
                simp only [hn0', Bool.cond_false, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
          · have hn2' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 = false := by
              cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 with
              | false => rfl
              | true => exact absurd h hn2
            simp only [hn2', Bool.cond_false, List.cons_append]
            by_cases hn1 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = true
            · simp only [hn1, Bool.cond_true]
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true
              · simp only [hn0, Bool.cond_true, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
              · have hn0' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = false := by
                  cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 with
                  | false => rfl
                  | true => exact absurd h hn0
                simp only [hn0', Bool.cond_false, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
            · have hn1' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = false := by
                cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 with
                | false => rfl
                | true => exact absurd h hn1
              simp only [hn1', Bool.cond_false, List.cons_append]
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true
              · simp only [hn0, Bool.cond_true, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
              · have hn0' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = false := by
                  cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 with
                  | false => rfl
                  | true => exact absurd h hn0
                simp only [hn0', Bool.cond_false, List.cons_append]
                have hih := ih
                unfold eiLocFast at hih
                rw [hih]
      · have hnoK' : noK e = false := by
          cases h : noK e with
          | false => rfl
          | true => exact absurd h hnoK
        simp only [hnoK', Bool.cond_false]
        have hih := ih
        unfold eiLocFast at hih
        rw [hih]

-- length bounds: producer output length ≤ input length (segment ≤ 2000 ≤ 2^24)
theorem eiPureFast_len_le : ∀ (s : List Ev), (eiPureFast s).length ≤ s.length := by
  intro s
  induction s with
  | nil => exact Nat.le_refl _
  | cons e s ih =>
    by_cases hpure : e.pure = true
    · have h1 : eiPureFast (e :: s) = (Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd) :: eiPureFast s := by
        show (List.rec (motive := fun _ => List Nat) [] (fun e _ ih => cond e.pure (Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd :: ih) ih) (e :: s)) = _
        simp only [hpure, Bool.cond_true]
        rfl
      rw [h1]
      simp only [List.length_cons]
      omega
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      have h1 : eiPureFast (e :: s) = eiPureFast s := by
        show (List.rec (motive := fun _ => List Nat) [] (fun e _ ih => cond e.pure (Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd :: ih) ih) (e :: s)) = _
        simp only [hpure', Bool.cond_false]
        rfl
      rw [h1]
      simp only [List.length_cons]
      omega

theorem eiKFast_len_le : ∀ (cl q : Nat) (s : List Ev), (eiKFast cl q s).length ≤ s.length := by
  intro cl q s
  induction s with
  | nil => exact Nat.le_refl _
  | cons e s ih =>
    by_cases hpure : e.pure = true
    · have h1 : eiKFast cl q (e :: s) = eiKFast cl q s := by
        show (List.rec (motive := fun _ => List Nat) [] (fun e _ ih => cond e.pure ih (cond (noK e) ih (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd :: ih))) (e :: s)) = _
        simp only [hpure, Bool.cond_true]
        rfl
      rw [h1]
      simp only [List.length_cons]
      omega
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      by_cases hnoK : noK e = true
      · have h1 : eiKFast cl q (e :: s) = eiKFast cl q s := by
          show (List.rec (motive := fun _ => List Nat) [] (fun e _ ih => cond e.pure ih (cond (noK e) ih (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd :: ih))) (e :: s)) = _
          simp only [hpure', hnoK, Bool.cond_false, Bool.cond_true]
          rfl
        rw [h1]
        simp only [List.length_cons]
        omega
      · have hnoK' : noK e = false := by
          cases h : noK e with
          | false => rfl
          | true => exact absurd h hnoK
        have h1 : eiKFast cl q (e :: s) = (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd) :: eiKFast cl q s := by
          show (List.rec (motive := fun _ => List Nat) [] (fun e _ ih => cond e.pure ih (cond (noK e) ih (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd :: ih))) (e :: s)) = _
          simp only [hpure', hnoK', Bool.cond_false]
          rfl
        rw [h1]
        simp only [List.length_cons]
        omega

theorem eiLocFast_len_le3 : ∀ (qo qe : Nat) (s : List Ev),
    (eiLocFast qo qe s).length ≤ 3 * s.length := by
  intro qo qe s
  induction s with
  | nil => exact Nat.le_refl _
  | cons e s ih =>
    by_cases hpure : e.pure = true
    · have h1 : eiLocFast qo qe (e :: s) = eiLocFast qo qe s := by
        unfold eiLocFast
        simp only [hpure, cond_true]
      rw [h1]
      simp only [List.length_cons] at ih ⊢
      omega
    · have hpure' : e.pure = false := by
        cases h : e.pure with
        | false => rfl
        | true => exact absurd h hpure
      by_cases hnoK : noK e = true
      · by_cases hcp : e.cp = true
        · dsimp only [eiLocFast]
          unfold eiLocFast at ih
          dsimp only at ih
          simp only [hpure', hnoK, hcp, cond_false, cond_true]
          by_cases hn1 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true
          · simp only [hn1, cond_true]
            by_cases hn0 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true <;>
              simp only [hn0, cond_true, cond_false, hpure', hnoK, hcp, List.length_cons] <;> omega
          · have hn1' : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 = false := by
              cases h : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x1 e.y1) (uvalS qo qe e.x2 e.y2)).1)).1 0 with
              | false => rfl
              | true => exact absurd h hn1
            simp only [hn1', cond_false]
            by_cases hn0 : Nat.beq (strip64N (Int.natAbs (subS (uvalS qo qe e.x0 e.y0) (uvalS qo qe e.x2 e.y2)).1)).1 0 = true <;>
              simp only [hn0, cond_true, cond_false, hpure', hnoK, List.length_cons] <;> omega
        · have hcp' : e.cp = false := by
            cases h : e.cp with
            | false => rfl
            | true => exact absurd h hcp
          dsimp only [eiLocFast]
          unfold eiLocFast at ih
          dsimp only at ih
          simp only [hpure', hnoK, hcp', cond_false]
          by_cases hn2 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 = true
          · simp only [hn2, cond_true]
            by_cases hn1 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = true <;>
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true <;>
              simp only [hn0, hn1, cond_true, cond_false, hpure', hnoK, List.length_cons] <;> omega
          · have hn2' : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 = false := by
              cases h : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x2 e.y2).1)).1 0 with
              | false => rfl
              | true => exact absurd h hn2
            simp only [hn2', cond_false]
            by_cases hn1 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x1 e.y1).1)).1 0 = true <;>
              by_cases hn0 : Nat.beq (strip64N (Int.natAbs (uvalS qo qe e.x0 e.y0).1)).1 0 = true <;>
              simp only [hn0, hn1, cond_true, cond_false, hpure', hnoK, List.length_cons] <;> omega
      · have hnoK' : noK e = false := by
          cases h : noK e with
          | false => rfl
          | true => exact absurd h hnoK
        have h1 : eiLocFast qo qe (e :: s) = eiLocFast qo qe s := by
          unfold eiLocFast
          simp only [hpure', hnoK', cond_false]
        rw [h1]
        simp only [List.length_cons] at ih ⊢
        omega

theorem eiSeg_len_le : ∀ (a b : Nat),
    ((bpEvs.drop a).take (b - a)).length ≤ 2000 →
    (eiPureFast ((bpEvs.drop a).take (b - a))).length ≤ 2^24 ∧
    (eiKFast bpScalars.1 bpScalars.2.1 ((bpEvs.drop a).take (b - a))).length ≤ 2^24 ∧
    ((eiLocFast bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop a).take (b - a))).map (fun x => Nat.shiftLeft x.2 x.1)).length ≤ 2^24 := by
  intro a b hlen
  refine ⟨?_, ?_, ?_⟩
  · have h1 := eiPureFast_len_le ((bpEvs.drop a).take (b - a))
    omega
  · have h1 := eiKFast_len_le bpScalars.1 bpScalars.2.1 ((bpEvs.drop a).take (b - a))
    omega
  · rw [List.length_map]
    have h1 := eiLocFast_len_le3 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 ((bpEvs.drop a).take (b - a))
    omega

end Distinct67.WPF
end Src_Distinct67_WPF_RunY0
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

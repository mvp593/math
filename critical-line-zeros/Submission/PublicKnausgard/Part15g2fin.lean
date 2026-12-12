/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part15g2evlen
section Src_Distinct67_WPF_RunX6fin
namespace Distinct67.WPF
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem wsum_map : ∀ l : List Item,
    wsum l = sumI (l.map fun x => Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))
  | [] => rfl
  | x :: xs => by
      show Int.add _ (wsum xs) = Int.add _ (sumI _)
      rw [wsum_map xs]

def wtermOf (x : Item) : Int :=
  Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1))

theorem sumI_map_append_acc : ∀ (a : List Ev) (acc : List Item),
    sumI (((List.rec (motive := fun _ => List Item) acc
      (fun e _ ih =>
        cond (e.cp && !Nat.beq (Int.natAbs e.on) 0)
          (cond e.pure
            (cond (Nat.beq e.x2 OV) ih
              ((Nat.add e.ot bpScalars.2.2.2.2.2.2.2, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat bpScalars.2.2.2.2.2.2.1)) e.on) (Int.ofNat OVB))) :: ih))
            (cond (noK e)
              (let us := uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2
               let un := strip64I us.1
               cond (Nat.beq (Int.natAbs un.1) 0) ih
                 (let m := Int.mul (Int.neg (Int.mul (Int.ofNat bpScalars.2.2.1) un.1)) e.on
                  (Nat.add (Nat.add e.ot bpScalars.2.2.2.1) (Nat.add us.2 un.2), Int.toNat (Int.add m (Int.ofNat OVB))) :: ih))
              (let vn := strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)
               cond (Nat.beq (Int.natAbs vn.1) 0) ih
                 ((Nat.add e.ot vn.2, Int.toNat (Int.add (Int.mul vn.1 e.on) (Int.ofNat OVB))) :: ih))))
          ih) a).map wtermOf))
    = Int.add (sumI (acc.map wtermOf))
        (sumI (((List.rec (motive := fun _ => List Item) []
      (fun e _ ih =>
        cond (e.cp && !Nat.beq (Int.natAbs e.on) 0)
          (cond e.pure
            (cond (Nat.beq e.x2 OV) ih
              ((Nat.add e.ot bpScalars.2.2.2.2.2.2.2, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat bpScalars.2.2.2.2.2.2.1)) e.on) (Int.ofNat OVB))) :: ih))
            (cond (noK e)
              (let us := uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2
               let un := strip64I us.1
               cond (Nat.beq (Int.natAbs un.1) 0) ih
                 (let m := Int.mul (Int.neg (Int.mul (Int.ofNat bpScalars.2.2.1) un.1)) e.on
                  (Nat.add (Nat.add e.ot bpScalars.2.2.2.1) (Nat.add us.2 un.2), Int.toNat (Int.add m (Int.ofNat OVB))) :: ih))
              (let vn := strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)
               cond (Nat.beq (Int.natAbs vn.1) 0) ih
                 ((Nat.add e.ot vn.2, Int.toNat (Int.add (Int.mul vn.1 e.on) (Int.ofNat OVB))) :: ih))))
          ih) a).map wtermOf))) := by
  intro a
  induction a with
  | nil => intro acc; simp [sumI]
  | cons e a ih =>
    intro acc
    dsimp only
    by_cases hcp : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = true
    · simp only [hcp, cond_true]
      by_cases hpure : e.pure = true
      · simp only [hpure, cond_true]
        by_cases hx2 : Nat.beq e.x2 OV = true
        · simp only [hx2, cond_true]
          exact ih acc
        · have hx2' : Nat.beq e.x2 OV = false := by
            cases h : Nat.beq e.x2 OV with
            | false => rfl
            | true => exact absurd h hx2
          simp only [hx2', cond_false]
          show Int.add _ (sumI _) = Int.add _ (Int.add _ (sumI _))
          rw [ih acc]
          simp [sumI, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · have hpure' : e.pure = false := by
          cases h : e.pure with
          | false => rfl
          | true => exact absurd h hpure
        simp only [hpure', cond_false]
        by_cases hnoK : noK e = true
        · simp only [hnoK, cond_true]
          by_cases hun : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = true
          · simp only [hun, cond_true]
            exact ih acc
          · have hun' : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 with
              | false => rfl
              | true => exact absurd h hun
            simp only [hun', cond_false]
            show Int.add _ (sumI _) = Int.add _ (Int.add _ (sumI _))
            rw [ih acc]
            simp [sumI, Int.add_assoc, Int.add_comm, Int.add_left_comm]
        · have hnoK' : noK e = false := by
            cases h : noK e with
            | false => rfl
            | true => exact absurd h hnoK
          simp only [hnoK', cond_false]
          by_cases hvn : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = true
          · simp only [hvn, cond_true]
            exact ih acc
          · have hvn' : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 with
              | false => rfl
              | true => exact absurd h hvn
            simp only [hvn', cond_false]
            show Int.add _ (sumI _) = Int.add _ (Int.add _ (sumI _))
            rw [ih acc]
            simp [sumI, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    · have hcp' : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = false := by
        cases h : (e.cp && !Nat.beq (Int.natAbs e.on) 0) with
        | false => rfl
        | true => exact absurd h hcp
      simp only [hcp', cond_false]
      exact ih acc

-- generic lemmas for the assembly (appended to fin before cert_bp_ok)
theorem bpItemsFast_append_acc : ∀ (a : List Ev) (acc : List Item),
    (List.rec (motive := fun _ => List Item) acc
      (fun e _ ih =>
        cond (e.cp && !Nat.beq (Int.natAbs e.on) 0)
          (cond e.pure
            (cond (Nat.beq e.x2 OV) ih
              ((Nat.add e.ot bpScalars.2.2.2.2.2.2.2, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat bpScalars.2.2.2.2.2.2.1)) e.on) (Int.ofNat OVB))) :: ih))
            (cond (noK e)
              (let us := uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2
               let un := strip64I us.1
               cond (Nat.beq (Int.natAbs un.1) 0) ih
                 (let m := Int.mul (Int.neg (Int.mul (Int.ofNat bpScalars.2.2.1) un.1)) e.on
                  (Nat.add (Nat.add e.ot bpScalars.2.2.2.1) (Nat.add us.2 un.2), Int.toNat (Int.add m (Int.ofNat OVB))) :: ih))
              (let vn := strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)
               cond (Nat.beq (Int.natAbs vn.1) 0) ih
                 ((Nat.add e.ot vn.2, Int.toNat (Int.add (Int.mul vn.1 e.on) (Int.ofNat OVB))) :: ih))))
          ih) a)
    = bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 a ++ acc := by
  intro a
  induction a with
  | nil => intro acc; simp [bpItemsFast]
  | cons e a ih =>
    intro acc
    dsimp only [bpItemsFast]
    by_cases hcp : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = true
    · simp only [hcp, cond_true]
      by_cases hpure : e.pure = true
      · simp only [hpure, cond_true]
        by_cases hx2 : Nat.beq e.x2 OV = true
        · simp only [hx2, cond_true]
          exact ih acc
        · have hx2' : Nat.beq e.x2 OV = false := by
            cases h : Nat.beq e.x2 OV with
            | false => rfl
            | true => exact absurd h hx2
          simp only [hx2', cond_false]
          rw [ih acc]
          rfl
      · have hpure' : e.pure = false := by
          cases h : e.pure with
          | false => rfl
          | true => exact absurd h hpure
        simp only [hpure', cond_false]
        by_cases hnoK : noK e = true
        · simp only [hnoK, cond_true]
          by_cases hun : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = true
          · simp only [hun, cond_true]
            exact ih acc
          · have hun' : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 with
              | false => rfl
              | true => exact absurd h hun
            simp only [hun', cond_false]
            rw [ih acc]
            rfl
        · have hnoK' : noK e = false := by
            cases h : noK e with
            | false => rfl
            | true => exact absurd h hnoK
          simp only [hnoK', cond_false]
          by_cases hvn : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = true
          · simp only [hvn, cond_true]
            exact ih acc
          · have hvn' : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 with
              | false => rfl
              | true => exact absurd h hvn
            simp only [hvn', cond_false]
            rw [ih acc]
            rfl
    · have hcp' : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = false := by
        cases h : (e.cp && !Nat.beq (Int.natAbs e.on) 0) with
        | false => rfl
        | true => exact absurd h hcp
      simp only [hcp', cond_false]
      exact ih acc

theorem bpItemsFast_nil_eq : ∀ (a b c d e f g h : Nat),
    bpItemsFast a b c d e f g h [] = [] := fun _ _ _ _ _ _ _ _ => rfl

theorem bpTerms_nil : bpTerms ([] : List Ev) = [] := rfl

theorem bpTerms_append : ∀ (x y : List Ev), bpTerms (x ++ y) = bpTerms x ++ bpTerms y := by
  intro x y
  induction x with
  | nil =>
    simp only [List.nil_append, bpTerms_nil, List.nil_append]
  | cons e x ih =>
    simp only [List.cons_append]
    dsimp only [bpTerms, bpItemsFast]
    by_cases hcp : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = true
    · simp only [hcp, cond_true]
      by_cases hpure : e.pure = true
      · simp only [hpure, cond_true]
        by_cases hx2 : Nat.beq e.x2 OV = true
        · simp only [hx2, cond_true]
          exact ih
        · have hx2' : Nat.beq e.x2 OV = false := by
            cases h : Nat.beq e.x2 OV with
            | false => rfl
            | true => exact absurd h hx2
          simp only [hx2', cond_false, List.map_cons, List.cons_append]
          have hih := ih
          unfold bpTerms bpItemsFast at hih
          rw [hih]
      · have hpure' : e.pure = false := by
          cases h : e.pure with
          | false => rfl
          | true => exact absurd h hpure
        simp only [hpure', cond_false]
        by_cases hnoK : noK e = true
        · simp only [hnoK, cond_true]
          by_cases hun : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = true
          · simp only [hun, cond_true]
            exact ih
          · have hun' : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 with
              | false => rfl
              | true => exact absurd h hun
            simp only [hun', cond_false, List.map_cons, List.cons_append]
            have hih := ih
            unfold bpTerms bpItemsFast at hih
            rw [hih]
        · have hnoK' : noK e = false := by
            cases h : noK e with
            | false => rfl
            | true => exact absurd h hnoK
          simp only [hnoK', cond_false]
          by_cases hvn : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = true
          · simp only [hvn, cond_true]
            exact ih
          · have hvn' : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 with
              | false => rfl
              | true => exact absurd h hvn
            simp only [hvn', cond_false, List.map_cons, List.cons_append]
            have hih := ih
            unfold bpTerms bpItemsFast at hih
            rw [hih]
    · have hcp' : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = false := by
        cases h : (e.cp && !Nat.beq (Int.natAbs e.on) 0) with
        | false => rfl
        | true => exact absurd h hcp
      simp only [hcp', cond_false]
      exact ih

theorem sumI_append3 : ∀ (a b c : List Int),
    sumI (a ++ b ++ c) = Int.add (Int.add (sumI a) (sumI b)) (sumI c) := by
  intro a b c
  rw [sumI_append (a ++ b) c, sumI_append a b]

theorem take_drop_append : ∀ (l : List Ev) (a b : Nat),
    ((l.drop a).take b) ++ (l.drop (a + b)) = (l.drop a) := by
  intro l a b
  conv_rhs => rw [← List.take_append_drop b (l.drop a)]
  rw [List.drop_drop]

theorem bsum_append_of_len : ∀ (x y : List Int),
    (x ++ y).length ≤ 2^24 → bsum 0 Int.add (x ++ y) = Int.add (bsum 0 Int.add x) (bsum 0 Int.add y) := by
  intro x y hlen
  rw [bsum_eq_sumI_of_len (x ++ y) hlen, sumI_append,
    bsum_eq_sumI_of_len x (by
      have hlen2 : (x ++ y).length = x.length + y.length := List.length_append
      omega),
    bsum_eq_sumI_of_len y (by
      have hlen2 : (x ++ y).length = x.length + y.length := List.length_append
      omega)]

theorem wsum_eq_sumI_terms : ∀ (l : List Ev),
    wsum (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 l)
      = sumI (bpTerms l) := by
  intro l
  rw [wsum_map]
  rfl

theorem bpItemsFast_sub_len : ∀ {s t : List Ev}, s.Sublist t →
    (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 s).length
      ≤ (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 t).length := by
  intro s t hst
  simp only [bpItemsFast]
  induction hst with
  | slnil => simp [bpItemsFast]
  | cons e h ih =>
    by_cases hcp : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = true
    · simp only [hcp, cond_true]
      by_cases hpure : e.pure = true
      · simp only [hpure, cond_true]
        by_cases hx2 : Nat.beq e.x2 OV = true
        · simp only [hx2, cond_true]
          exact ih
        · have hx2' : Nat.beq e.x2 OV = false := by
            cases h : Nat.beq e.x2 OV with
            | false => rfl
            | true => exact absurd h hx2
          simp only [hx2', cond_false, List.length_cons]
          omega
      · have hpure' : e.pure = false := by
          cases h : e.pure with
          | false => rfl
          | true => exact absurd h hpure
        simp only [hpure', cond_false]
        by_cases hnoK : noK e = true
        · simp only [hnoK, cond_true]
          by_cases hun : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = true
          · simp only [hun, cond_true]
            exact ih
          · have hun' : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 with
              | false => rfl
              | true => exact absurd h hun
            simp only [hun', cond_false, List.length_cons]
            omega
        · have hnoK' : noK e = false := by
            cases h : noK e with
            | false => rfl
            | true => exact absurd h hnoK
          simp only [hnoK', cond_false]
          by_cases hvn : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = true
          · simp only [hvn, cond_true]
            exact ih
          · have hvn' : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 with
              | false => rfl
              | true => exact absurd h hvn
            simp only [hvn', cond_false, List.length_cons]
            omega
    · have hcp' : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = false := by
        cases h : (e.cp && !Nat.beq (Int.natAbs e.on) 0) with
        | false => rfl
        | true => exact absurd h hcp
      simp only [hcp', cond_false]
      exact ih
  | cons_cons e h ih =>
    by_cases hcp : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = true
    · simp only [hcp, cond_true]
      by_cases hpure : e.pure = true
      · simp only [hpure, cond_true]
        by_cases hx2 : Nat.beq e.x2 OV = true
        · simp only [hx2, cond_true]
          exact ih
        · have hx2' : Nat.beq e.x2 OV = false := by
            cases h : Nat.beq e.x2 OV with
            | false => rfl
            | true => exact absurd h hx2
          simp only [hx2', cond_false, List.length_cons]
          omega
      · have hpure' : e.pure = false := by
          cases h : e.pure with
          | false => rfl
          | true => exact absurd h hpure
        simp only [hpure', cond_false]
        by_cases hnoK : noK e = true
        · simp only [hnoK, cond_true]
          by_cases hun : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = true
          · simp only [hun, cond_true]
            exact ih
          · have hun' : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (uvalS bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 e.x2 e.y2).1).1) 0 with
              | false => rfl
              | true => exact absurd h hun
            simp only [hun', cond_false, List.length_cons]
            omega
        · have hnoK' : noK e = false := by
            cases h : noK e with
            | false => rfl
            | true => exact absurd h hnoK
          simp only [hnoK', cond_false]
          by_cases hvn : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = true
          · simp only [hvn, cond_true]
            exact ih
          · have hvn' : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 = false := by
              cases h : Nat.beq (Int.natAbs (strip64I (vval bpScalars.1 bpScalars.2.1 e.k2 e.x2 e.y2)).1) 0 with
              | false => rfl
              | true => exact absurd h hvn
            simp only [hvn', cond_false, List.length_cons]
            omega
    · have hcp' : (e.cp && !Nat.beq (Int.natAbs e.on) 0) = false := by
        cases h : (e.cp && !Nat.beq (Int.natAbs e.on) 0) with
        | false => rfl
        | true => exact absurd h hcp
      simp only [hcp', cond_false]
      exact ih

theorem bpTerms_len_le_of_sub : ∀ (a b : Nat),
    (bpTerms ((bpEvs.drop a).take (b - a))).length ≤ 2^24 := by
  intro a b
  calc (bpTerms ((bpEvs.drop a).take (b - a))).length
      = (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 ((bpEvs.drop a).take (b - a))).length := by
        show ((bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 ((bpEvs.drop a).take (b - a))).map _).length = _
        rw [List.length_map]
    _ ≤ (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 bpEvs).length := by
        have hsub : ((bpEvs.drop a).take (b - a)).Sublist bpEvs :=
          List.Sublist.trans (List.take_sublist _ _) (List.drop_sublist a bpEvs)
        exact bpItemsFast_sub_len hsub
    _ = (bpTerms bpEvs).length := by
        show _ = ((bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 bpEvs).map _).length
        rw [List.length_map]
    _ ≤ 2^24 := bp_len_le

theorem bpEvs_decomp : bpEvs = ((bpEvs.drop 0).take 2000) ++ ((bpEvs.drop 2000).take 2000) ++ ((bpEvs.drop 4000).take 2000) ++ ((bpEvs.drop 6000).take 2000) ++ ((bpEvs.drop 8000).take 2000) ++ ((bpEvs.drop 10000).take 2000) ++ ((bpEvs.drop 12000).take 2000) ++ ((bpEvs.drop 14000).take 2000) ++ ((bpEvs.drop 16000).take 2000) ++ ((bpEvs.drop 18000).take 2000) ++ ((bpEvs.drop 20000).take 2000) ++ ((bpEvs.drop 22000).take 2000) ++ ((bpEvs.drop 24000).take 2000) ++ ((bpEvs.drop 26000).take 2000) ++ ((bpEvs.drop 28000).take 2000) ++ ((bpEvs.drop 30000).take 2000) ++ ((bpEvs.drop 32000).take 2000) ++ ((bpEvs.drop 34000).take 2000) ++ ((bpEvs.drop 36000).take 2000) ++ ((bpEvs.drop 38000).take 1000) ++ ((bpEvs.drop 39000).take 1000) ++ ((bpEvs.drop 40000).take 1000) ++ ((bpEvs.drop 41000).take 500) ++ ((bpEvs.drop 41500).take 500) ++ ((bpEvs.drop 42000).take 225) ++ ((bpEvs.drop 42225).take 226) ++ (bpEvs.drop 42451) := by
  have hstep : ∀ a b : Nat, a ≤ b → ((bpEvs.drop a).take (b - a)) ++ (bpEvs.drop b) = bpEvs.drop a := by
    intro a b hab
    have h := take_drop_append bpEvs a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  conv_lhs => rw [← List.drop_zero (l := bpEvs)]
  conv_lhs => rw [← hstep 0 2000 (by norm_num)]
  conv_lhs => rw [← hstep 2000 4000 (by norm_num)]
  conv_lhs => rw [← hstep 4000 6000 (by norm_num)]
  conv_lhs => rw [← hstep 6000 8000 (by norm_num)]
  conv_lhs => rw [← hstep 8000 10000 (by norm_num)]
  conv_lhs => rw [← hstep 10000 12000 (by norm_num)]
  conv_lhs => rw [← hstep 12000 14000 (by norm_num)]
  conv_lhs => rw [← hstep 14000 16000 (by norm_num)]
  conv_lhs => rw [← hstep 16000 18000 (by norm_num)]
  conv_lhs => rw [← hstep 18000 20000 (by norm_num)]
  conv_lhs => rw [← hstep 20000 22000 (by norm_num)]
  conv_lhs => rw [← hstep 22000 24000 (by norm_num)]
  conv_lhs => rw [← hstep 24000 26000 (by norm_num)]
  conv_lhs => rw [← hstep 26000 28000 (by norm_num)]
  conv_lhs => rw [← hstep 28000 30000 (by norm_num)]
  conv_lhs => rw [← hstep 30000 32000 (by norm_num)]
  conv_lhs => rw [← hstep 32000 34000 (by norm_num)]
  conv_lhs => rw [← hstep 34000 36000 (by norm_num)]
  conv_lhs => rw [← hstep 36000 38000 (by norm_num)]
  conv_lhs => rw [← hstep 38000 39000 (by norm_num)]
  conv_lhs => rw [← hstep 39000 40000 (by norm_num)]
  conv_lhs => rw [← hstep 40000 41000 (by norm_num)]
  conv_lhs => rw [← hstep 41000 41500 (by norm_num)]
  conv_lhs => rw [← hstep 41500 42000 (by norm_num)]
  conv_lhs => rw [← hstep 42000 42225 (by norm_num)]
  conv_lhs => rw [← hstep 42225 42451 (by norm_num)]
  simp only [List.append_assoc]

theorem bpTerms_decomp : bpTerms bpEvs = (bpTerms ((bpEvs.drop 0).take 2000)) ++ (bpTerms ((bpEvs.drop 2000).take 2000)) ++ (bpTerms ((bpEvs.drop 4000).take 2000)) ++ (bpTerms ((bpEvs.drop 6000).take 2000)) ++ (bpTerms ((bpEvs.drop 8000).take 2000)) ++ (bpTerms ((bpEvs.drop 10000).take 2000)) ++ (bpTerms ((bpEvs.drop 12000).take 2000)) ++ (bpTerms ((bpEvs.drop 14000).take 2000)) ++ (bpTerms ((bpEvs.drop 16000).take 2000)) ++ (bpTerms ((bpEvs.drop 18000).take 2000)) ++ (bpTerms ((bpEvs.drop 20000).take 2000)) ++ (bpTerms ((bpEvs.drop 22000).take 2000)) ++ (bpTerms ((bpEvs.drop 24000).take 2000)) ++ (bpTerms ((bpEvs.drop 26000).take 2000)) ++ (bpTerms ((bpEvs.drop 28000).take 2000)) ++ (bpTerms ((bpEvs.drop 30000).take 2000)) ++ (bpTerms ((bpEvs.drop 32000).take 2000)) ++ (bpTerms ((bpEvs.drop 34000).take 2000)) ++ (bpTerms ((bpEvs.drop 36000).take 2000)) ++ (bpTerms ((bpEvs.drop 38000).take 1000)) ++ (bpTerms ((bpEvs.drop 39000).take 1000)) ++ (bpTerms ((bpEvs.drop 40000).take 1000)) ++ (bpTerms ((bpEvs.drop 41000).take 500)) ++ (bpTerms ((bpEvs.drop 41500).take 500)) ++ (bpTerms ((bpEvs.drop 42000).take 225)) ++ (bpTerms ((bpEvs.drop 42225).take 226)) ++ bpTerms (bpEvs.drop 42451) := by
  conv_lhs => rw [bpEvs_decomp]
  repeat rw [bpTerms_append]

theorem bp_drop_tail_nil : bpTerms (bpEvs.drop 42451) = [] := by
  have hlen : (bpEvs.drop 42451).length = 0 := by
    rw [List.length_drop, bpEvs_length]
  have hnil : bpEvs.drop 42451 = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil]
  rfl

theorem bp_sumI_terms : sumI (bpTerms bpEvs) = bpLit := by
  rw [bpTerms_decomp, bp_drop_tail_nil]
  simp only [List.append_nil]
  repeat rw [sumI_append]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 0).take 2000)) (bpTerms_len_le_of_sub 0 2000), bp_blk_0]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 2000).take 2000)) (bpTerms_len_le_of_sub 2000 4000), bp_blk_1]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 4000).take 2000)) (bpTerms_len_le_of_sub 4000 6000), bp_blk_2]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 6000).take 2000)) (bpTerms_len_le_of_sub 6000 8000), bp_blk_3]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 8000).take 2000)) (bpTerms_len_le_of_sub 8000 10000), bp_blk_4]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 10000).take 2000)) (bpTerms_len_le_of_sub 10000 12000), bp_blk_5]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 12000).take 2000)) (bpTerms_len_le_of_sub 12000 14000), bp_blk_6]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 14000).take 2000)) (bpTerms_len_le_of_sub 14000 16000), bp_blk_7]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 16000).take 2000)) (bpTerms_len_le_of_sub 16000 18000), bp_blk_8]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 18000).take 2000)) (bpTerms_len_le_of_sub 18000 20000), bp_blk_9]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 20000).take 2000)) (bpTerms_len_le_of_sub 20000 22000), bp_blk_10]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 22000).take 2000)) (bpTerms_len_le_of_sub 22000 24000), bp_blk_11]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 24000).take 2000)) (bpTerms_len_le_of_sub 24000 26000), bp_blk_12]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 26000).take 2000)) (bpTerms_len_le_of_sub 26000 28000), bp_blk_13]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 28000).take 2000)) (bpTerms_len_le_of_sub 28000 30000), bp_blk_14]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 30000).take 2000)) (bpTerms_len_le_of_sub 30000 32000), bp_blk_15]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 32000).take 2000)) (bpTerms_len_le_of_sub 32000 34000), bp_blk_16]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 34000).take 2000)) (bpTerms_len_le_of_sub 34000 36000), bp_blk_17]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 36000).take 2000)) (bpTerms_len_le_of_sub 36000 38000), bp_blk_18]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 38000).take 1000)) (bpTerms_len_le_of_sub 38000 39000), bp_blk_19]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 39000).take 1000)) (bpTerms_len_le_of_sub 39000 40000), bp_blk_20]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 40000).take 1000)) (bpTerms_len_le_of_sub 40000 41000), bp_blk_21]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 41000).take 500)) (bpTerms_len_le_of_sub 41000 41500), bp_blk_22a]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 41500).take 500)) (bpTerms_len_le_of_sub 41500 42000), bp_blk_22b]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 42000).take 225)) (bpTerms_len_le_of_sub 42000 42225), bp_blk_23a]
  rw [← bsum_eq_sumI_of_len (bpTerms ((bpEvs.drop 42225).take 226)) (bpTerms_len_le_of_sub 42225 42451), bp_blk_23b]
  have hlit : ((Int.ofNat 458415608462591942449239132346327020313410908591103659614720380078427336554266110535006767233616219579733950245694604875773864176584619275446244693568617096812639618063660807713819777426518635010592889547678713560792133090559221868269647228381976196362635491946987065493713646625425533046357128580999035718501734795581519128164179668310629740060772079627010602373164972413133986238908586514504205210163294831037731595510894622942604877819155578880000000000000000000000000000000000000) + (Int.negSucc 34033088017614498757313439308639930819655472412808054375934574954924118334311848770934975758080127433643556449118780542760093838539064591314681316016228572147290223855996745898499106388151663362222715479603447090761010235897023847620120897415516111138493640938593013928199184139652069283391246672201636657802854041016082469954654083182464671098869266635739760608754428645699336049914501789775867638262467951291297060415337932649167570451625410559999999999999999999999999999999999999) + (Int.ofNat 318543913641321770736183735182153489319829741331980410967260663993334159045449868025877074389278061912347126835180236689176413001149881968681395041768712796548040160656668980383181038904094864373401266504551399988641895678744270156887676100200482524331747269980021733218658079172050841272339526332597731364486263438618552560023673913788714434079268563181694598357908337223212901826805658700464248473966614197207612041923932400442502406913709764144791552000000000000000000000000000000) + (Int.ofNat 27964547202764013030009044766318100677118252198334188549398891769874137551715161876131198036309831776735302446807317069162188299844496223838928323745678959587638870707034941357433925107930907235003846515834928115900556462765400174603963427257972208866111062800739147235148531958757734259689324701981284702503776193002426032595429229135412898250291613537623971009043743570455906491882164868673475603820540045394121541609653475612570378514131689286506905600000000000000000000000000000) + (Int.ofNat 1681267226198954231170702790945047933737458772960103185059668690624022839764646148142206401605491586967084488240934480177079743280908191349229932221963666755762798041775693836295768355828968288604922660480813345839281735876873496408820984782866515165410260209987158260486704922044131215748032330466998681428829409439738342583118147484219148699989632023532604503309970964487155412064028740198046951704724265366200689476281497673300360310941493782630105088000000000000000000000000000) + (Int.ofNat 19391586052608699013400174937748753398567745050244450221020753942974310233252719938824109551603684741993400346988375956613566185868682652095261061837410681626760823987577076567507124719864712017866787662213649874187751742263536567482189191401803424323440275536151948845134176356107805690631629736571685178471964492309320653786289275100194933317907504375638389094670149646399740688983806069296772227564603108820920842371532884933995297873628210759991296000000000000000000000000000) + (Int.negSucc 219182914218249788887592467114518900797600338342951252644002071418216953293240727862395692963726400150417442265465887519717784808130755513652169321425008863525909546717701201413216851810308996250836872972945076797324486865825984246656806042683752413711666348260857245270263515530579854940056702916276809175906930545505178616297829737854410568092636215989417212655622672148854843954514159324412144900864982874492325692357967866002411299369113824136265727999999999999999999999999999) + (Int.negSucc 3634881391852145975052148862656675819415340867518584112965489644674313140506914285985850706944849137155106851096826297831546382708539514963116957612889242372971991310567058250593666220517199871259986974224506711661774116196658362554696341675144296721393965307269281810725196475594319196173181198622377890665573820223274280690997163576480455198049491128124613920493224090646508443271055628201619888989400151294220211650307646108791506015697814079668223999999999999999999999999999) + (Int.negSucc 17740655434130546082631077536566985757517465832434109737211385063504364224768416159535985328981395298567914238549813188250726488125776646143198785379504598843392156502301270957651137351970750657156246967883743643011838152987175669491077515928819236220866527768596065749853312378767323279170283968242052402184599667587018770628912057047677012759433673200938733648573613763430776084944018607902155525190741443031402798855201488672240932890743416720875061247999999999999999999999999999) + (Int.negSucc 61073903570068180582263849027145955230817053097978205166133279182360119850793195284989117092736489919252172921468536723863733637363186352001953879441334828032588444944940063089775212928063236980197251927299754531049917462440216882335519972880611635897903324944908432932288494294121097219193234833523685071795370112481341926125256105341259243415617789888548669689409282020542789054105134989376796034164325537878093720063012922891087308812362346571759615999999999999999999999999999999) + (Int.negSucc 78208674840302776737363113568182726063683899386682659832825763253967935586068169688497788282882669838697057108114794670936033465857695399201128478629673763434652828770759834002995657945215471687997892776204426100742597295743118860137519943411387733395873974441017928636707272900532150980402446227629990203885409631507895064498200853181135094617286321929851639290109530249009360014908741446199855323348471936625516664532481868771914548342418899959860428799999999999999999999999999999) + (Int.negSucc 73740164383278665063833984059580480537187582380166363600930558270986883994466319658823937490449130385829206154525000206792149972238003509338882317403116287555627682034379448470217889919496821020532058154936445592814336386462950262794326577258367091182160645145706437197331293602248361812761193681752019126139626527029757482229650687680528475160161526112360277898614849014779951354421746386290478795300460214719243448394727993239288360920565600065945599999999999999999999999999999999) + (Int.negSucc 3123892252388897767341715842240264521513607976703630693001663060426403657164670615899493848775376155659815101691554814727784262134514715143687562893405628267218174534414767379081206389771006663768287174468884066445294474235693089125222834352608396814757540918564225541670676045896094929745415509921299211826701711610886505347817404276775567977733552545761123773256148674157080301725669766939079820074998311856191367772809728143251919202745177965225574399999999999999999999999999999) + (Int.negSucc 59298672069421123186844099465158494804707361574842494134423223775229580570117537576476782550805926138630548247765136861261956114087462969143473159011984789256488352412426505443143586435607569383177741185210488756140254309688233593889339784407979392064439537757647170417311630721165473801623613876568513320970120690872215784747587888411210576432844190464571989896934313944413564214426712161841841922282058821965832471147677197954070196417550841607618559999999999999999999999999999999) + (Int.negSucc 4351204966547301621363306438204321922551983110901417631692312695947480341030365969227202828592695311060884971194200814708017826960749011324129538609751741877735280625605371966056658099496086173965753457718580619214532004344617192305622185915906710875451577698657818924798899747931954782657462839191574159377313893047789970275680246577598758619600794608297596897487871114862855982956044595024705244007296789630934337693968321075853277573814032009684582399999999999999999999999999999) + (Int.negSucc 39507873118304893778541831964651224471435620814780826625851133061066065752884039433452153174934251935767619677834775576363747526052329927968167990255783221300281991170238341851684335503378005865571997444504086781622334422792827899749784909541268978864689191291704845720253937867877218399219813696707319969097567332524428373636480251997787542713774980089108119066355448987998903586359532883112711180369183361825811266326523307866003051407819387311226879999999999999999999999999999999) + (Int.negSucc 3549639768410808269684786524059421061324409856229321368123077814397404564516306786922555773181623854312447122874213774581102216958991232690167582396043249911725261035858860940371685987947118548557660321383027759980159712159591649049810083002090994874970007387631413247069457034960966284779312967992228313614242274128042792606162453247831767580529929820014984005084788060702782750563400092209646159147365153546127410736243128299752957721010836281596313599999999999999999999999999999) + (Int.negSucc 21068673973692532224333828463831584861099071000353621444877657831388583319802080157544712296709281004418890159760089551639756342307217988542491765859643440035204714537898349433933194207570268596569292632067408701824905586854790141179089757380701896247609752066206845577245585292842289210380429545298309346478806351858944832808805426104640242895991168415493136985009462977429189619342075678524670638467614578444733002079843340606605596475807752096055295999999999999999999999999999999) + (Int.negSucc 2008394057553714090621565410994562639985081368227855161565729961225830620381840483019592184700662352488865518416556395702944765837798402438983129843962431428672409648086958456520427551806646666429137040812823385784754382909679746820411905454971191346409311425952462431587680251047879983504701762164080646387382947987485426427544281696653113312041927979456626842749633762209921820582879382354825536051007827594871379426366138923333860047532725370879999999999999999999999999999999999) + (Int.negSucc 8129413388642267664298140801817730995968195000889387708719756353512973801423676047711532863834799201558944541138526736132444384425984861887786348703415209757817639969689590424713680370916512206495984870202094048549193383241832255320677754176574518140136263265534909186326081375690252879481133409275710737614104067023830307168112988563334460418447340056694620613892446381689938307810240249093414283577681237378977105174713334525347840155358171533357875199999999999999999999999999999) + (Int.negSucc 2172756277630519468118239217091813574865543979034161107048230371299425328749913613753338753938130294934402817639156657638571807844000267429091140913650784955387074931272301367512390301470128808554908161775953457604982569864695416542792117833971703667881610512586206866618584247466425708368195562511485157215009638906633958941129323723704466750708950540709429266651564580288864850964049181054501225234320652818211692190459235245267675271271979732172799999999999999999999999999999999) + (Int.negSucc 1935744285421732065021876110161031292551982938591300461374582582688523765151373738402694041375337936173501801196632709764430516634056476200663029360869366225872090187893655344977829787039291390178416786925736143773127884701935586805237734469296071714256695449919481384611225867377702152951456065564872618595120309940412856710277063987779717969139950590042056365419869770780746669311479125753376597197657757127023231180638166805565022079528959663197388799999999999999999999999999999) + (Int.negSucc 1645356299231077328877273660007433030218418919226963894232830608640441491181642580972944961318328466075079925433187845970396356346184044322245647386529760169432832817411566610334204905188150097624898896323745574018628063464856602636278857035955851721962361852053369736509320495862933204016187094248515085891794398140421607519448094420514102917799310992852291928899856794254685006754240258238529382403265058578068557269568670976871380019992068095999999999999999999999999999999999999) + (Int.negSucc 2357462494391870385855500028384858313950708745208480541547492772179646718582489995212158128791905284675513447635896900759287147706906683471754825265155181806716999835152614769838078661295361422968688800750057001347093149538282135517668471400401846812268451028618806776233850171806420983952872095874356651128162331637545319888822075019916651612346857230035917146530283760454897242419518720604560685138971355045552547339409680136020411623917223935999999999999999999999999999999999999) + (Int.negSucc 780439702279335719524973929682305475760786685068020656517172136093759622391185771851978822141853946322015900525547267681553857392003350539627489823156772527808407319689808482299287161183489172861641415263776799965982855819899385268633080944918176308820720799508547047359874131247822487817204834000494960277156697465043545012733227478826674336947322679262550450086961335783957431558824457913304417502492025340500766629286644712374741321142763519999999999999999999999999999999999999) + (Int.negSucc 1180547106366267431645342097236422726533194637064235829083186882374100457486159935134619882400905582149988351281311988350668832952584021896927985331345604433909575610368389709928811266243048478007324351588215901532559983506017397616938910272679093124517689035804551681107848986352751878907743199695437552081218457793048193530894343357316733829826237486925052654230961333325195486295679351627652299971016621030106552238323625160147065809299046399999999999999999999999999999999999999)) = bpLit := by decide +kernel
  exact hlit

theorem flat_length_le : ∀ (ls : List (List Item)),
    (flat ls).length ≤ (ls.map List.length).foldr Nat.add 0 := by
  intro ls
  induction ls with
  | nil => simp [flat]
  | cons l ls ih =>
    have hflat : flat (l :: ls) = l ++ flat ls := rfl
    rw [hflat, List.length_append]
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.add_le_add_left ih l.length

-- lensO in Part54: check definition matches (ls.map length).foldr
-- (flat ls).length ≤ lensO ls presumably proved there; here use our own foldr form.
theorem singles_length : ∀ (l : List Item),
    ((singles l).map List.length).foldr Nat.add 0 = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (([x] :: singles xs).map List.length).foldr Nat.add 0 = _
    simp only [List.map_cons, List.length_singleton, List.foldr_cons]
    rw [ih, List.length_cons]
    exact Nat.add_comm _ _

theorem mergeO_length_le_aux : ∀ (xs : List Item) (ys : List Item),
    (mergeO OVB xs ys).length ≤ xs.length + ys.length := by
  intro xs
  induction xs with
  | nil => intro ys; simp [mergeO]
  | cons x xs ih =>
    intro ys
    induction ys generalizing x with
    | nil => simp [mergeO]
    | cons y ys ihy =>
      dsimp only [mergeO]
      by_cases hle : x.1 ≤ y.1
      · have hb : Nat.ble x.1 y.1 = true := Nat.ble_eq_true_of_le hle
        simp only [hb, cond_true]
        by_cases heq : x.1 = y.1
        · have hb2 : Nat.beq x.1 y.1 = true := by rw [heq]; exact Nat.beq_refl _
          simp only [hb2, cond_true, List.length_cons]
          have h := ih ys
          simp only [mergeO] at h
          omega
        · have hb2 : Nat.beq x.1 y.1 = false := by
            cases h : Nat.beq x.1 y.1 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
          simp only [hb2, cond_false, List.length_cons]
          have h := ih (y :: ys)
          simp only [mergeO, List.length_cons] at h ⊢
          omega
      · have hb : Nat.ble x.1 y.1 = false := by
          cases h : Nat.ble x.1 y.1 with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true h) hle
        simp only [hb, cond_false, List.length_cons]
        have h := ihy x
        simp only [mergeO, List.length_cons] at h ⊢
        omega

theorem pairs_length_le_aux : ∀ (ls : List (List Item)) (o : Option (List Item)),
    (((List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) o).map List.length).foldr Nat.add 0
    ≤ (ls.map List.length).foldr Nat.add 0 + (match o with | none => 0 | some a => a.length)
  | [], none => by simp
  | [], some a => by simp
  | l :: ls, none => by
      dsimp only
      have h := pairs_length_le_aux ls (some l)
      dsimp only at h ⊢
      simp only [List.map_cons, List.foldr_cons] at h ⊢
      have hmerge : ((((List.rec (motive := fun _ => Option (List Item) → List (List Item))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) (some l)).map List.length).foldr Nat.add 0) ≤ ((ls.map List.length).foldr Nat.add 0) + l.length := h
      exact le_trans hmerge (le_of_eq (Nat.add_comm _ _))
  | l :: ls, some a => by
      dsimp only
      have h := pairs_length_le_aux ls none
      dsimp only at h ⊢
      simp only [List.map_cons, List.foldr_cons] at h ⊢
      have hmerge := mergeO_length_le_aux a l
      have h2 : (mergeO OVB a l).length + ((List.rec (motive := fun _ => Option (List Item) → List (List Item))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls none).map List.length).foldr Nat.add 0
          ≤ (a.length + l.length) + ((ls.map List.length).foldr Nat.add 0) :=
        Nat.add_le_add hmerge (by simpa using h)
      refine le_trans h2 (le_of_eq ?_)
      show a.length + l.length + ((ls.map List.length).foldr Nat.add 0) = (l.length + ((ls.map List.length).foldr Nat.add 0)) + a.length
      calc a.length + l.length + ((ls.map List.length).foldr Nat.add 0)
          = a.length + (l.length + ((ls.map List.length).foldr Nat.add 0)) := Nat.add_assoc _ _ _
        _ = (l.length + ((ls.map List.length).foldr Nat.add 0)) + a.length := Nat.add_comm _ _

theorem pairs_step_length_le : ∀ (ls : List (List Item)),
    (((List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none).map List.length).foldr Nat.add 0
    ≤ (ls.map List.length).foldr Nat.add 0 := by
  intro ls
  have h := pairs_length_le_aux ls none
  exact h

theorem iter_length_le : ∀ (n : Nat) (ls : List (List Item)),
    (((Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls' =>
      (List.rec (motive := fun _ => Option (List Item) → List (List Item))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls') none) n).map List.length).foldr Nat.add 0
    ≤ (ls.map List.length).foldr Nat.add 0)
  | 0, ls => Nat.le_refl _
  | k + 1, ls => by
      have hstep := pairs_step_length_le (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls' =>
        (List.rec (motive := fun _ => Option (List Item) → List (List Item))
          (fun o => Option.rec [] (fun a => [a]) o)
          (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls') none) k)
      have hih := iter_length_le k ls
      exact le_trans hstep hih

theorem msortO_length_le : ∀ (l : List Item), (msortO OVB l).length ≤ l.length := by
  intro l
  have heq : msortO OVB l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls =>
    (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none) 20) := rfl
  rw [heq]
  have h1 := flat_length_le (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls =>
    (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO OVB a l :: ih none) o) ls) none) 20)
  have h2 := iter_length_le 20 (singles l)
  rw [singles_length] at h2
  omega

theorem bp_sorted_len_le : ((msortO OVB bpList).map (fun x => Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))).length ≤ 2^24 := by
  rw [List.length_map]
  calc (msortO OVB bpList).length ≤ bpList.length := msortO_length_le bpList
    _ = (bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 bpEvs).length := rfl
    _ = (bpTerms bpEvs).length := by
      show _ = ((bpItemsFast bpScalars.1 bpScalars.2.1 bpScalars.2.2.1 bpScalars.2.2.2.1 bpScalars.2.2.2.2.1 bpScalars.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.1 bpScalars.2.2.2.2.2.2.2 bpEvs).map _).length
      rw [List.length_map]
    _ ≤ 2^24 := bp_len_le

theorem bp_sorted_sum : bsum 0 Int.add ((msortO OVB bpList).map (fun x => Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))) = bpLit := by
  rw [bsum_eq_sumI_of_len _ bp_sorted_len_le, ← wsum_map, wsum_msortO bpList bp_valuelow, wsum_map]
  exact bp_sumI_terms

theorem bp_ieq : ieqI (bsum 0 Int.add ((msortO OVB bpList).map (fun x => Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1))))) bpLit = true := by
  rw [bp_sorted_sum]
  cases hl : bpLit with
  | ofNat m => simp [ieqI]
  | negSucc m => simp [ieqI]

end Distinct67.WPF
end Src_Distinct67_WPF_RunX6fin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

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
  have hlit : ((Int.ofNat 458415606011861621337254309031019112678084422863580638252272814119903532510538609713549280635778898588224305186651098679321141245747058120660757236510169709753896273604085403593209771052462927549456678430755471598449513065909907147470147305852871474437540385238926595381930989158487220362917434917530854798714110624140515372454656901845089900762506699534473365699645701033711583507526024770760962484824129837143842225313959243463957029652172636160000000000000000000000000000000000000) + (Int.negSucc 34033087783475984004893565886499197887679545680528742990668154039468955077238356195699548710458601554711463639040885803592225088914137819551070662121921832200473471728627833201821589351282804513138221302507857547112753505976342403661249229816060760756730796565933472379582476187426215890746420737598544042270240828953366161518820865454576502795771226589762381521784132102872069525111391903085478488618006551439851145008445991744605219665865605119999999999999999999999999999999999999) + (Int.ofNat 318543913378711228392541827108808214699626413156771483012421708247525605622543310668911355192201691799802985847556282963333070541956039087646033590665031195752105855440214416936377911796460601765527511693083668251612530027761637003495498010220638726230223154695549399191340235856348634935523060792027802768486309839291740694616591090385288626134042241121638676035586428621007769247258309820168405627301252211464848878826656180652100096873957696892567552000000000000000000000000000000) + (Int.ofNat 27964547000035460543578243174139580736611495912274084534464904338839937199217060246845531003277083339004689543046337096592716857227310514055112997716187242420012350244658556463133464625311739152994538477988521456095196664791144877143199786189537789305005912545135056254645116113331649426050498983921543310557880326762440923055223336783875509200100447178998417849632607391409077584530377579194345590969975959888888422914612968557571506048695114419457228800000000000000000000000000000) + (Int.ofNat 1681267179574567602152490985692864960053376089862237965014916356226456557476698049034059544923276925248000236437443500854177531107343684638506160928873046954986829820836770993877947372715755972330286767058174359372341497701844313364544411040594686450674206550784167602389950073215050187492258093401962835563185077162058690475193197998842579192838361092485112032151952102592689540892344895648220553761977100225963029820688770086812546609008949152198950912000000000000000000000000000) + (Int.ofNat 19391651131482827771721281061261005403134043935399570165372808956370516935626735515874087904150412859451351846089846386958972450353723180181934803997154846013899487700034737250888481187064824112045125044787384262381484428184396659596578387346013466689437440200592605687359060193614195590192449433775393352073772225326344633621668236292755366306127885125545918119000043072731628217923838097949453766218419306046600825275348860649565898869898780379971584000000000000000000000000000) + (Int.negSucc 219182993241350316002788986099451378093869467981345800605209577632636128790619094167070245824597760257441024944706297632322487770453449889661559130964425864067727840746343494336192899639014760890749412258452097880265789486618485350917651277327887123425273671245562395399536590382105878419485263357645256626352673350805719863586245549236820928920651048626648146347778689223028754544348386443791482652291247838721110586718073512780893368693832755282182143999999999999999999999999999) + (Int.negSucc 3634903494805330785975520424123733707792691938213694508980695727881231445309975675415026650185531932437013280014260612484341910951146187121964938455621321188168656806166819405371494833035325668795176493521984291049929123983829132482919267179981936187458127732974549729799232147208424713027941508881038435651864888632939398400022920290912417981109366228137278236394998107141834876498379847981615672492031998088426203591440379538073181558295284101939199999999999999999999999999999) + (Int.negSucc 17740655777802457085983602640475293105929856525735056183555168614217320838394792023715046941212236534633104176220295733174842456252400366450144412472196823163879028294851770787461088379109313327889778143917892274015906333484136124803247832951300605418852615965130642221302258548748661426746780184733712038101767466426639447923560474294128817777127033000998144096696617326415690628313332190895757235971492332472455047773812184264234348175721796166043179655094513683849691856371711999) + (Int.negSucc 61073903835985929228069693381155640238706984661205706008584496565314317184180640936371370303704572902664880692331109491987500652118741171254429394995577809981981223956571128892042642760367133825582532414987018919809546492051170897829578746331914991611582141834827506810491836729471043098684685369312755669071152570553390965238545433309073281222368360985885391581368562858271582850947031526517944459832805127932166360251843191298738881380840091322833610685066803324684023106004582399) + (Int.negSucc 78208675003203731156475422498936266451348482070090648332151518673274987328159685152185694570253650215319802562633884530939641943792497545005410561224586381368783125752553333025888180864800339010870749713085737222040564785511665025493581271794371965073722106318087496276776597248566705930631267174176830296856945984498843276506427153691840878865088401151264062307818726431112983705817946585894622917754624845242560480550086612235267222710106932728400128940057355919728187729038540799) + (Int.negSucc 73740164425745628763788388943672261759310471193993113468834519809718477485601829716746229177227760092341147059560055490915574293405389575055208118604964362220708828830500456078089153095938008744216597449483046305774969793408120885595799188178561367553391329124767100560576240188719888624740117079091668924057891795364604983860715009956257818716933409747514406943743329844202725743022636096847787839265601708761564065289611705895271570514015471543827916411715550159834971237253119999) + (Int.negSucc 3123892154097057686849749240269555680797400780754500623008680617304250371122760140712122975238921614074379547411927495804735224652975035636256890383210295841251907413384073092035531070928940437864562150433893713634139940683011322706890821246450123380394609171496001716018210702416089324427556039967204776735074110339280650041300159553830244461444043951357594641174448031738788815583287295043372373763378818056163715364098144382239849134483923842050045429302471550828816623049113599) + (Int.negSucc 59298672050509813650810031825333395933316502960453506799487623286613513280715124182890854944652217525249554417963062359298890526521047800484391528991183965020462874132207277394492920396828297452019512818763674579119218497703821117341592190445592180134752592132375658921468194389995893086483151709111145270175710343780985516385833722741750660900662666065225968637984203133593458922239824980388357328876469501887531844785456050485001881638753122188797817573981690402531781185110015999) + (Int.negSucc 4351204953086985572677513911401384622941731649115902114173675110606171540335404123628299608235836144595411677971890164100942136792815023045065857601069491987834414022135458680224265459563210625481889369067595196564152320300578196805761552570403281906722146507364007821078227572637571123787819693365768500842751435118641533173252709832722296053780200723774205630248914649282681145589966090896791491214154134449813339980812247957366704837588404265983480072842511316357721036632883199) + (Int.negSucc 39507873168932078212016969166863623379580011518766654194572636714712653778663608094621483208543259208775139960385179724353248155598320568671666222933222252916163839743800615990978723176964055862330990646323824549436286720420004073841500804853673517463686061912319742757002858380870144002251377971771347092916548525666054443438978297650911272062832270879010254764832956406903416759504201187432883841136846879085891221638119359661924313608420685434420912269590112615379964429284147199) + (Int.negSucc 3549639745998541156091846729469961909352129227972502558781169668770497449047204203629337679309017980581073321123900667433613415771709062095299430782599528983930637203659697998339912030688430738741198530631561559788463938958659159273867802286557637247385039770915877440697387437054766074179121147176222043615027853056665639254291265374463398101317127044132774173573657144462255884139851195318964767567062797877114304058903808479891724300025001945871166266831807742926026722561228799) + (Int.negSucc 21068673975659654734991802788957774272844052323846242612765484975341581015779533120764430763922411807452605348421918331260616309157906490581714369339154960627157101789405847181542967535817502639462455147670285902709984475760182862909255784287310461667373673749021212071450723764720978391852923271429022119411387618305572348011980772234097264343252639552412367199948720427110062392135208054607622907507982925631074782917735724944550347467068051815553992551860798278685907213719961599) + (Int.negSucc 2008394052990543379783690039714353978840448703529574392247664737721788316467993079885084965075395073858195889518097668550129012733547359452955248630883206817271743473728954987742751342659025355540114671124645184582168959573673345546887753393543389574998637365986994384057736520824769577870451301385881128628372788277373598646823082631704036638339825200967074958490508947158123050139705773326798251414502095683773655689286243755492235843696980047014334683628522951847138094481407999) + (Int.negSucc 8129413344719857669979231637794153536018483879474649992516197669004449964288276977350122443524095776929729581496314922593499703282425355147602174143727902968103552054951418608851225333079276373085561211391492668714682582321904041343199513739756143929826729941123012319147193618869241155863915079646751310177544484451132535860162459723295646916078262615206335489240873824994576604904403613989451697568235184961207001535884532581810149163265786671678795362395856364569225164174131199) + (Int.negSucc 2172756251471624791809135478069262620606667932364904154146604240427726259764767304290747024182958511882169007136428389681049162971808176016512090834579132873544624963408485080793187178875091129278845581452004356960557129495463319915207324839066227145685304008684631927088967547476838084588263321436580787355190197424581724084933949550897410005490859401921040818382186283704371592209414408368377178300867578826513167498345175818131811529491112814866347263538672456904662112744243199) + (Int.negSucc 1935744338043048524025718485924959147310645772876749097259638812594398641282247769809245419762545680894878905928195316162337698634463602113109097558991873484169649451238861717918987944955489461807649518379595892456533044418064456488463365610419633126943136782381452404962538034665381489177398039067505411849697066799811249867124844038573076120323990891450754414468879702596404445972738428730782745178358974795780915271599590046175329086550957352136778485305493332902194088561868799) + (Int.negSucc 1645356327047637725895089941758173249936718903464963677945602347303745447101559044528637889381428050204393261501940950620507251306699145144186058277373836917809634491208174255863219880364873818811874875845532624783293489529886012867106510456970212106252818750409347314064405839183754101212768425789385305353945099949840381622923615610584639840521081302774224624579235561227614570785787891144845106378871848725520718245662810895329578313929871950385354219610351416258772918389964799) + (Int.negSucc 2357462512016814579129826773583314347678061047541061513343604369111769250020582521336281903939138734685050504556086873922904149656394035729167925868193169825879316611865788577114024250231190691765632235831838247878296572960305807453566980523966512391613114232149135480540689981215925723284756562928877535704625398292190382612180150093451705721069662277401055880862244995532038354577270543530030833833131988779951848302333536282678080632753994754225655408102059186331420131013427199) + (Int.negSucc 780439710373594627195768013445866741995741681749389547166373472412554502633216861813516189062135899301157825435857941589584407850884322933424469118106665077450435546371427023581564109417105258390132541283708041645596737233260128724601431347734449946460812647052631605487103285832168549136722824513058111623718346208476166576539183770042425630491059429010894491859603225710338590262807678225349461365701146592512003452585858549912866436006050861369222236033481109329556161953791999) + (Int.negSucc 1180547139780066431106241552816077647436289669618458808004708400551388653525490471487724415949194901289055062676886118036529738807465305331640587167867807888547105979345047225345710681851255176949270209750561358976057729575101309030616502179460330585188121898026295796155692844581778613561656683215922032835916973003709610924590411925532567266846068378173374745833358041552551288804922963015473989782599166887557759512744930805579004296154549496707620391246028936507425370302054399)) = bpLit := by decide +kernel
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

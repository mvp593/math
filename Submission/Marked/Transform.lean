/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Raw
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomTDefs
noncomputable section
namespace Distinct67.MarkedPF.MT
def dgT (B x k : ℕ) : ℕ := x / B ^ k % B
def eI (x : ℤ × ℕ) : ℤ := Int.mul x.1 (Int.ofNat (Nat.pow 2 x.2))
theorem eI_eq (x : ℤ × ℕ) : eI x = x.1 * 2 ^ x.2 := by
  show x.1 * ((2 ^ x.2 : ℕ) : ℤ) = _
  push_cast; rfl
theorem eI_zero : eI (0, 0) = 0 := by rw [eI_eq]; simp
def isZ (c : ℤ) : Bool := Int.casesOn (motive := fun _ => Bool) c (fun n => Nat.beq n 0) (fun _ => false)
theorem isZ_iff (c : ℤ) : isZ c = true ↔ c = 0 := by
  cases c with
  | ofNat n => simp [isZ]
  | negSucc n => simp [isZ]
def ieq (a b : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun n => Nat.beq m n))
theorem ieq_iff (a b : ℤ) : ieq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ieq]
def leq (l : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun m => List.casesOn (motive := fun _ => Bool) m true (fun _ _ => false))
    (fun a _ ih m => List.casesOn (motive := fun _ => Bool) m false (fun b m' => and (Nat.beq a b) (ih m'))) l
theorem leq_iff : ∀ l m : List ℕ, leq l m = true ↔ l = m
  | [], [] => by simp [leq]
  | [], _ :: _ => by simp [leq]
  | _ :: _, [] => by simp [leq]
  | a :: l, b :: m => by
    have := leq_iff l m
    show (and (Nat.beq a b) (leq l m)) = true ↔ _
    simp [Bool.and_eq_true, this]
def memW (w : List ℕ) (rw : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => or (leq x w) ih) rw
theorem memW_iff (w : List ℕ) : ∀ rw : List (List ℕ), memW w rw = true ↔ w ∈ rw
  | [] => by simp [memW]
  | x :: rw => by
    have := memW_iff w rw
    show (or (leq x w) (memW w rw)) = true ↔ _
    rw [Bool.or_eq_true, leq_iff, this, List.mem_cons]
    constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h
def nodupW (rw : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x xs ih => and (not (memW x xs)) ih) rw
theorem nodupW_sound : ∀ rw : List (List ℕ), nodupW rw = true → rw.Nodup
  | [] => fun _ => List.nodup_nil
  | x :: xs => by
    intro h
    change (and (not (memW x xs)) (nodupW xs)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodupW_sound xs h.2⟩
    have := (memW_iff x xs).mpr hx
    rw [h.1] at this
    exact Bool.false_ne_true this
def allMem (rw : List (List ℕ)) (l : List (ℤ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => and (memW t.2 rw) ih) l
theorem allMem_sound (rw : List (List ℕ)) : ∀ l : List (ℤ × List ℕ), allMem rw l = true → ∀ t ∈ l, t.2 ∈ rw
  | [] => by simp
  | t :: l => by
    intro h
    change (and (memW t.2 rw) (allMem rw l)) = true at h
    rw [Bool.and_eq_true] at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (memW_iff _ _).mp h.1
    · exact allMem_sound rw l h.2 s hs
def wsum (w : List ℕ) (l : List (ℤ × List ℕ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun t _ ih => cond (leq t.2 w) (Int.add t.1 ih) ih) l
theorem wsum_eq (w : List ℕ) : ∀ l : List (ℤ × List ℕ), wsum w l = (l.map fun t => if t.2 = w then t.1 else 0).sum
  | [] => rfl
  | t :: l => by
    have := wsum_eq w l
    show cond (leq t.2 w) (t.1 + wsum w l) (wsum w l) = _
    rw [List.map_cons, List.sum_cons, this]
    by_cases h : t.2 = w
    · rw [(leq_iff _ _).mpr h, if_pos h]; rfl
    · have h' : leq t.2 w = false := by
        cases hb : leq t.2 w
        · rfl
        · exact absurd ((leq_iff _ _).mp hb) h
      rw [h', if_neg h]; simp
def denseOK (l : List (ℤ × List ℕ)) (rw : List (List ℕ)) : List (ℤ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → Bool)
    (fun d => List.casesOn (motive := fun _ => Bool) d true (fun _ _ => false))
    (fun w _ ih d => List.casesOn (motive := fun _ => Bool) d false
      (fun v d' => and (ieq (wsum w l) (eI v)) (ih d'))) rw
theorem denseOK_sound (l : List (ℤ × List ℕ)) : ∀ (rw : List (List ℕ)) (d : List (ℤ × ℕ)), denseOK l rw d = true →
    d.length = rw.length ∧ ∀ y < rw.length, eI (d.getD y (0, 0)) = wsum (rw.getD y []) l
  | [], [] => fun _ => ⟨rfl, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
  | [], _ :: _ => fun h => by simp [denseOK] at h
  | _ :: _, [] => fun h => by simp [denseOK] at h
  | w :: rw, v :: d => by
    intro h
    change (and (ieq (wsum w l) (eI v)) (denseOK l rw d)) = true at h
    rw [Bool.and_eq_true, ieq_iff] at h
    obtain ⟨h1, h2⟩ := denseOK_sound l rw d h.2
    refine ⟨by simp [h1], fun y hy => ?_⟩
    cases y with
    | zero => simp [h.1]
    | succ y => simpa using h2 y (by simpa using hy)
def mg (x : ℤ × ℕ) : ℕ :=
  Int.casesOn (motive := fun _ => ℕ) x.1 (fun n => Nat.shiftLeft n x.2) (fun n => Nat.shiftLeft (Nat.succ n) x.2)
def ng (x : ℤ × ℕ) : Bool := Int.casesOn (motive := fun _ => Bool) x.1 (fun _ => false) (fun _ => true)
theorem eI_mg (x : ℤ × ℕ) : eI x = cond (ng x) (-(mg x : ℤ)) (mg x) := by
  obtain ⟨m, e⟩ := x
  rw [eI_eq]
  cases m with
  | ofNat n =>
    show ((n : ℤ)) * 2 ^ e = ((Nat.shiftLeft n e : ℕ) : ℤ)
    have h : Nat.shiftLeft n e = n * 2 ^ e := Nat.shiftLeft_eq n e
    rw [h]; push_cast; ring
  | negSucc n =>
    show (Int.negSucc n) * 2 ^ e = -((Nat.shiftLeft (n + 1) e : ℕ) : ℤ)
    have h : Nat.shiftLeft (n + 1) e = (n + 1) * 2 ^ e := Nat.shiftLeft_eq (n + 1) e
    rw [h, Int.negSucc_eq]; push_cast; ring
def pnv (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
def sx (a b : Bool) : Bool := cond a (not b) b
def sgn (neg : Bool) (p : ℕ) : ℕ × ℕ := cond neg (0, p) (p, 0)
def padd (p q : ℕ × ℕ) : ℕ × ℕ := (Nat.add p.1 q.1, Nat.add p.2 q.2)
theorem pnv_padd (p q : ℕ × ℕ) : pnv (padd p q) = pnv p + pnv q := by
  show ((p.1 + q.1 : ℕ) : ℤ) - ((p.2 + q.2 : ℕ) : ℤ) = ((p.1 : ℤ) - p.2) + ((q.1 : ℤ) - q.2)
  push_cast; ring
def mulE (a b : ℤ × ℕ) : ℕ × ℕ := sgn (sx (ng a) (ng b)) (Nat.mul (mg a) (mg b))
theorem pnv_mulE (a b : ℤ × ℕ) : pnv (mulE a b) = eI a * eI b := by
  rw [eI_mg, eI_mg]
  unfold mulE sgn sx pnv
  cases ng a <;> cases ng b <;> simp [Nat.mul_eq]
theorem pnv_zero : pnv (0, 0) = 0 := by simp [pnv]
theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩
def chkE (p : ℕ × ℕ) (Q : ℕ) (o : ℤ × ℕ) (D : ℕ) : Bool :=
  cond (ng o) (Nat.beq (Nat.mul p.2 Q) (Nat.add (Nat.mul p.1 Q) (Nat.mul (mg o) D)))
    (Nat.beq (Nat.mul p.1 Q) (Nat.add (Nat.mul p.2 Q) (Nat.mul (mg o) D)))
theorem chkE_iff (p : ℕ × ℕ) (Q : ℕ) (o : ℤ × ℕ) (D : ℕ) :
    chkE p Q o D = true ↔ pnv p * Q = eI o * D := by
  rw [eI_mg]
  unfold chkE pnv
  cases ng o
  · simp only [cond_false]
    show Nat.beq (p.1 * Q) (p.2 * Q + mg o * D) = true ↔ _
    rw [beq_iff]
    constructor <;> intro h
    · have : ((p.1 * Q : ℕ) : ℤ) = ((p.2 * Q + mg o * D : ℕ) : ℤ) := by rw [h]
      push_cast at this; linarith
    · have : ((p.1 * Q : ℕ) : ℤ) = ((p.2 * Q + mg o * D : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  · simp only [cond_true]
    show Nat.beq (p.2 * Q) (p.1 * Q + mg o * D) = true ↔ _
    rw [beq_iff]
    constructor <;> intro h
    · have : ((p.2 * Q : ℕ) : ℤ) = ((p.1 * Q + mg o * D : ℕ) : ℤ) := by rw [h]
      push_cast at this; linarith
    · have : ((p.2 * Q : ℕ) : ℤ) = ((p.1 * Q + mg o * D : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
def ddN (x : ℕ × ℕ) : ℕ := Nat.mul x.1 (Nat.pow 2 x.2)
theorem ddN_eq (x : ℕ × ℕ) : ddN x = x.1 * 2 ^ x.2 := rfl
def dotPN (v : List (ℤ × ℕ)) : List (ℤ × ℕ) → ℕ × ℕ :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → ℕ × ℕ) (fun _ => (0, 0))
    (fun b _ ih r => List.casesOn (motive := fun _ => ℕ × ℕ) r (0, 0)
      (fun a r' => cond (isZ b.1) (ih r') (padd (mulE b a) (ih r')))) v
theorem dotPN_eq : ∀ (v r : List (ℤ × ℕ)),
    pnv (dotPN v r) = ∑ z ∈ Finset.range v.length, eI (v.getD z (0, 0)) * eI (r.getD z (0, 0))
  | [], r => by simp [dotPN, pnv_zero]
  | b :: v, [] => by
    show pnv (0, 0) = _
    rw [pnv_zero]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    simp [eI_zero]
  | b :: v, a :: r => by
    have ih := dotPN_eq v r
    show pnv (cond (isZ b.1) (dotPN v r) (padd (mulE b a) (dotPN v r))) = _
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    cases hb : isZ b.1
    · simp only [cond_false]; rw [pnv_padd, pnv_mulE]; ring
    · simp only [cond_true]; rw [eI_eq b, (isZ_iff _).mp hb]; ring
def vscPN (c : ℤ × ℕ) (lr ur : List (ℤ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ))
    (List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun x _ ih => mulE c x :: ih) ur)
    (fun x _ ih => mulE c x :: ih) lr
theorem vscPN_getD (c : ℤ × ℕ) (ur : List (ℤ × ℕ)) : ∀ (lr : List (ℤ × ℕ)) (z : ℕ),
    pnv ((vscPN c lr ur).getD z (0, 0)) = eI c * eI ((lr ++ ur).getD z (0, 0))
  | [], z => by
    induction ur generalizing z with
    | nil => simp [vscPN, eI_zero, pnv_zero]
    | cons x ur ih =>
      cases z with
      | zero => exact pnv_mulE c x
      | succ z =>
        have := ih z
        simp only [vscPN, List.nil_append] at this ⊢
        simpa using this
  | x :: lr, z => by
    cases z with
    | zero => exact pnv_mulE c x
    | succ z =>
      have := vscPN_getD c ur lr z
      simp only [vscPN] at this ⊢
      simpa using this
def vaddPN (u : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun v => v)
    (fun a u' ih v => List.casesOn (motive := fun _ => List (ℕ × ℕ)) v (a :: u') (fun b v' => padd a b :: ih v')) u
theorem vaddPN_getD : ∀ (u v : List (ℕ × ℕ)) (z : ℕ),
    pnv ((vaddPN u v).getD z (0, 0)) = pnv (u.getD z (0, 0)) + pnv (v.getD z (0, 0))
  | [], v, z => by simp [vaddPN, pnv_zero]
  | a :: u, [], z => by simp [vaddPN, pnv_zero]
  | a :: u, b :: v, 0 => pnv_padd a b
  | a :: u, b :: v, z + 1 => by
    have := vaddPN_getD u v z
    show pnv ((padd a b :: vaddPN u v).getD (z + 1) (0, 0)) = _
    simpa using this
def rvecPN (d : List (ℤ × ℕ)) : List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (ℕ × ℕ)) (fun _ _ => [])
    (fun c _ ih low up => List.casesOn (motive := fun _ => List (ℕ × ℕ)) low []
      (fun lr low' => List.casesOn (motive := fun _ => List (ℕ × ℕ)) up []
        (fun ur up' => cond (isZ c.1) (ih low' up') (vaddPN (vscPN c lr ur) (ih low' up'))))) d
theorem rvecPN_getD : ∀ (d : List (ℤ × ℕ)) (low up : List (List (ℤ × ℕ))), d.length ≤ low.length →
    d.length ≤ up.length → ∀ z, pnv ((rvecPN d low up).getD z (0, 0)) =
      ∑ y ∈ Finset.range d.length, eI (d.getD y (0, 0)) * eI ((low.getD y [] ++ up.getD y []).getD z (0, 0))
  | [], _, _, _, _, z => by simp [rvecPN, pnv_zero]
  | _ :: _, [], _, h, _, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], _, h, _ => absurd h (by simp)
  | c :: d, lr :: low, ur :: up, h1, h2, z => by
    have ih := rvecPN_getD d low up (by simpa using h1) (by simpa using h2) z
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    show pnv ((cond (isZ c.1) (rvecPN d low up) (vaddPN (vscPN c lr ur) (rvecPN d low up))).getD z (0, 0)) = _
    cases hc : isZ c.1
    · simp only [cond_false]
      rw [vaddPN_getD, vscPN_getD]; ring
    · simp only [cond_true]
      rw [eI_eq c, (isZ_iff _).mp hc]; ring
def vecOK (r : List (ℤ × ℕ)) : List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool)
    (fun u => List.casesOn (motive := fun _ => Bool) u true (fun _ _ => false))
    (fun x _ ih u => List.casesOn (motive := fun _ => Bool) u false (fun p u' => and (chkE p 1 x 1) (ih u'))) r
theorem vecOK_sound : ∀ (r : List (ℤ × ℕ)) (u : List (ℕ × ℕ)), vecOK r u = true →
    ∀ z, eI (r.getD z (0, 0)) = pnv (u.getD z (0, 0))
  | [], [] => fun _ z => by simp [eI_zero, pnv_zero]
  | [], _ :: _ => fun h => by simp [vecOK] at h
  | _ :: _, [] => fun h => by simp [vecOK] at h
  | x :: r, p :: u => by
    intro h z
    change (and (chkE p 1 x 1) (vecOK r u)) = true at h
    rw [Bool.and_eq_true, chkE_iff] at h
    cases z with
    | zero => simpa using h.1.symm
    | succ z => simpa using vecOK_sound r u h.2 z
def allR (low up : List (List (ℤ × ℕ))) : List (List (ℤ × ℕ) × ℕ × ℕ) → List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool) (fun _ => true)
    (fun v _ ih rs => List.casesOn (motive := fun _ => Bool) rs false
      (fun r rs' => and (vecOK r (rvecPN v.1 low up)) (ih rs')))
abbrev cv0 : List (ℤ × ℕ) × ℕ × ℕ := ([], 0, 0)
theorem allR_sound (low up : List (List (ℤ × ℕ))) : ∀ (cv : List (List (ℤ × ℕ) × ℕ × ℕ))
    (rs : List (List (ℤ × ℕ))), allR low up cv rs = true → ∀ a < cv.length,
      vecOK (rs.getD a []) (rvecPN (cv.getD a cv0).1 low up) = true
  | [], _ => fun _ a ha => absurd ha (Nat.not_lt_zero _)
  | _ :: _, [] => fun h => by simp [allR] at h
  | v :: cv, r :: rs => by
    intro h a ha
    change (and (vecOK r (rvecPN v.1 low up)) (allR low up cv rs)) = true at h
    rw [Bool.and_eq_true] at h
    cases a with
    | zero => exact h.1
    | succ a => simpa using allR_sound low up cv rs h.2 a (by simpa using ha)
theorem getD_take {α : Type*} (d : α) : ∀ (l : List α) (m i : ℕ), i < m → (l.take m).getD i d = l.getD i d
  | [], _, _, _ => by simp
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: l, m + 1, i + 1, h => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take d l m i (by omega)
theorem getD_drop {α : Type*} (d : α) : ∀ (l : List α) (a k : ℕ), (l.drop a).getD k d = l.getD (a + k) d
  | [], a, k => by simp
  | x :: l, 0, k => by simp
  | x :: l, a + 1, k => by
    rw [List.drop_succ_cons, getD_drop d l a k, show a + 1 + k = (a + k) + 1 by omega, List.getD_cons_succ]
def lrowOK (QL lD : ℕ) (lrow : List (ℤ × ℕ)) : List ℤ → List (List (ℤ × ℕ) × ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ) × ℕ × ℕ) → Bool)
    (fun cv => List.casesOn (motive := fun _ => Bool) cv true (fun _ _ => false))
    (fun ln _ ih cv => List.casesOn (motive := fun _ => Bool) cv true
      (fun v cv' => and (chkE (dotPN v.1 lrow) QL (ln, 0) (Nat.mul (ddN v.2) lD)) (ih cv')))
theorem lrowOK_sound (QL lD : ℕ) (lrow : List (ℤ × ℕ)) : ∀ (lnr : List ℤ) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)),
    lrowOK QL lD lrow lnr cv = true → ∀ k < cv.length,
      pnv (dotPN (cv.getD k cv0).1 lrow) * QL = lnr.getD k 0 * (ddN (cv.getD k cv0).2 * lD : ℕ)
  | [], [] => fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | [], _ :: _ => fun h => by simp [lrowOK] at h
  | _ :: _, [] => fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | ln :: lnr, v :: cv => by
    intro h k hk
    change (and (chkE (dotPN v.1 lrow) QL (ln, 0) (Nat.mul (ddN v.2) lD))
      (lrowOK QL lD lrow lnr cv)) = true at h
    rw [Bool.and_eq_true, chkE_iff] at h
    cases k with
    | zero =>
      have h1 := h.1
      rw [eI_eq] at h1
      simpa using h1
    | succ k => simpa using lrowOK_sound QL lD lrow lnr cv h.2 k (by simpa using hk)
def allL (QL lD : ℕ) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)) : List (List ℤ) → List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool) (fun _ => true)
    (fun lnr _ ih lt => List.casesOn (motive := fun _ => Bool) lt false
      (fun lrow lt' => and (lrowOK QL lD lrow lnr cv) (ih lt')))
theorem allL_sound (QL lD : ℕ) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)) : ∀ (LN : List (List ℤ))
    (lt : List (List (ℤ × ℕ))), allL QL lD cv LN lt = true → ∀ i < LN.length,
      lrowOK QL lD (lt.getD i []) (LN.getD i []) cv = true
  | [], _ => fun _ i hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [] => fun h => by simp [allL] at h
  | lnr :: LN, lrow :: lt => by
    intro h i hi
    change (and (lrowOK QL lD lrow lnr cv) (allL QL lD cv LN lt)) = true at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => simpa using allL_sound QL lD cv LN lt h.2 i (by simpa using hi)
abbrev NE := List ℕ × List ℕ × (ℤ × ℕ)
def lgetN (tab : List NE) : ℕ → NE :=
  List.rec (motive := fun _ => ℕ → NE) (fun _ => ([], [], (0, 0)))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => NE) k a (fun k' => ih k')) tab
theorem lgetN_eq : ∀ (tab : List NE) (k : ℕ), lgetN tab k = tab.getD k ([], [], (0, 0))
  | [], k => by simp [lgetN]
  | a :: tab, 0 => rfl
  | a :: tab, k + 1 => by
    have := lgetN_eq tab k
    show lgetN tab k = _
    simpa using this
def nInB (tab : List NE) (nt : ℕ) (A : List ℕ) : List (ℤ × List ℕ) → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun t _ ih hs => List.casesOn (motive := fun _ => Bool) hs false
      (fun k hs' => and (and (Nat.blt k nt) (and (leq (lgetN tab k).1 A) (leq (lgetN tab k).2.1 t.2))) (ih hs')))
def nInS (tab : List NE) (c : ℤ) : List (ℤ × List ℕ) → List ℕ → ℤ :=
  List.rec (motive := fun _ => List ℕ → ℤ) (fun _ => 0)
    (fun t _ ih hs => List.casesOn (motive := fun _ => ℤ) hs 0
      (fun k hs' => Int.add (Int.mul (Int.mul c t.1) (eI (lgetN tab k).2.2)) (ih hs')))
def nOutB (tab : List NE) (nt : ℕ) (l' : List (ℤ × List ℕ)) : List (ℤ × List ℕ) → List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun _ => true)
    (fun s _ ih hs => List.casesOn (motive := fun _ => Bool) hs false
      (fun hrow hs' => and (nInB tab nt s.2 l' hrow) (ih hs')))
def nOutS (tab : List NE) (l' : List (ℤ × List ℕ)) : List (ℤ × List ℕ) → List (List ℕ) → ℤ :=
  List.rec (motive := fun _ => List (List ℕ) → ℤ) (fun _ => 0)
    (fun s _ ih hs => List.casesOn (motive := fun _ => ℤ) hs 0
      (fun hrow hs' => Int.add (nInS tab s.1 l' hrow) (ih hs')))
theorem nInS_sound (tab : List NE) (nt : ℕ) (hnt : nt ≤ tab.length) (V : List ℕ → List ℕ → ℝ)
    (hV : ∀ x ∈ tab, (eI x.2.2 : ℝ) = V x.1 x.2.1) (c : ℤ) (A : List ℕ) :
    ∀ (l' : List (ℤ × List ℕ)) (hs : List ℕ), nInB tab nt A l' hs = true →
      (nInS tab c l' hs : ℝ) = (l'.map fun t => (c : ℝ) * t.1 * V A t.2).sum
  | [], _ => fun _ => by simp [nInS]
  | _ :: _, [] => fun h => by simp [nInB] at h
  | t :: l', k :: hs => by
    intro h
    change (and (and (Nat.blt k nt) (and (leq (lgetN tab k).1 A) (leq (lgetN tab k).2.1 t.2)))
      (nInB tab nt A l' hs)) = true at h
    simp only [Bool.and_eq_true, Nat.blt_eq, leq_iff] at h
    obtain ⟨⟨hk, hA, hC⟩, hrest⟩ := h
    have ih := nInS_sound tab nt hnt V hV c A l' hs hrest
    show ((Int.add (Int.mul (Int.mul c t.1) (eI (lgetN tab k).2.2)) (nInS tab c l' hs) : ℤ) : ℝ) = _
    have hmem : lgetN tab k ∈ tab := by
      rw [lgetN_eq, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have hv := hV _ hmem
    rw [hA, hC] at hv
    rw [List.map_cons, List.sum_cons, ← ih]
    show (((c * t.1 * eI (lgetN tab k).2.2 + nInS tab c l' hs : ℤ)) : ℝ) = _
    push_cast
    rw [hv]
theorem nOutS_sound (tab : List NE) (nt : ℕ) (hnt : nt ≤ tab.length) (V : List ℕ → List ℕ → ℝ)
    (hV : ∀ x ∈ tab, (eI x.2.2 : ℝ) = V x.1 x.2.1) (l' : List (ℤ × List ℕ)) :
    ∀ (l : List (ℤ × List ℕ)) (hs : List (List ℕ)), nOutB tab nt l' l hs = true →
      (nOutS tab l' l hs : ℝ) = (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * V s.2 t.2).sum).sum
  | [], _ => fun _ => by simp [nOutS]
  | _ :: _, [] => fun h => by simp [nOutB] at h
  | s :: l, hrow :: hs => by
    intro h
    change (and (nInB tab nt s.2 l' hrow) (nOutB tab nt l' l hs)) = true at h
    rw [Bool.and_eq_true] at h
    have ih := nOutS_sound tab nt hnt V hV l' l hs h.2
    have hin := nInS_sound tab nt hnt V hV s.1 s.2 l' hrow h.1
    show (((nInS tab s.1 l' hrow + nOutS tab l' l hs : ℤ)) : ℝ) = _
    push_cast
    rw [hin, ih, List.map_cons, List.sum_cons]
def lgetE (l : List (ℤ × ℕ)) : ℕ → ℤ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℤ × ℕ) (fun _ => (0, 0))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => ℤ × ℕ) k a (fun k' => ih k')) l
theorem lgetE_eq : ∀ (l : List (ℤ × ℕ)) (k : ℕ), lgetE l k = l.getD k (0, 0)
  | [], k => by simp [lgetE]
  | a :: l, 0 => rfl
  | a :: l, k + 1 => by
    have := lgetE_eq l k
    show lgetE l k = _
    simpa using this
def peq (a b : ℤ × ℕ) : Bool := and (ieq a.1 b.1) (Nat.beq a.2 b.2)
theorem peq_iff (a b : ℤ × ℕ) : peq a b = true ↔ a = b := by
  unfold peq
  rw [Bool.and_eq_true, ieq_iff, beq_iff, Prod.ext_iff]
def EF : ℕ := 104
def scE (x : ℤ × ℕ) : ℤ := Int.mul x.1 (Int.ofNat (Nat.pow 2 (Nat.sub EF x.2)))
def numF (g k : ℕ) : ℤ :=
  if g < 8 then (if k ≤ 8 then scE (lget (0, 0) (lget [] B16.Rd (g + 1)) k) else 0)
  else if g < 27 then (if k = g + 1 then scE (lget (0, 0) B16.sd (g - 8)) else 0) else 0
def slotW (k : ℕ) : List ℕ := if k = 0 then [] else [k - 1]
def facT (g : ℕ) : List (ℤ × List ℕ) :=
  if g = 27 then [(Int.ofNat (Nat.pow 2 EF), [27])]
  else ((List.range 29).map fun k => (numF g k, slotW k)).filter fun t => !isZ t.1
def fsOf (code : ℕ) : List ℕ := (List.range 28).flatMap fun i => List.replicate (dgT 257 code i) i
def mulT (l1 l2 : List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  l1.flatMap fun a => l2.map fun b => (Int.mul a.1 b.1, a.2 ++ b.2)
def expK : List ℕ → List (ℤ × List ℕ)
  | [] => [(1, [])]
  | g :: fs => mulT (facT g) (expK fs)
def srtT (l : List (ℤ × List ℕ)) : List (ℤ × List ℕ) := l.map fun t => (t.1, t.2.insertionSort (· ≤ ·))
def scT (k : ℤ) (l : List (ℤ × List ℕ)) : List (ℤ × List ℕ) := l.map fun t => (Int.mul k t.1, t.2)
def QC : ℕ := 257 ^ 27
def aNq : ℕ := 690927873180047
def aDq : ℕ := 1392300000000000
def qw (G code : ℕ) (c : ℤ × ℕ) : ℤ :=
  Int.neg (Int.mul (Int.ofNat aDq) (Int.mul c.1 (Int.ofNat (Nat.pow 2 (G - c.2 - EF * (fsOf code).length)))))
def lq (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ) : List (ℤ × List ℕ) :=
  (Int.ofNat (Nat.mul aDq (Nat.pow 2 G)), [27]) :: (Int.ofNat (Nat.mul aNq (Nat.pow 2 G)), []) ::
    (cs.zip qs).flatMap fun x => scT (qw G x.1.code x.2) (expK (fsOf x.1.code))
def coordT (cs : List Coord) (qs : List (ℤ × ℕ)) (G code : ℕ) : List (ℤ × List ℕ) :=
  srtT (cond (Nat.beq code QC) (lq cs qs G) (expK (fsOf code)))
def coordD (G : ℕ) (sig : ℤ × ℕ) (code : ℕ) : ℕ × ℕ :=
  cond (Nat.beq code QC) (Nat.mul (Int.toNat sig.1) aDq, Nat.sub G sig.2) (1, Nat.mul EF (fsOf code).length)
def pairEq (a b : ℕ × ℕ) : Bool := and (Nat.beq a.1 b.1) (Nat.beq a.2 b.2)
theorem pairEq_iff (a b : ℕ × ℕ) : pairEq a b = true ↔ a = b := by
  unfold pairEq
  rw [Bool.and_eq_true, beq_iff, beq_iff, Prod.ext_iff]
def chkA (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ) (sig : ℤ × ℕ) (rw : List (List ℕ)) :
    List Coord → List (List (ℤ × ℕ) × ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ) × ℕ × ℕ) → Bool)
    (fun cv => List.casesOn (motive := fun _ => Bool) cv true (fun _ _ => false))
    (fun x _ ih cv => List.casesOn (motive := fun _ => Bool) cv false (fun v cv' =>
      and (and (or (Nat.beq x.code QC) (Nat.beq (dgT 257 x.code 27) 0))
        (and (allMem rw (coordT cs qs G x.code))
          (and (denseOK (coordT cs qs G x.code) rw v.1) (pairEq (coordD G sig x.code) v.2)))) (ih cv')))
theorem chkA_sound (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ) (sig : ℤ × ℕ) (rw : List (List ℕ)) :
    ∀ (xs : List Coord) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)), chkA cs qs G sig rw xs cv = true →
      cv.length = xs.length ∧ ∀ a < xs.length,
        ((xs.getD a ⟨0, 1, 0, []⟩).code = QC ∨ dgT 257 (xs.getD a ⟨0, 1, 0, []⟩).code 27 = 0) ∧
        (∀ t ∈ coordT cs qs G (xs.getD a ⟨0, 1, 0, []⟩).code, t.2 ∈ rw) ∧
        denseOK (coordT cs qs G (xs.getD a ⟨0, 1, 0, []⟩).code) rw (cv.getD a cv0).1 = true ∧
        coordD G sig (xs.getD a ⟨0, 1, 0, []⟩).code = (cv.getD a cv0).2
  | [], [] => fun _ => ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | [], _ :: _ => fun h => by simp [chkA] at h
  | _ :: _, [] => fun h => by simp [chkA] at h
  | x :: xs, v :: cv => by
    intro h
    change (and (and (or (Nat.beq x.code QC) (Nat.beq (dgT 257 x.code 27) 0))
      (and (allMem rw (coordT cs qs G x.code))
        (and (denseOK (coordT cs qs G x.code) rw v.1) (pairEq (coordD G sig x.code) v.2))))
      (chkA cs qs G sig rw xs cv)) = true at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff, pairEq_iff] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    obtain ⟨hl, ih⟩ := chkA_sound cs qs G sig rw xs cv h5
    refine ⟨by simp [hl], fun a ha => ?_⟩
    cases a with
    | zero => exact ⟨by simpa using h1, by simpa using allMem_sound rw _ h2, h3, h4⟩
    | succ a => simpa using ih a (by simpa using ha)
def chkN1 (tab : List NE) (nt nD : ℕ) (nm : NormE) (hs : List (List ℕ)) : Bool :=
  cond (Nat.beq nm.kind 2)
    (and (Nat.beq (dgT 257 nm.code 27) 0)
      (and (nOutB tab nt (srtT (expK (fsOf nm.code))) (srtT (expK (fsOf nm.code))) hs)
        (ieq (Int.mul (nOutS tab (srtT (expK (fsOf nm.code))) (srtT (expK (fsOf nm.code))) hs) (Int.ofNat nm.qn))
          (Int.mul nm.pn (Int.ofNat (Nat.mul (Nat.pow 2 (Nat.mul 2 (Nat.mul EF (fsOf nm.code).length))) nD))))))
    true
def chkN (tab : List NE) (nt nD : ℕ) : List NormE → List (List (List ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (List ℕ)) → Bool) (fun _ => true)
    (fun nm _ ih hss => List.casesOn (motive := fun _ => Bool) hss false
      (fun hs hss' => and (chkN1 tab nt nD nm hs) (ih hss')))
theorem chkN_sound (tab : List NE) (nt nD : ℕ) : ∀ (nms : List NormE) (hss : List (List (List ℕ))),
    chkN tab nt nD nms hss = true → ∀ nm ∈ nms, ∃ hs, chkN1 tab nt nD nm hs = true
  | [], _ => fun _ nm h => absurd h (by simp)
  | _ :: _, [] => fun h => by simp [chkN] at h
  | nm :: nms, hs :: hss => by
    intro h nm' hm
    change (and (chkN1 tab nt nD nm hs) (chkN tab nt nD nms hss)) = true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hs, h.1⟩
    · exact chkN_sound tab nt nD nms hss h.2 nm' hm
theorem pairUp_len {α : Type} : ∀ (l : List (BT α)), Even l.length → (pairUp l).length * 2 = l.length := by
  intro l h
  suffices ∀ (l : List (BT α)),
      (∀ a, ((List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) l) (some a)).length * 2 =
        l.length + 1 ∨ Odd (l.length + 1)) ∧
      ((pairUp l).length * 2 = l.length ∨ Odd l.length) by
    rcases (this l).2 with h1 | h2
    · exact h1
    · exfalso; obtain ⟨k, hk⟩ := h; obtain ⟨m, hm⟩ := h2; omega
  intro l
  induction l with
  | nil =>
    constructor
    · intro a; right; exact ⟨0, by simp⟩
    · left; rfl
  | cons x l ih =>
    constructor
    · intro a
      show (BT.node a x :: pairUp l).length * 2 = (x :: l).length + 1 ∨ Odd ((x :: l).length + 1)
      rcases ih.2 with h1 | ⟨k, hk⟩
      · left; simp only [List.length_cons] at h1 ⊢; omega
      · right; simp only [List.length_cons] at hk ⊢; exact ⟨k + 1, by omega⟩
    · show ((List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) l) (some x)).length * 2 =
        (x :: l).length ∨ Odd (x :: l).length
      simpa [List.length_cons] using ih.1 x
theorem pairUp_getD {α : Type} (dflt : α) : ∀ (l : List (BT α)) (j : ℕ), 2 * j + 1 < l.length →
    (pairUp l).getD j (BT.leaf dflt) = BT.node (l.getD (2 * j) (BT.leaf dflt)) (l.getD (2 * j + 1) (BT.leaf dflt)) := by
  intro l
  suffices ∀ (l : List (BT α)),
      (∀ (a : BT α) (j : ℕ), 2 * j < l.length →
        ((List.rec (motive := fun _ => Option (BT α) → List (BT α))
          (fun o => Option.rec [] (fun a => [a]) o)
          (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) l) (some a)).getD j (BT.leaf dflt) =
        BT.node ((a :: l).getD (2 * j) (BT.leaf dflt)) ((a :: l).getD (2 * j + 1) (BT.leaf dflt))) ∧
      (∀ (j : ℕ), 2 * j + 1 < l.length →
        (pairUp l).getD j (BT.leaf dflt) = BT.node (l.getD (2 * j) (BT.leaf dflt)) (l.getD (2 * j + 1) (BT.leaf dflt))) from
    (this l).2
  intro l
  induction l with
  | nil => exact ⟨fun _ _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  | cons x l ih =>
    constructor
    · intro a j hj
      cases j with
      | zero => rfl
      | succ j =>
        show (pairUp l).getD j (BT.leaf dflt) = _
        rw [ih.2 j (by simp only [List.length_cons] at hj; omega)]
        simp [show 2 * (j + 1) = 2 * j + 2 by omega]
    · intro j hj
      exact ih.1 x j (by simp only [List.length_cons] at hj; omega)
theorem btGet_succ_node {α : Type} (dflt : α) (l r : BT α) (k i : ℕ) :
    btGet dflt (BT.node l r) (k + 1) i =
      cond (Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0) (btGet dflt l k i) (btGet dflt r k i) := rfl
theorem btGet_mkBT_iter {α : Type} (dflt : α) (base : List α) :
    ∀ (s d : ℕ) (ls : List (BT α)),
      ls.length = 2 ^ d →
      (∀ j < ls.length, ∀ r < 2 ^ s, btGet dflt (ls.getD j (BT.leaf dflt)) s r = base.getD (j * 2 ^ s + r) dflt) →
      ∀ (k : ℕ), k ≤ d →
        let out := Nat.rec (motive := fun _ => List (BT α)) ls (fun _ xs => pairUp xs) k
        out.length = 2 ^ (d - k) ∧
        ∀ j < out.length, ∀ r < 2 ^ (s + k),
          btGet dflt (out.getD j (BT.leaf dflt)) (s + k) r = base.getD (j * 2 ^ (s + k) + r) dflt := by
  intro s d ls hlen hinv k hk
  induction k generalizing s d ls with
  | zero =>
    refine ⟨by simpa using hlen, by simpa using hinv⟩
  | succ k ih =>
    have hd : 1 ≤ d := by omega
    have hev : Even ls.length := by
      rw [hlen]
      refine ⟨2 ^ (d - 1), ?_⟩
      have : 2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
      rw [this, pow_succ]; omega
    have hplen : (pairUp ls).length = 2 ^ (d - 1) := by
      have h1 := pairUp_len ls hev
      rw [hlen] at h1
      have h2 : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = d - 1 + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    have hpinv : ∀ j < (pairUp ls).length, ∀ r < 2 ^ (s + 1),
        btGet dflt ((pairUp ls).getD j (BT.leaf dflt)) (s + 1) r = base.getD (j * 2 ^ (s + 1) + r) dflt := by
      intro j hj r hr
      have hj2 : 2 * j + 1 < ls.length := by
        rw [hlen]; rw [hplen] at hj
        have h2 : 2 ^ d = 2 ^ (d - 1) * 2 := by
          have : d = d - 1 + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        omega
      rw [pairUp_getD dflt ls j hj2, btGet_succ_node]
      have hsh : Nat.shiftRight r s = r / 2 ^ s := Nat.shiftRight_eq_div_pow r s
      have hmod : Nat.mod (r / 2 ^ s) 2 = (r / 2 ^ s) % 2 := rfl
      rw [hsh, hmod]
      have hdiv_lt : r / 2 ^ s < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
        rw [pow_succ'] at hr; exact hr
      have hbt_mod : ∀ (t : BT α) (a : ℕ), btGet dflt t s a = btGet dflt t s (a % 2 ^ s) := by
        clear hinv ih hplen hlen hev hk hd hj hj2 hsh hmod hdiv_lt r hr j
        intro t
        induction s generalizing t with
        | zero => intro a; cases t <;> rfl
        | succ m ihm =>
          intro a
          cases t with
          | leaf x => rfl
          | node l r' =>
            rw [btGet_succ_node, btGet_succ_node]
            have hbit : (a >>> m) % 2 = ((a % 2 ^ (m + 1)) >>> m) % 2 := by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, mul_comm (2 ^ m) 2]
              have hq : a % (2 * 2 ^ m) / 2 ^ m = (a / 2 ^ m) % 2 := by
                have h1 := Nat.div_add_mod a (2 ^ m)
                have h2 := Nat.div_add_mod (a / 2 ^ m) 2
                have hm : a % 2 ^ m < 2 ^ m := Nat.mod_lt a (Nat.two_pow_pos m)
                have hq0 : a % (2 * 2 ^ m) = 2 ^ m * ((a / 2 ^ m) % 2) + a % 2 ^ m := by
                  have hd : a = 2 * 2 ^ m * (a / 2 ^ m / 2) + (2 ^ m * ((a / 2 ^ m) % 2) + a % 2 ^ m) := by
                    calc a = 2 ^ m * (a / 2 ^ m) + a % 2 ^ m := h1.symm
                      _ = 2 ^ m * (2 * (a / 2 ^ m / 2) + (a / 2 ^ m) % 2) + a % 2 ^ m := by rw [h2]
                      _ = 2 * 2 ^ m * (a / 2 ^ m / 2) + (2 ^ m * ((a / 2 ^ m) % 2) + a % 2 ^ m) := by ring
                  have hlt : 2 ^ m * ((a / 2 ^ m) % 2) + a % 2 ^ m < 2 * 2 ^ m := by
                    have : (a / 2 ^ m) % 2 ≤ 1 := by omega
                    nlinarith [Nat.two_pow_pos m]
                  conv_lhs => rw [hd]
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
                rw [hq0, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hm, Nat.add_zero]
              rw [hq, Nat.mod_mod]
            have hb : Nat.beq (Nat.mod (Nat.shiftRight a m) 2) 0 =
                Nat.beq (Nat.mod (Nat.shiftRight (a % 2 ^ (m + 1)) m) 2) 0 := by
              change Nat.beq ((a >>> m) % 2) 0 = Nat.beq (((a % 2 ^ (m + 1)) >>> m) % 2) 0
              rw [hbit]
            rw [hb]
            have hm1 : a % 2 ^ (m + 1) % 2 ^ m = a % 2 ^ m :=
              Nat.mod_mod_of_dvd a (by rw [pow_succ]; exact dvd_mul_right _ _)
            cases Nat.beq (Nat.mod (Nat.shiftRight (a % 2 ^ (m + 1)) m) 2) 0
            · simp only [cond_false]; rw [ihm r' a, ihm r' (a % 2 ^ (m + 1)), hm1]
            · simp only [cond_true]; rw [ihm l a, ihm l (a % 2 ^ (m + 1)), hm1]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdiv_lt) with h0 | h1
      · have hq : r / 2 ^ s = 0 := by omega
        have hrlt : r < 2 ^ s := by
          have := Nat.div_add_mod r (2 ^ s); rw [hq] at this; have := Nat.mod_lt r (Nat.two_pow_pos s); omega
        rw [hq]; simp only [Nat.zero_mod, Nat.beq_refl, cond_true]
        rw [hinv (2 * j) (by omega) r hrlt]
        congr 1; rw [pow_succ]; ring
      · rw [h1]; simp only [show Nat.beq (1 % 2) 0 = false from rfl, cond_false]
        rw [hbt_mod _ r, hinv (2 * j + 1) hj2 (r % 2 ^ s) (Nat.mod_lt r (Nat.two_pow_pos s))]
        congr 1
        have hdm := Nat.div_add_mod r (2 ^ s)
        rw [h1, mul_one] at hdm
        rw [pow_succ]; linarith
    have hrec : Nat.rec (motive := fun _ => List (BT α)) ls (fun _ xs => pairUp xs) (k + 1) =
        Nat.rec (motive := fun _ => List (BT α)) (pairUp ls) (fun _ xs => pairUp xs) k := by
      clear ih hinv hpinv hplen hlen hev hk hd
      induction k with
      | zero => rfl
      | succ k ihk => show pairUp _ = pairUp _; rw [ihk]
    rw [hrec]
    obtain ⟨hL, hG⟩ := ih (s + 1) (d - 1) (pairUp ls) hplen hpinv (by omega)
    refine ⟨by rw [hL]; congr 1; omega, ?_⟩
    intro j hj r hr
    have hsk : s + 1 + k = s + (k + 1) := by omega
    rw [← hsk]
    exact hG j hj r (by rw [hsk]; exact hr)
theorem btGet_mkBT_getD {α : Type} (dflt : α) (d : ℕ) (l : List α) (hl : l.length ≤ 2 ^ d)
    (i : ℕ) (hi : i < 2 ^ d) : btGet dflt (mkBT d dflt l) d i = l.getD i dflt := by
  let pad := l ++ List.replicate (2 ^ d - l.length) dflt
  have hpad_len : pad.length = 2 ^ d := by simp [pad]; omega
  have hsh : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
  have hbase : pad.map BT.leaf = (l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf := by
    change (l ++ List.replicate (2 ^ d - l.length) dflt).map BT.leaf = (l ++ List.replicate (Nat.shiftLeft 1 d - l.length) dflt).map BT.leaf
    rw [hsh]
  have hinv0 : ∀ j < (pad.map BT.leaf).length, ∀ r < 2 ^ 0,
      btGet dflt ((pad.map BT.leaf).getD j (BT.leaf dflt)) 0 r = pad.getD (j * 2 ^ 0 + r) dflt := by
    intro j hj r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [List.length_map] at hj
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using hj)]
    simp [btGet]
  obtain ⟨hL, hG⟩ := btGet_mkBT_iter dflt pad 0 d (pad.map BT.leaf) (by rw [List.length_map, hpad_len]) hinv0 d le_rfl
  unfold mkBT
  rw [← hbase]
  set out := Nat.rec (motive := fun _ => List (BT α)) (pad.map BT.leaf) (fun _ xs => pairUp xs) d
  have hL1 : out.length = 1 := by simpa using hL
  cases hout : out with
  | nil => simp [hout] at hL1
  | cons root rest =>
    have h0 : 0 < out.length := by omega
    have hg := hG 0 h0 i (by simpa using hi)
    simp only [hout, List.getD_cons_zero, zero_mul, zero_add] at hg
    simp only [List.head?_cons, Option.getD_some]
    rw [hg]
    rcases Nat.lt_or_ge i l.length with hil | hil
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hil]
      exact List.getElem_append_left hil
    · rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_default _ _ hil]
def peelCol : List (ℤ × ℕ) → List (List (ℤ × ℕ)) → Option (List (List (ℤ × ℕ)))
  | [], [] => some []
  | c :: cs, (x :: row) :: lows =>
    cond (peq x c)
      (Option.casesOn (peelCol cs lows) none (fun rest => some (row :: rest)))
      none
  | _, _ => none
theorem peelCol_sound : ∀ (col : List (ℤ × ℕ)) (lows lows' : List (List (ℤ × ℕ))),
    peelCol col lows = some lows' →
    lows.length = col.length ∧ lows'.length = col.length ∧
      ∀ r < col.length, lows.getD r [] = col.getD r (0, 0) :: lows'.getD r []
  | [], [], lows', h => by
    simp [peelCol] at h; subst h; exact ⟨rfl, rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, h => by simp [peelCol] at h
  | _ :: _, [], _, h => by simp [peelCol] at h
  | _ :: _, [] :: _, _, h => by simp [peelCol] at h
  | c :: cs, (x :: row) :: lows, lows', h => by
    simp only [peelCol] at h
    cases hpe : peq x c
    · rw [hpe, cond_false] at h; cases h
    · rw [hpe, cond_true] at h
      have hxc : x = c := (peq_iff x c).mp hpe
      cases hrec : peelCol cs lows with
      | none => rw [hrec] at h; cases h
      | some rest =>
        rw [hrec] at h
        injection h with hEq; subst hEq
        obtain ⟨h1, h2, h3⟩ := peelCol_sound cs lows rest hrec
        refine ⟨by simp [h1], by simp [h2], fun r hr => ?_⟩
        cases r with
        | zero => simp [hxc]
        | succ r => simpa using h3 r (by simpa using hr)
def lowOKFast : List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → Bool
  | [], [] => true
  | (_ :: col) :: tab, [] :: lows =>
    Option.casesOn (peelCol col lows) false (fun lows' => lowOKFast tab lows')
  | _, _ => false
theorem lowOKFast_sound : ∀ (tab lows : List (List (ℤ × ℕ))), lowOKFast tab lows = true →
    lows.length = tab.length ∧
      ∀ k < lows.length, (lows.getD k []).length = k ∧
        ∀ j < k, (lows.getD k []).getD j (0, 0) = (tab.getD j []).getD (k - j) (0, 0)
  | [], [], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => by simp [lowOKFast] at h
  | [] :: _, _, h => by simp [lowOKFast] at h
  | (_ :: _) :: _, [], h => by simp [lowOKFast] at h
  | (_ :: _) :: _, (_ :: _) :: _, h => by simp [lowOKFast] at h
  | (d :: col) :: tab, [] :: lows, h => by
    simp only [lowOKFast] at h
    cases hp : peelCol col lows with
    | none => rw [hp] at h; cases h
    | some lows' =>
      rw [hp] at h
      obtain ⟨hl1, hl2, hrow⟩ := peelCol_sound col lows lows' hp
      obtain ⟨htlen, hih⟩ := lowOKFast_sound tab lows' h
      refine ⟨by simp [hl1, ← hl2, htlen], fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ k =>
        have hk' : k < col.length := by simp at hk; omega
        have hk'' : k < lows'.length := by omega
        have hkr := hrow k hk'
        obtain ⟨hlen', hent'⟩ := hih k hk''
        refine ⟨?_, fun j hj => ?_⟩
        · simp only [List.getD_cons_succ, hkr, List.length_cons, hlen']
        · cases j with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_cons_zero, hkr, Nat.sub_zero]
          | succ j =>
            simp only [List.getD_cons_succ, hkr]
            have := hent' j (by omega)
            rw [this]
            congr 1; omega
abbrev SPN := ℕ × ℕ × ℕ
def spnVal (p : SPN) : ℤ := ((p.1 : ℤ) - p.2.1) * (2 : ℤ) ^ p.2.2
def absN (m : ℤ) : ℕ := Int.casesOn (motive := fun _ => ℕ) m (fun n => n) (fun n => Nat.succ n)
theorem eI_absN (x : ℤ × ℕ) : eI x = cond (ng x) (-(absN x.1 : ℤ)) (absN x.1 : ℤ) * (2 : ℤ) ^ x.2 := by
  obtain ⟨m, e⟩ := x
  rw [eI_eq]
  cases m with
  | ofNat n => simp [ng, absN]
  | negSucc n => simp [ng, absN, Int.negSucc_eq]
def mulSPN (a b : ℤ × ℕ) : SPN :=
  let p := Nat.mul (absN a.1) (absN b.1)
  let e := Nat.add a.2 b.2
  cond (sx (ng a) (ng b)) (0, p, e) (p, 0, e)
theorem spnVal_mulSPN (a b : ℤ × ℕ) : spnVal (mulSPN a b) = eI a * eI b := by
  rw [eI_absN a, eI_absN b]
  unfold mulSPN spnVal sx
  cases ng a <;> cases ng b <;> simp [Nat.mul_eq, Nat.add_eq, pow_add] <;> ring
def addSPN (p q : SPN) : SPN :=
  cond (Nat.beq p.1 0 && Nat.beq p.2.1 0) q
    (cond (Nat.beq q.1 0 && Nat.beq q.2.1 0) p
      (cond (Nat.ble p.2.2 q.2.2)
        (let d := Nat.sub q.2.2 p.2.2
         (Nat.add p.1 (Nat.shiftLeft q.1 d), Nat.add p.2.1 (Nat.shiftLeft q.2.1 d), p.2.2))
        (let d := Nat.sub p.2.2 q.2.2
         (Nat.add (Nat.shiftLeft p.1 d) q.1, Nat.add (Nat.shiftLeft p.2.1 d) q.2.1, q.2.2))))
theorem spnVal_addSPN (p q : SPN) : spnVal (addSPN p q) = spnVal p + spnVal q := by
  obtain ⟨p1, p2, pe⟩ := p
  obtain ⟨q1, q2, qe⟩ := q
  unfold addSPN spnVal
  cases hp : (Nat.beq p1 0 && Nat.beq p2 0)
  · simp only [cond_false]
    cases hq : (Nat.beq q1 0 && Nat.beq q2 0)
    · simp only [cond_false]
      cases hle : Nat.ble pe qe
      · simp only [cond_false]
        have hlt : qe ≤ pe := by
          have : ¬(pe ≤ qe) := fun h => by rw [Nat.ble_eq.mpr h] at hle; cases hle
          omega
        have hs1 : Nat.shiftLeft p1 (Nat.sub pe qe) = p1 * 2 ^ (pe - qe) := Nat.shiftLeft_eq p1 (pe - qe)
        have hs2 : Nat.shiftLeft p2 (Nat.sub pe qe) = p2 * 2 ^ (pe - qe) := Nat.shiftLeft_eq p2 (pe - qe)
        simp only [Nat.add_eq, hs1, hs2]
        have hp : (2 : ℤ) ^ (pe - qe) * (2 : ℤ) ^ qe = (2 : ℤ) ^ pe := by
          rw [← pow_add, Nat.sub_add_cancel hlt]
        push_cast
        calc ((p1 : ℤ) * 2 ^ (pe - qe) + q1 - (p2 * 2 ^ (pe - qe) + q2)) * 2 ^ qe
            = ((p1 : ℤ) - p2) * (2 ^ (pe - qe) * 2 ^ qe) + ((q1 : ℤ) - q2) * 2 ^ qe := by ring
          _ = ((p1 : ℤ) - p2) * 2 ^ pe + ((q1 : ℤ) - q2) * 2 ^ qe := by rw [hp]
      · simp only [cond_true]
        have hle' : pe ≤ qe := Nat.ble_eq.mp hle
        have hs1 : Nat.shiftLeft q1 (Nat.sub qe pe) = q1 * 2 ^ (qe - pe) := Nat.shiftLeft_eq q1 (qe - pe)
        have hs2 : Nat.shiftLeft q2 (Nat.sub qe pe) = q2 * 2 ^ (qe - pe) := Nat.shiftLeft_eq q2 (qe - pe)
        simp only [Nat.add_eq, hs1, hs2]
        have hp : (2 : ℤ) ^ (qe - pe) * (2 : ℤ) ^ pe = (2 : ℤ) ^ qe := by
          rw [← pow_add, Nat.sub_add_cancel hle']
        push_cast
        calc ((p1 : ℤ) + q1 * 2 ^ (qe - pe) - (p2 + q2 * 2 ^ (qe - pe))) * 2 ^ pe
            = ((p1 : ℤ) - p2) * 2 ^ pe + ((q1 : ℤ) - q2) * (2 ^ (qe - pe) * 2 ^ pe) := by ring
          _ = ((p1 : ℤ) - p2) * 2 ^ pe + ((q1 : ℤ) - q2) * 2 ^ qe := by rw [hp]
    · simp only [cond_true, Bool.and_eq_true, beq_iff] at hq ⊢
      rw [hq.1, hq.2]; simp
  · simp only [cond_true, Bool.and_eq_true, beq_iff] at hp ⊢
    rw [hp.1, hp.2]; simp
def stepV2M (k mask : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.land p.1 mask) 0) (Nat.shiftRight p.1 k, Nat.add p.2 k) p
theorem stepV2M_eq (k : ℕ) (p : ℕ × ℕ) :
    (stepV2M k (Nat.sub (Nat.shiftLeft 1 k) 1) p).1 * 2 ^ (stepV2M k (Nat.sub (Nat.shiftLeft 1 k) 1) p).2 =
      p.1 * 2 ^ p.2 := by
  unfold stepV2M
  cases hb : Nat.beq (Nat.land p.1 (Nat.sub (Nat.shiftLeft 1 k) 1)) 0
  · simp
  · simp only [Bool.cond_true]
    have h0 := (beq_iff _ _).mp hb
    have hsh : Nat.shiftLeft 1 k = 2 ^ k := by change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]
    have hmod : p.1 % 2 ^ k = 0 := by
      have hland : Nat.land p.1 (Nat.sub (Nat.shiftLeft 1 k) 1) = p.1 % 2 ^ k := by
        have : Nat.land p.1 (Nat.sub (Nat.shiftLeft 1 k) 1) = p.1 &&& (2 ^ k - 1) := by rw [← hsh]; rfl
        rw [this]; exact Nat.and_two_pow_sub_one_eq_mod p.1 k
      rw [← hland]; exact h0
    have hsr : Nat.shiftRight p.1 k = p.1 / 2 ^ k := Nat.shiftRight_eq_div_pow p.1 k
    rw [hsr, Nat.add_eq, pow_add, ← mul_assoc, mul_right_comm,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
def stripV2M (n : ℕ) : ℕ × ℕ :=
  cond (Nat.beq n 0) (0, 0)
    (stepV2M 1 (Nat.sub (Nat.shiftLeft 1 1) 1)
      (stepV2M 2 (Nat.sub (Nat.shiftLeft 1 2) 1)
        (stepV2M 4 (Nat.sub (Nat.shiftLeft 1 4) 1)
          (stepV2M 8 (Nat.sub (Nat.shiftLeft 1 8) 1)
            (stepV2M 16 (Nat.sub (Nat.shiftLeft 1 16) 1)
              (stepV2M 32 (Nat.sub (Nat.shiftLeft 1 32) 1)
                (stepV2M 64 (Nat.sub (Nat.shiftLeft 1 64) 1)
                  (stepV2M 128 (Nat.sub (Nat.shiftLeft 1 128) 1)
                    (stepV2M 256 (Nat.sub (Nat.shiftLeft 1 256) 1)
                      (stepV2M 512 (Nat.sub (Nat.shiftLeft 1 512) 1) (n, 0)))))))))))
theorem stripV2M_eq (n : ℕ) : (stripV2M n).1 * 2 ^ (stripV2M n).2 = n := by
  unfold stripV2M
  cases hb : Nat.beq n 0
  · simp only [Bool.cond_false]
    repeat rw [stepV2M_eq]
    simp
  · simp [(beq_iff _ _).mp hb]
def eqAddShl (a b r d : ℕ) : Bool :=
  cond (Nat.beq d 0) (Nat.beq a (Nat.add b r))
    (let mask := Nat.sub (Nat.shiftLeft 1 d) 1
     Nat.beq (Nat.land a mask) (Nat.land b mask) &&
       Nat.beq (Nat.shiftRight a d) (Nat.add (Nat.shiftRight b d) r))
private theorem eqAddShl_sound (a b r d : ℕ) (h : eqAddShl a b r d = true) :
    a = b + r * 2 ^ d := by
  unfold eqAddShl at h
  cases hd : Nat.beq d 0
  · rw [hd, Bool.cond_false, Bool.and_eq_true] at h
    have hsh : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    have hmod : a % 2 ^ d = b % 2 ^ d := by
      have hm1 : Nat.land a (Nat.sub (Nat.shiftLeft 1 d) 1) = a % 2 ^ d := by
        have : Nat.land a (Nat.sub (Nat.shiftLeft 1 d) 1) = a &&& (2 ^ d - 1) := by rw [← hsh]; rfl
        rw [this]; exact Nat.and_two_pow_sub_one_eq_mod a d
      have hm2 : Nat.land b (Nat.sub (Nat.shiftLeft 1 d) 1) = b % 2 ^ d := by
        have : Nat.land b (Nat.sub (Nat.shiftLeft 1 d) 1) = b &&& (2 ^ d - 1) := by rw [← hsh]; rfl
        rw [this]; exact Nat.and_two_pow_sub_one_eq_mod b d
      rw [← hm1, ← hm2]; exact (beq_iff _ _).mp h.1
    have hdiv : a / 2 ^ d = b / 2 ^ d + r := by
      have h2 : a >>> d = b >>> d + r := (beq_iff _ _).mp h.2
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h2
      exact h2
    have ha := Nat.div_add_mod a (2 ^ d)
    have hb := Nat.div_add_mod b (2 ^ d)
    have hmul : 2 ^ d * (a / 2 ^ d) = 2 ^ d * (b / 2 ^ d) + r * 2 ^ d := by
      rw [hdiv, mul_add, mul_comm (2 ^ d) r]
    omega
  · rw [hd, Bool.cond_true] at h
    have hd0 := (beq_iff _ _).mp hd
    subst hd0
    have h1 := (beq_iff _ _).mp h
    simpa [Nat.add_eq] using h1
def chkES (p : SPN) (qM qE : ℕ) (o : ℤ × ℕ) (dm de oDM oDE : ℕ) : Bool :=
  let s1 := Nat.add p.2.2 qE
  let s2 := Nat.add (Nat.add o.2 de) oDE
  let a := Nat.mul p.1 qM
  let b := Nat.mul p.2.1 qM
  let r := Nat.mul (absN o.1) (Nat.mul dm oDM)
  cond (Nat.ble s1 s2)
    (let d2 := Nat.sub s2 s1
     cond (ng o) (eqAddShl b a r d2) (eqAddShl a b r d2))
    (let d1 := Nat.sub s1 s2
     cond (ng o) (eqAddShl (Nat.shiftLeft b d1) (Nat.shiftLeft a d1) r 0)
       (eqAddShl (Nat.shiftLeft a d1) (Nat.shiftLeft b d1) r 0))
theorem chkES_sound (p : SPN) (qM qE : ℕ) (o : ℤ × ℕ) (dm de oDM oDE : ℕ)
    (h : chkES p qM qE o dm de oDM oDE = true) :
    spnVal p * ((qM * 2 ^ qE : ℕ) : ℤ) = eI o * (((dm * 2 ^ de) * (oDM * 2 ^ oDE) : ℕ) : ℤ) := by
  obtain ⟨p1, p2, pe⟩ := p
  unfold chkES at h
  dsimp only at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at h
  set s1 := pe + qE
  set s2 := o.2 + de + oDE
  rw [spnVal, eI_absN o]
  dsimp only
  cases hb : Nat.ble s1 s2
  · rw [hb, Bool.cond_false] at h
    have hgt : s2 ≤ s1 := by
      have : ¬(s1 ≤ s2) := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb
      omega
    have hp1 : (2 : ℤ) ^ (s1 - s2) * (2 : ℤ) ^ s2 = (2 : ℤ) ^ pe * (2 : ℤ) ^ qE := by
      rw [← pow_add, Nat.sub_add_cancel hgt, ← pow_add]
    have hp2 : (2 : ℤ) ^ s2 = (2 : ℤ) ^ o.2 * (2 : ℤ) ^ de * (2 : ℤ) ^ oDE := by
      rw [← pow_add, ← pow_add]
    cases hng : ng o
    · rw [hng, Bool.cond_false] at h
      have heq : (p1 * qM) <<< (s1 - s2) = (p2 * qM) <<< (s1 - s2) + absN o.1 * (dm * oDM) * 2 ^ 0 :=
        eqAddShl_sound _ _ _ _ h
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_zero, mul_one] at heq
      have hz : ((p1 * qM * 2 ^ (s1 - s2) : ℕ) : ℤ) =
          ((p2 * qM * 2 ^ (s1 - s2) + absN o.1 * (dm * oDM) : ℕ) : ℤ) := by rw [heq]
      simp only [Bool.cond_false]
      push_cast at hz ⊢
      calc ((p1 : ℤ) - p2) * 2 ^ pe * (qM * 2 ^ qE)
          = ((p1 : ℤ) - p2) * qM * (2 ^ pe * 2 ^ qE) := by ring
        _ = ((p1 : ℤ) - p2) * qM * (2 ^ (s1 - s2) * 2 ^ s2) := by rw [hp1]
        _ = ((p1 : ℤ) * qM * 2 ^ (s1 - s2) - p2 * qM * 2 ^ (s1 - s2)) * 2 ^ s2 := by ring
        _ = ((absN o.1 : ℤ) * (dm * oDM)) * 2 ^ s2 := by rw [hz]; ring
        _ = (absN o.1 : ℤ) * 2 ^ o.2 * (dm * 2 ^ de * (oDM * 2 ^ oDE)) := by rw [hp2]; ring
    · rw [hng, Bool.cond_true] at h
      have heq : (p2 * qM) <<< (s1 - s2) = (p1 * qM) <<< (s1 - s2) + absN o.1 * (dm * oDM) * 2 ^ 0 :=
        eqAddShl_sound _ _ _ _ h
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_zero, mul_one] at heq
      have hz : ((p2 * qM * 2 ^ (s1 - s2) : ℕ) : ℤ) =
          ((p1 * qM * 2 ^ (s1 - s2) + absN o.1 * (dm * oDM) : ℕ) : ℤ) := by rw [heq]
      simp only [Bool.cond_true]
      push_cast at hz ⊢
      calc ((p1 : ℤ) - p2) * 2 ^ pe * (qM * 2 ^ qE)
          = ((p1 : ℤ) - p2) * qM * (2 ^ pe * 2 ^ qE) := by ring
        _ = ((p1 : ℤ) - p2) * qM * (2 ^ (s1 - s2) * 2 ^ s2) := by rw [hp1]
        _ = ((p1 : ℤ) * qM * 2 ^ (s1 - s2) - p2 * qM * 2 ^ (s1 - s2)) * 2 ^ s2 := by ring
        _ = -((absN o.1 : ℤ) * (dm * oDM)) * 2 ^ s2 := by rw [hz]; ring
        _ = -(absN o.1 : ℤ) * 2 ^ o.2 * (dm * 2 ^ de * (oDM * 2 ^ oDE)) := by rw [hp2]; ring
  · rw [hb, Bool.cond_true] at h
    have hle : s1 ≤ s2 := Nat.ble_eq.mp hb
    have hp1 : (2 : ℤ) ^ s1 = (2 : ℤ) ^ pe * (2 : ℤ) ^ qE := by rw [← pow_add]
    have hp2 : (2 : ℤ) ^ (s2 - s1) * (2 : ℤ) ^ s1 = (2 : ℤ) ^ o.2 * (2 : ℤ) ^ de * (2 : ℤ) ^ oDE := by
      rw [← pow_add, Nat.sub_add_cancel hle, ← pow_add, ← pow_add]
    cases hng : ng o
    · rw [hng, Bool.cond_false] at h
      have heq := eqAddShl_sound _ _ _ _ h
      have hz : ((p1 * qM : ℕ) : ℤ) =
          ((p2 * qM + absN o.1 * (dm * oDM) * 2 ^ (s2 - s1) : ℕ) : ℤ) := by rw [heq]
      simp only [Bool.cond_false]
      push_cast at hz ⊢
      calc ((p1 : ℤ) - p2) * 2 ^ pe * (qM * 2 ^ qE)
          = ((p1 : ℤ) * qM - p2 * qM) * (2 ^ pe * 2 ^ qE) := by ring
        _ = ((p1 : ℤ) * qM - p2 * qM) * 2 ^ s1 := by rw [← hp1]
        _ = ((absN o.1 : ℤ) * (dm * oDM) * 2 ^ (s2 - s1)) * 2 ^ s1 := by rw [hz]; ring
        _ = (absN o.1 : ℤ) * dm * oDM * (2 ^ (s2 - s1) * 2 ^ s1) := by ring
        _ = (absN o.1 : ℤ) * 2 ^ o.2 * (dm * 2 ^ de * (oDM * 2 ^ oDE)) := by rw [hp2]; ring
    · rw [hng, Bool.cond_true] at h
      have heq := eqAddShl_sound _ _ _ _ h
      have hz : ((p2 * qM : ℕ) : ℤ) =
          ((p1 * qM + absN o.1 * (dm * oDM) * 2 ^ (s2 - s1) : ℕ) : ℤ) := by rw [heq]
      simp only [Bool.cond_true]
      push_cast at hz ⊢
      calc ((p1 : ℤ) - p2) * 2 ^ pe * (qM * 2 ^ qE)
          = ((p1 : ℤ) * qM - p2 * qM) * (2 ^ pe * 2 ^ qE) := by ring
        _ = ((p1 : ℤ) * qM - p2 * qM) * 2 ^ s1 := by rw [← hp1]
        _ = -((absN o.1 : ℤ) * (dm * oDM) * 2 ^ (s2 - s1)) * 2 ^ s1 := by rw [hz]; ring
        _ = -(absN o.1 : ℤ) * dm * oDM * (2 ^ (s2 - s1) * 2 ^ s1) := by ring
        _ = -(absN o.1 : ℤ) * 2 ^ o.2 * (dm * 2 ^ de * (oDM * 2 ^ oDE)) := by rw [hp2]; ring
def toSparse : List (ℤ × ℕ) → ℕ → List (ℕ × (ℤ × ℕ))
  | [], _ => []
  | c :: cs, k => cond (isZ c.1) (toSparse cs (Nat.succ k)) ((k, c) :: toSparse cs (Nat.succ k))
def dotSPN (rt : BT (ℤ × ℕ)) : List (ℕ × (ℤ × ℕ)) → SPN :=
  List.rec (motive := fun _ => SPN) (0, 0, 0)
    (fun kc _ ih => addSPN (mulSPN kc.2 (btGet (0, 0) rt 9 kc.1)) ih)
theorem dotSPN_toSparse (r : List (ℤ × ℕ)) (hr : r.length ≤ 2 ^ 9) :
    ∀ (v : List (ℤ × ℕ)) (k : ℕ), k + v.length ≤ 2 ^ 9 →
      spnVal (dotSPN (mkBT 9 (0, 0) r) (toSparse v k)) =
        ∑ z ∈ Finset.range v.length, eI (v.getD z (0, 0)) * eI (r.getD (k + z) (0, 0))
  | [], _, _ => by simp [toSparse, dotSPN, spnVal]
  | c :: v, k, hlen => by
    have ih := dotSPN_toSparse r hr v (k + 1) (by simp only [List.length_cons] at hlen; omega)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have hidx : ∀ z ∈ Finset.range v.length, k + (z + 1) = k + 1 + z := fun z _ => by omega
    have hsum : ∑ z ∈ Finset.range v.length, eI (v.getD z (0, 0)) * eI (r.getD (k + (z + 1)) (0, 0)) =
        ∑ z ∈ Finset.range v.length, eI (v.getD z (0, 0)) * eI (r.getD (k + 1 + z) (0, 0)) :=
      Finset.sum_congr rfl fun z hz => by rw [hidx z hz]
    rw [hsum, ← ih]
    simp only [toSparse]
    cases hc : isZ c.1
    · simp only [Bool.cond_false]
      show spnVal (addSPN (mulSPN c (btGet (0, 0) (mkBT 9 (0, 0) r) 9 k))
        (dotSPN (mkBT 9 (0, 0) r) (toSparse v (k + 1)))) = _
      rw [spnVal_addSPN, spnVal_mulSPN, btGet_mkBT_getD (0, 0) 9 r hr k (by simp only [List.length_cons] at hlen; omega)]
      ring
    · simp only [Bool.cond_true]
      show spnVal (dotSPN (mkBT 9 (0, 0) r) (toSparse v (k + 1))) = _
      rw [eI_eq c, (isZ_iff _).mp hc]; ring
abbrev SCV := List (ℕ × (ℤ × ℕ)) × ℕ × ℕ
def rowOKFast (qM qE oDM oDE ddaM ddaE : ℕ) (rt : BT (ℤ × ℕ)) : List (ℤ × ℕ) → List SCV → Bool :=
  List.rec (motive := fun _ => List SCV → Bool)
    (fun cv => List.casesOn (motive := fun _ => Bool) cv true (fun _ _ => false))
    (fun o _ ih cv => List.casesOn (motive := fun _ => Bool) cv true
      (fun v cv' => and (chkES (dotSPN rt v.1) qM qE o (Nat.mul ddaM v.2.1) (Nat.add ddaE v.2.2) oDM oDE) (ih cv')))
theorem rowOKFast_sound (qM qE oDM oDE ddaM ddaE : ℕ) (rt : BT (ℤ × ℕ)) :
    ∀ (orow : List (ℤ × ℕ)) (scv : List SCV), rowOKFast qM qE oDM oDE ddaM ddaE rt orow scv = true →
      ∀ k < scv.length,
        spnVal (dotSPN rt (scv.getD k ([], 0, 0)).1) * ((qM * 2 ^ qE : ℕ) : ℤ) =
          eI (orow.getD k (0, 0)) *
            (((ddaM * 2 ^ ddaE) * (ddN (scv.getD k ([], 0, 0)).2) * (oDM * 2 ^ oDE) : ℕ) : ℤ)
  | [], [] => fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | [], _ :: _ => fun h => by simp [rowOKFast] at h
  | _ :: _, [] => fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | o :: orow, v :: scv => by
    intro h k hk
    change (and (chkES (dotSPN rt v.1) qM qE o (Nat.mul ddaM v.2.1) (Nat.add ddaE v.2.2) oDM oDE)
      (rowOKFast qM qE oDM oDE ddaM ddaE rt orow scv)) = true at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero =>
      have h1 := chkES_sound _ _ _ _ _ _ _ _ h.1
      simp only [List.getD_cons_zero]
      rw [h1, ddN_eq]
      congr 1
      have : (ddaM * v.2.1 * 2 ^ (ddaE + v.2.2) * (oDM * 2 ^ oDE) : ℕ) =
          (ddaM * 2 ^ ddaE) * (v.2.1 * 2 ^ v.2.2) * (oDM * 2 ^ oDE) := by
        rw [pow_add]; ring
      exact_mod_cast this
    | succ k => simpa using rowOKFast_sound qM qE oDM oDE ddaM ddaE rt orow scv h.2 k (by simpa using hk)
def allOSparse (qM qE oDM oDE : ℕ) : List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List SCV → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → List SCV → Bool) (fun _ _ => true)
    (fun orow _ ih rs scv => List.casesOn (motive := fun _ => Bool) rs false (fun r rs' =>
      List.casesOn (motive := fun _ => Bool) scv false
        (fun v scv' => and (rowOKFast qM qE oDM oDE v.2.1 v.2.2 (mkBT 9 (0, 0) r) orow (v :: scv')) (ih rs' scv'))))
def allOFast (QO oD : ℕ) (orows rs : List (List (ℤ × ℕ))) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)) : Bool :=
  let qp := stripV2M QO
  let op := stripV2M oD
  allOSparse qp.1 qp.2 op.1 op.2 orows rs (cv.map fun v => (toSparse v.1 0, v.2))
theorem allOSparse_sound (qM qE oDM oDE : ℕ) :
    ∀ (orows rs : List (List (ℤ × ℕ))) (scv : List SCV), allOSparse qM qE oDM oDE orows rs scv = true →
      ∀ a < orows.length,
        rowOKFast qM qE oDM oDE (scv.getD a ([], 0, 0)).2.1 (scv.getD a ([], 0, 0)).2.2
          (mkBT 9 (0, 0) (rs.getD a [])) (orows.getD a []) (scv.drop a) = true
  | [], _, _ => fun _ a ha => absurd ha (Nat.not_lt_zero _)
  | _ :: _, [], _ => fun h => by simp [allOSparse] at h
  | _ :: _, _ :: _, [] => fun h => by simp [allOSparse] at h
  | orow :: orows, r :: rs, v :: scv => by
    intro h a ha
    change (and (rowOKFast qM qE oDM oDE v.2.1 v.2.2 (mkBT 9 (0, 0) r) orow (v :: scv))
      (allOSparse qM qE oDM oDE orows rs scv)) = true at h
    rw [Bool.and_eq_true] at h
    cases a with
    | zero => exact h.1
    | succ a => simpa using allOSparse_sound qM qE oDM oDE orows rs scv h.2 a (by simpa using ha)
theorem allOFast_slice (QO oD k m : ℕ) (orows rs : List (List (ℤ × ℕ))) (cv : List (List (ℤ × ℕ) × ℕ × ℕ))
    (h : allOFast QO oD ((orows.drop k).take m) (rs.drop k) (cv.drop k) = true)
    (a b : ℕ) (hk : k ≤ a) (hm : a < k + m) (ha : a < orows.length) (hab : a ≤ b) (hb : b < cv.length)
    (hrm : (rs.getD a []).length ≤ 2 ^ 9) (hvm : (cv.getD b cv0).1.length ≤ 2 ^ 9) :
    (∑ z ∈ Finset.range (cv.getD b cv0).1.length,
        eI ((cv.getD b cv0).1.getD z (0, 0)) * eI ((rs.getD a []).getD z (0, 0))) * QO =
      eI ((orows.getD a []).getD (b - a) (0, 0)) *
        ((ddN (cv.getD a cv0).2 * ddN (cv.getD b cv0).2 * oD : ℕ) : ℤ) := by
  unfold allOFast at h
  set scv := (cv.drop k).map fun v => (toSparse v.1 0, v.2)
  have hrow := allOSparse_sound _ _ _ _ _ _ _ h (a - k) (by simp; omega)
  rw [getD_take _ _ _ _ (by omega), getD_drop, getD_drop, show k + (a - k) = a by omega] at hrow
  have hscv_get : ∀ i < (cv.drop k).length,
      scv.getD i ([], 0, 0) = (toSparse ((cv.drop k).getD i cv0).1 0, ((cv.drop k).getD i cv0).2) := by
    intro i hi
    show ((cv.drop k).map fun v => (toSparse v.1 0, v.2)).getD i ([], 0, 0) = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  have ha_dk : a - k < (cv.drop k).length := by rw [List.length_drop]; omega
  have hb_dk : b - k < (cv.drop k).length := by rw [List.length_drop]; omega
  have hscv_a := hscv_get (a - k) ha_dk
  rw [getD_drop, show k + (a - k) = a by omega] at hscv_a
  have hent := rowOKFast_sound _ _ _ _ _ _ _ _ _ hrow (b - a) (by rw [List.length_drop]; simp [scv]; omega)
  rw [getD_drop, show a - k + (b - a) = b - k by omega] at hent
  have hscv_b := hscv_get (b - k) hb_dk
  rw [getD_drop, show k + (b - k) = b by omega] at hscv_b
  rw [hscv_a, hscv_b] at hent
  have hdot := dotSPN_toSparse (rs.getD a []) hrm (cv.getD b cv0).1 0 (by simpa using hvm)
  simp only [Nat.zero_add] at hdot
  rw [hdot, stripV2M_eq QO, stripV2M_eq oD] at hent
  simpa [ddN_eq] using hent
def nInBFast (tabBT : BT NE) (nt : ℕ) (A : List ℕ) : List (ℤ × List ℕ) → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun t _ ih hs => List.casesOn (motive := fun _ => Bool) hs false
      (fun k hs' =>
        let e := btGet ([], [], (0, 0)) tabBT 11 k
        and (and (Nat.blt k nt) (and (leq e.1 A) (leq e.2.1 t.2))) (ih hs')))
def nInSFast (tabBT : BT NE) (c : ℤ) : List (ℤ × List ℕ) → List ℕ → SPN :=
  List.rec (motive := fun _ => List ℕ → SPN) (fun _ => (0, 0, 0))
    (fun t _ ih hs => List.casesOn (motive := fun _ => SPN) hs (0, 0, 0)
      (fun k hs' =>
        let e := btGet ([], [], (0, 0)) tabBT 11 k
        addSPN (mulSPN (Int.mul c t.1, 0) e.2.2) (ih hs')))
def nOutBFast (tabBT : BT NE) (nt : ℕ) (l' : List (ℤ × List ℕ)) : List (ℤ × List ℕ) → List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun _ => true)
    (fun s _ ih hs => List.casesOn (motive := fun _ => Bool) hs false
      (fun hrow hs' => and (nInBFast tabBT nt s.2 l' hrow) (ih hs')))
def nOutSFast (tabBT : BT NE) (l' : List (ℤ × List ℕ)) : List (ℤ × List ℕ) → List (List ℕ) → SPN :=
  List.rec (motive := fun _ => List (List ℕ) → SPN) (fun _ => (0, 0, 0))
    (fun s _ ih hs => List.casesOn (motive := fun _ => SPN) hs (0, 0, 0)
      (fun hrow hs' => addSPN (nInSFast tabBT s.1 l' hrow) (ih hs')))
def chkN1Fast (tabBT : BT NE) (nt nD : ℕ) (nm : NormE) (hs : List (List ℕ)) : Bool :=
  cond (Nat.beq nm.kind 2)
    (let fs := fsOf nm.code
     let l := srtT (expK fs)
     and (Nat.beq (dgT 257 nm.code 27) 0)
       (and (nOutBFast tabBT nt l l hs)
         (chkES (nOutSFast tabBT l l hs) nm.qn 0 (nm.pn, 0) 1 (Nat.mul 2 (Nat.mul EF fs.length)) nD 0)))
    true
def chkNFast (tab : List NE) (nt nD : ℕ) (nms : List NormE) (hss : List (List (List ℕ))) : Bool :=
  let tabBT := mkBT 11 ([], [], (0, 0)) tab
  and (Nat.ble tab.length (Nat.shiftLeft 1 11))
    ((List.rec (motive := fun _ => List (List (List ℕ)) → Bool) (fun _ => true)
      (fun nm _ ih hss => List.casesOn (motive := fun _ => Bool) hss false
        (fun hs hss' => and (chkN1Fast tabBT nt nD nm hs) (ih hss'))) nms) hss)
theorem nInBFast_eq (tab : List NE) (ht : tab.length ≤ 2 ^ 11) (nt : ℕ) (hnt : nt ≤ tab.length) (A : List ℕ) :
    ∀ (l' : List (ℤ × List ℕ)) (hs : List ℕ),
      nInBFast (mkBT 11 ([], [], (0, 0)) tab) nt A l' hs = nInB tab nt A l' hs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: l', k :: hs => by
    show (and (and (Nat.blt k nt) (and (leq (btGet _ (mkBT 11 _ tab) 11 k).1 A)
        (leq (btGet _ (mkBT 11 _ tab) 11 k).2.1 t.2))) (nInBFast _ nt A l' hs)) =
      (and (and (Nat.blt k nt) (and (leq (lgetN tab k).1 A) (leq (lgetN tab k).2.1 t.2))) (nInB tab nt A l' hs))
    rw [nInBFast_eq tab ht nt hnt A l' hs]
    cases hlt : Nat.blt k nt
    · simp
    · have hk : k < nt := Nat.blt_eq.mp hlt
      rw [btGet_mkBT_getD _ 11 tab ht k (by omega), lgetN_eq]
theorem nOutBFast_eq (tab : List NE) (ht : tab.length ≤ 2 ^ 11) (nt : ℕ) (hnt : nt ≤ tab.length)
    (l' : List (ℤ × List ℕ)) : ∀ (l : List (ℤ × List ℕ)) (hs : List (List ℕ)),
      nOutBFast (mkBT 11 ([], [], (0, 0)) tab) nt l' l hs = nOutB tab nt l' l hs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: l, hrow :: hs => by
    show (and (nInBFast _ nt s.2 l' hrow) (nOutBFast _ nt l' l hs)) =
      (and (nInB tab nt s.2 l' hrow) (nOutB tab nt l' l hs))
    rw [nInBFast_eq tab ht nt hnt s.2 l' hrow, nOutBFast_eq tab ht nt hnt l' l hs]
theorem nInSFast_eq (tab : List NE) (ht : tab.length ≤ 2 ^ 11) (nt : ℕ) (hnt : nt ≤ tab.length) (A : List ℕ) (c : ℤ) :
    ∀ (l' : List (ℤ × List ℕ)) (hs : List ℕ), nInB tab nt A l' hs = true →
      spnVal (nInSFast (mkBT 11 ([], [], (0, 0)) tab) c l' hs) = nInS tab c l' hs
  | [], _, _ => by simp [nInSFast, nInS, spnVal]
  | _ :: _, [], h => by simp [nInB] at h
  | t :: l', k :: hs, h => by
    change (and (and (Nat.blt k nt) (and (leq (lgetN tab k).1 A) (leq (lgetN tab k).2.1 t.2)))
      (nInB tab nt A l' hs)) = true at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have hk : k < nt := h.1.1
    show spnVal (addSPN (mulSPN (Int.mul c t.1, 0) (btGet _ (mkBT 11 _ tab) 11 k).2.2)
      (nInSFast _ c l' hs)) = Int.add (Int.mul (Int.mul c t.1) (eI (lgetN tab k).2.2)) (nInS tab c l' hs)
    rw [spnVal_addSPN, spnVal_mulSPN, nInSFast_eq tab ht nt hnt A c l' hs h.2,
      btGet_mkBT_getD _ 11 tab ht k (by omega), lgetN_eq, eI_eq]
    simp [Int.add_def, Int.mul_def]
theorem nOutSFast_eq (tab : List NE) (ht : tab.length ≤ 2 ^ 11) (nt : ℕ) (hnt : nt ≤ tab.length)
    (l' : List (ℤ × List ℕ)) : ∀ (l : List (ℤ × List ℕ)) (hs : List (List ℕ)), nOutB tab nt l' l hs = true →
      spnVal (nOutSFast (mkBT 11 ([], [], (0, 0)) tab) l' l hs) = nOutS tab l' l hs
  | [], _, _ => by simp [nOutSFast, nOutS, spnVal]
  | _ :: _, [], h => by simp [nOutB] at h
  | s :: l, hrow :: hs, h => by
    change (and (nInB tab nt s.2 l' hrow) (nOutB tab nt l' l hs)) = true at h
    rw [Bool.and_eq_true] at h
    show spnVal (addSPN (nInSFast _ s.1 l' hrow) (nOutSFast _ l' l hs)) =
      Int.add (nInS tab s.1 l' hrow) (nOutS tab l' l hs)
    rw [spnVal_addSPN, nInSFast_eq tab ht nt hnt s.2 s.1 l' hrow h.1,
      nOutSFast_eq tab ht nt hnt l' l hs h.2]; rfl
theorem chkN1Fast_sound (tab : List NE) (ht : tab.length ≤ 2 ^ 11) (nt : ℕ) (hnt : nt ≤ tab.length)
    (nD : ℕ) (nm : NormE) (hs : List (List ℕ)) (h : chkN1Fast (mkBT 11 ([], [], (0, 0)) tab) nt nD nm hs = true) :
    chkN1 tab nt nD nm hs = true := by
  unfold chkN1Fast at h
  unfold chkN1
  cases hk : Nat.beq nm.kind 2
  · simp [hk]
  · simp only [hk, cond_true, Bool.and_eq_true] at h ⊢
    obtain ⟨h27, hB, hE⟩ := h
    rw [nOutBFast_eq tab ht nt hnt] at hB
    refine ⟨h27, hB, ?_⟩
    rw [ieq_iff]
    have hEs := chkES_sound _ _ _ _ _ _ _ _ hE
    rw [nOutSFast_eq tab ht nt hnt _ _ hs hB, eI_eq] at hEs
    simpa [Int.mul_def, Nat.mul_eq] using hEs
theorem chkNFast_sound (tab : List NE) (nt : ℕ) (hnt : nt ≤ tab.length) (nD : ℕ)
    (nms : List NormE) (hss : List (List (List ℕ))) (h : chkNFast tab nt nD nms hss = true) :
    chkN tab nt nD nms hss = true := by
  unfold chkNFast at h
  rw [Bool.and_eq_true] at h
  have ht : tab.length ≤ 2 ^ 11 := by
    have := Nat.ble_eq.mp h.1
    have hsh : Nat.shiftLeft 1 11 = 2 ^ 11 := by change 1 <<< 11 = 2 ^ 11; rw [Nat.shiftLeft_eq, one_mul]
    rwa [hsh] at this
  have h2 := h.2
  clear h
  induction nms generalizing hss with
  | nil => rfl
  | cons nm nms ih =>
    cases hss with
    | nil => cases h2
    | cons hs hss =>
      change (and (chkN1Fast _ nt nD nm hs) _) = true at h2
      rw [Bool.and_eq_true] at h2
      change (and (chkN1 tab nt nD nm hs) (chkN tab nt nD nms hss)) = true
      rw [Bool.and_eq_true]
      exact ⟨chkN1Fast_sound tab ht nt hnt nD nm hs h2.1, ih hss h2.2⟩
def wlt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => cond (Nat.beq a b) (wlt l m) (Nat.blt a b)
def mergeT (xs : List (ℤ × List ℕ)) : List (ℤ × List ℕ) → List (ℤ × List ℕ) :=
  List.rec (motive := fun _ => List (ℤ × List ℕ) → List (ℤ × List ℕ)) (fun ys => ys)
    (fun x xs' ih ys => List.rec (motive := fun _ => List (ℤ × List ℕ)) (x :: xs')
      (fun y ys' ih2 => cond (leq x.2 y.2)
        ((Int.add x.1 y.1, x.2) :: ih ys')
        (cond (wlt x.2 y.2) (x :: ih (y :: ys')) (y :: ih2))) ys) xs
theorem wsum_mergeT (w : List ℕ) : ∀ (xs ys : List (ℤ × List ℕ)),
    wsum w (mergeT xs ys) = wsum w xs + wsum w ys
  | [], ys => by simp [mergeT, wsum]
  | x :: xs, [] => by simp [mergeT, wsum]
  | x :: xs, y :: ys => by
    show wsum w (cond (leq x.2 y.2) ((Int.add x.1 y.1, x.2) :: mergeT xs ys)
      (cond (wlt x.2 y.2) (x :: mergeT xs (y :: ys)) (y :: mergeT (x :: xs) ys))) = _
    cases hEq : leq x.2 y.2
    · simp only [cond_false]
      cases hLt : wlt x.2 y.2
      · simp only [cond_false]
        have ih := wsum_mergeT w (x :: xs) ys
        show cond (leq y.2 w) (Int.add y.1 (wsum w (mergeT (x :: xs) ys))) (wsum w (mergeT (x :: xs) ys)) = _
        rw [ih]
        show cond (leq y.2 w) _ _ = wsum w (x :: xs) + cond (leq y.2 w) (Int.add y.1 (wsum w ys)) (wsum w ys)
        cases leq y.2 w
        · simp
        · simp [Int.add_def]; ring
      · simp only [cond_true]
        have ih := wsum_mergeT w xs (y :: ys)
        show cond (leq x.2 w) (Int.add x.1 (wsum w (mergeT xs (y :: ys)))) (wsum w (mergeT xs (y :: ys))) = _
        rw [ih]
        show cond (leq x.2 w) _ _ = cond (leq x.2 w) (Int.add x.1 (wsum w xs)) (wsum w xs) + wsum w (y :: ys)
        cases leq x.2 w
        · simp
        · simp [Int.add_def]; ring
    · simp only [cond_true]
      have hxy : x.2 = y.2 := (leq_iff _ _).mp hEq
      have ih := wsum_mergeT w xs ys
      show cond (leq x.2 w) (Int.add (Int.add x.1 y.1) (wsum w (mergeT xs ys))) (wsum w (mergeT xs ys)) =
        cond (leq x.2 w) (Int.add x.1 (wsum w xs)) (wsum w xs) +
        cond (leq y.2 w) (Int.add y.1 (wsum w ys)) (wsum w ys)
      rw [← hxy, ih]
      cases leq x.2 w <;> simp [Int.add_def] <;> ring
theorem mem_mergeT_words {P : List ℕ → Prop} : ∀ (xs ys : List (ℤ × List ℕ)),
    (∀ t ∈ mergeT xs ys, P t.2) → (∀ t ∈ xs, P t.2) ∧ (∀ t ∈ ys, P t.2)
  | [], ys, h => ⟨fun _ hm => absurd hm (by simp), h⟩
  | x :: xs, [], h => ⟨h, fun _ hm => absurd hm (by simp)⟩
  | x :: xs, y :: ys, h => by
    have h' : ∀ t ∈ cond (leq x.2 y.2) ((Int.add x.1 y.1, x.2) :: mergeT xs ys)
        (cond (wlt x.2 y.2) (x :: mergeT xs (y :: ys)) (y :: mergeT (x :: xs) ys)), P t.2 := h
    cases hEq : leq x.2 y.2
    · rw [hEq, cond_false] at h'
      cases hLt : wlt x.2 y.2
      · rw [hLt, cond_false] at h'
        have hy : P y.2 := h' y List.mem_cons_self
        obtain ⟨h1, h2⟩ := mem_mergeT_words (x :: xs) ys (fun t ht => h' t (List.mem_cons_of_mem _ ht))
        exact ⟨h1, fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ hy) (h2 t)⟩
      · rw [hLt, cond_true] at h'
        have hx : P x.2 := h' x List.mem_cons_self
        obtain ⟨h1, h2⟩ := mem_mergeT_words xs (y :: ys) (fun t ht => h' t (List.mem_cons_of_mem _ ht))
        exact ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ hx) (h1 t), h2⟩
    · rw [hEq, cond_true] at h'
      have hxy : x.2 = y.2 := (leq_iff _ _).mp hEq
      have hx : P x.2 := h' (Int.add x.1 y.1, x.2) List.mem_cons_self
      obtain ⟨h1, h2⟩ := mem_mergeT_words xs ys (fun t ht => h' t (List.mem_cons_of_mem _ ht))
      exact ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ hx) (h1 t),
        fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ (hxy ▸ hx)) (h2 t)⟩
def mergePairsT (ls : List (List (ℤ × List ℕ))) : List (List (ℤ × List ℕ)) :=
  (List.rec (motive := fun _ => Option (List (ℤ × List ℕ)) → List (List (ℤ × List ℕ)))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeT a l :: ih none) o) ls) none
def flatT (ls : List (List (ℤ × List ℕ))) : List (ℤ × List ℕ) :=
  List.rec (motive := fun _ => List (ℤ × List ℕ)) [] (fun l _ ih => l ++ ih) ls
def aggT (l : List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  flatT (Nat.rec (motive := fun _ => List (List (ℤ × List ℕ)))
    (l.map fun x => [x]) (fun _ ls => mergePairsT ls) 12)
theorem wsum_append (w : List ℕ) : ∀ (l1 l2 : List (ℤ × List ℕ)), wsum w (l1 ++ l2) = wsum w l1 + wsum w l2
  | [], l2 => by simp [wsum]
  | t :: l1, l2 => by
    show cond (leq t.2 w) (Int.add t.1 (wsum w (l1 ++ l2))) (wsum w (l1 ++ l2)) =
      cond (leq t.2 w) (Int.add t.1 (wsum w l1)) (wsum w l1) + wsum w l2
    rw [wsum_append w l1 l2]
    cases leq t.2 w
    · simp
    · simp [Int.add_def]; ring
theorem flatT_mergePairsT_props (w : List ℕ) (P : List ℕ → Prop) : ∀ (ls : List (List (ℤ × List ℕ))),
    wsum w (flatT (mergePairsT ls)) = wsum w (flatT ls) ∧
    ((∀ t ∈ flatT (mergePairsT ls), P t.2) → ∀ t ∈ flatT ls, P t.2) := by
  suffices ∀ (ls : List (List (ℤ × List ℕ))) (o : Option (List (ℤ × List ℕ))),
      wsum w (flatT ((List.rec (motive := fun _ => Option (List (ℤ × List ℕ)) → List (List (ℤ × List ℕ)))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeT a l :: ih none) o) ls) o)) =
        (Option.rec 0 (fun a => wsum w a) o) + wsum w (flatT ls) ∧
      ((∀ t ∈ flatT ((List.rec (motive := fun _ => Option (List (ℤ × List ℕ)) → List (List (ℤ × List ℕ)))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeT a l :: ih none) o) ls) o), P t.2) →
        (Option.rec True (fun a => ∀ t ∈ a, P t.2) o) ∧ (∀ t ∈ flatT ls, P t.2)) by
    intro ls
    obtain ⟨h1, h2⟩ := this ls none
    exact ⟨by simpa [mergePairsT] using h1, fun h => (h2 h).2⟩
  intro ls
  induction ls with
  | nil =>
    intro o; cases o with
    | none => exact ⟨by simp [flatT, wsum], fun _ => ⟨trivial, fun _ hm => absurd hm (by simp [flatT])⟩⟩
    | some a => exact ⟨by simp [flatT, wsum], fun h => ⟨by simpa [flatT] using h, fun _ hm => absurd hm (by simp [flatT])⟩⟩
  | cons l ls ih =>
    intro o; cases o with
    | none =>
      obtain ⟨h1, h2⟩ := ih (some l)
      refine ⟨by simpa [flatT, wsum_append] using h1, fun h => ⟨trivial, ?_⟩⟩
      obtain ⟨hl, hls⟩ := h2 h
      intro t ht
      rcases List.mem_append.mp ht with htl | htls
      · exact hl t htl
      · exact hls t htls
    | some a =>
      obtain ⟨h1, h2⟩ := ih none
      refine ⟨?_, ?_⟩
      · show wsum w (mergeT a l ++ flatT ((List.rec (motive := fun _ => Option (List (ℤ × List ℕ)) → List (List (ℤ × List ℕ)))
            (fun o => Option.rec [] (fun a => [a]) o)
            (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeT a l :: ih none) o) ls) none)) =
          wsum w a + wsum w (l ++ flatT ls)
        rw [wsum_append, wsum_mergeT, h1, wsum_append]
        simp; ring
      · intro h
        have hm : ∀ t ∈ mergeT a l, P t.2 := fun t ht => h t (List.mem_append_left _ ht)
        have hr : ∀ t ∈ flatT ((List.rec (motive := fun _ => Option (List (ℤ × List ℕ)) → List (List (ℤ × List ℕ)))
            (fun o => Option.rec [] (fun a => [a]) o)
            (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeT a l :: ih none) o) ls) none), P t.2 :=
          fun t ht => h t (List.mem_append_right _ ht)
        obtain ⟨ha, hl⟩ := mem_mergeT_words a l hm
        obtain ⟨-, hls⟩ := h2 hr
        exact ⟨ha, fun t ht => (List.mem_append.mp ht).elim (hl t) (hls t)⟩
theorem aggT_props (w : List ℕ) (P : List ℕ → Prop) (l : List (ℤ × List ℕ)) :
    wsum w (aggT l) = wsum w l ∧ ((∀ t ∈ aggT l, P t.2) → ∀ t ∈ l, P t.2) := by
  have hiter : ∀ (k : ℕ) (ls : List (List (ℤ × List ℕ))),
      wsum w (flatT (Nat.rec (motive := fun _ => List (List (ℤ × List ℕ))) ls (fun _ xs => mergePairsT xs) k)) =
        wsum w (flatT ls) ∧
      ((∀ t ∈ flatT (Nat.rec (motive := fun _ => List (List (ℤ × List ℕ))) ls (fun _ xs => mergePairsT xs) k), P t.2) →
        ∀ t ∈ flatT ls, P t.2) := by
    intro k
    induction k with
    | zero => intro ls; exact ⟨rfl, id⟩
    | succ k ih =>
      intro ls
      obtain ⟨h1, h2⟩ := flatT_mergePairsT_props w P (Nat.rec (motive := fun _ => List (List (ℤ × List ℕ))) ls (fun _ xs => mergePairsT xs) k)
      obtain ⟨h3, h4⟩ := ih ls
      exact ⟨h1.trans h3, fun h => h4 (h2 h)⟩
  have hflat : flatT (l.map fun x => [x]) = l := by
    induction l with
    | nil => rfl
    | cons x l ih => show [x] ++ flatT (l.map fun x => [x]) = x :: l; rw [ih]; rfl
  obtain ⟨h1, h2⟩ := hiter 12 (l.map fun x => [x])
  rw [hflat] at h1 h2
  exact ⟨h1, h2⟩
def chkAFast (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ) (sig : ℤ × ℕ) (rw : List (List ℕ)) :
    List Coord → List (List (ℤ × ℕ) × ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ) × ℕ × ℕ) → Bool)
    (fun cv => List.casesOn (motive := fun _ => Bool) cv true (fun _ _ => false))
    (fun x _ ih cv => List.casesOn (motive := fun _ => Bool) cv false (fun v cv' =>
      let l := aggT (coordT cs qs G x.code)
      and (and (or (Nat.beq x.code QC) (Nat.beq (dgT 257 x.code 27) 0))
        (and (allMem rw l)
          (and (denseOK l rw v.1) (pairEq (coordD G sig x.code) v.2)))) (ih cv')))
theorem denseOK_congr (l1 l2 : List (ℤ × List ℕ)) (hw : ∀ w, wsum w l1 = wsum w l2) :
    ∀ (rw : List (List ℕ)) (d : List (ℤ × ℕ)), denseOK l1 rw d = denseOK l2 rw d
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | w :: rw, v :: d => by
    show (and (ieq (wsum w l1) (eI v)) (denseOK l1 rw d)) = (and (ieq (wsum w l2) (eI v)) (denseOK l2 rw d))
    rw [hw w, denseOK_congr l1 l2 hw rw d]
theorem chkAFast_sound (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ) (sig : ℤ × ℕ) (rw : List (List ℕ)) :
    ∀ (xs : List Coord) (cv : List (List (ℤ × ℕ) × ℕ × ℕ)), chkAFast cs qs G sig rw xs cv = true →
      chkA cs qs G sig rw xs cv = true
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [chkAFast] at h
  | _ :: _, [] => fun h => by simp [chkAFast] at h
  | x :: xs, v :: cv => by
    intro h
    change (and (and (or (Nat.beq x.code QC) (Nat.beq (dgT 257 x.code 27) 0))
      (and (allMem rw (aggT (coordT cs qs G x.code)))
        (and (denseOK (aggT (coordT cs qs G x.code)) rw v.1) (pairEq (coordD G sig x.code) v.2))))
      (chkAFast cs qs G sig rw xs cv)) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    change (and (and (or (Nat.beq x.code QC) (Nat.beq (dgT 257 x.code 27) 0))
      (and (allMem rw (coordT cs qs G x.code))
        (and (denseOK (coordT cs qs G x.code) rw v.1) (pairEq (coordD G sig x.code) v.2))))
      (chkA cs qs G sig rw xs cv)) = true
    simp only [Bool.and_eq_true]
    have hmem : allMem rw (coordT cs qs G x.code) = true := by
      have hall := allMem_sound rw _ h2
      have horig := (aggT_props [] (· ∈ rw) (coordT cs qs G x.code)).2 hall
      clear h1 h2 h3 h4 h5 hall
      generalize coordT cs qs G x.code = l at horig ⊢
      induction l with
      | nil => rfl
      | cons t l ih =>
        change (and (memW t.2 rw) (allMem rw l)) = true
        rw [Bool.and_eq_true]
        exact ⟨(memW_iff _ _).mpr (horig t List.mem_cons_self),
          ih fun s hs => horig s (List.mem_cons_of_mem _ hs)⟩
    have hdense : denseOK (coordT cs qs G x.code) rw v.1 = true := by
      rw [← denseOK_congr (aggT (coordT cs qs G x.code)) (coordT cs qs G x.code)
        (fun w => (aggT_props w (fun _ => True) _).1) rw v.1]
      exact h3
    exact ⟨⟨h1, hmem, hdense, h4⟩, chkAFast_sound cs qs G sig rw xs cv h5⟩
end Distinct67.MarkedPF.MT
end
end Src_Distinct67_MarkedPF_MomTDefs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

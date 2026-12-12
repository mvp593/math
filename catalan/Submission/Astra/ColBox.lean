/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert.Moved

structure Box (L i : ℤ) (z : ℝ) : Prop where
  pos : 0 < L
  left : -L ≤ i
  right : i+2 ≤ L
  lo : (i:ℝ) ≤ L*z
  hi : (L:ℝ)*z ≤ i+2

theorem box_cover {L : ℕ} (h : 0 < L) {z : ℝ} (hz : |z| ≤ 1) :
    ∃ k ∈ List.range L, Box L (2*(k:ℤ)-L) z := by
  let r := ((L:ℝ)*z+L)/2
  have hp : (0:ℝ) < L := by exact_mod_cast h
  have hr : 0 ≤ r := by unfold r; nlinarith [(abs_le.mp hz).1]
  have hb : r ≤ L := by unfold r; nlinarith [(abs_le.mp hz).2]
  let k := min ⌊r⌋₊ (L-1)
  have hk : k < L := by unfold k; omega
  have hk1 : (k:ℝ) ≤ r := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hr)
  have hk2 : r ≤ (k:ℝ)+1 := by
    unfold k
    rw [Nat.cast_min, ← min_add_add_right]
    refine le_min (Nat.lt_floor_add_one r).le ?_
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; linarith
  refine ⟨k,List.mem_range.mpr hk,by exact_mod_cast h,by omega,by omega,?_,?_⟩ <;>
    push_cast <;> unfold r at hk1 hk2 <;> linarith

theorem int_lower (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a/b : ℤ):ℝ)*b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem int_upper (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ) ≤ ((-(-a/b) : ℤ):ℝ)*b := by
  have := int_lower (-a) hb
  push_cast at this ⊢; linarith

theorem prod_box {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) (s : ℝ) :
    min (s*a) (s*b) ≤ s*t ∧ s*t ≤ max (s*a) (s*b) := by
  rcases le_total 0 s with h|h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha h),
      (mul_le_mul_of_nonneg_left hb h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb h),
      (mul_le_mul_of_nonpos_left ha h).trans (le_max_left _ _)⟩

theorem box_bound {L i a b : ℤ} {z t : ℝ} (h : Box L i z) (ha : (a:ℝ) ≤ t) (hb : t ≤ b) :
    ((least i a b / L:ℤ):ℝ) ≤ z*t ∧ z*t ≤ ((-(-most i a b / L):ℤ):ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast h.pos
  have ht := prod_box h.lo h.hi t
  rw [mul_comm t, mul_comm t, mul_comm t] at ht
  have p := prod_box ha hb (i:ℝ)
  have q := prod_box ha hb ((i:ℝ)+2)
  have hlo : (least i a b:ℝ) ≤ L*z*t := by
    unfold least; push_cast
    exact (min_le_min p.1 q.1).trans ht.1
  have hhi : (L:ℝ)*z*t ≤ most i a b := by
    unfold most; push_cast
    exact ht.2.trans (max_le_max p.2 q.2)
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hlo,int_lower (least i a b) h.pos]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hhi,int_upper (most i a b) h.pos]

theorem horner_bound {L i : ℤ} {z : ℝ} (h : Box L i z) (p : List ℤ) :
    ((horner L i p).1:ℝ) ≤ evalZ p z ∧ evalZ p z ≤ (horner L i p).2 := by
  induction p with
  | nil => simp [horner,evalZ]
  | cons a p ih =>
    have hh := box_bound h ih.1 ih.2
    simp only [horner,evalZ]
    push_cast at hh ⊢; constructor <;> linarith

theorem truncation {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) (p : List ℤ) :
    |evalZ p z - evalZ (p.take n) z| ≤ nrm (p.drop n) := by
  induction p generalizing n with
  | nil => simp [evalZ,nrm]
  | cons a p ih =>
    cases n with
    | zero =>
      have hp := ih 0
      simp [evalZ,nrm] at hp ⊢
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hp
    | succ n =>
      simp only [List.take_succ_cons,List.drop_succ_cons,evalZ,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (ih n)

theorem score_bound {L i : ℤ} {z : ℝ} (h : Box L i z) (hz : |z| ≤ 1) (p : List ℤ) (e : ℤ) :
    evalZ p z + e ≤ score p e L i := by
  unfold score; push_cast
  linarith only [(horner_bound h (p.take 12)).2, (abs_le.mp (truncation hz 12 p)).2]

#print axioms score_bound
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

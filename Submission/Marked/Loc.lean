/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.BP
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_SoundLoc
open Finset
namespace Distinct67.MarkedPF.LB
attribute [local irreducible] PM OV OZ OV96
set_option exponentiation.threshold 2000
abbrev BWS : ℕ := 2 ^ 928
def dW (ws : List ℤ) (i : ℕ) : ℕ := Int.toNat (ws.getD i 0 + 2 ^ 840)
theorem w2loc_eq : Nat.shiftLeft 1 w2loc = BWS := by rw [shiftLeft_one]; rfl
theorem wB_eq : Nat.shiftLeft 1 wB = 2 ^ 840 := by rw [shiftLeft_one]; rfl
theorem dW_cons_zero (v : ℤ) (l : List ℤ) : dW (v :: l) 0 = Int.toNat (v + 2 ^ 840) := rfl
theorem dW_cons_succ (v : ℤ) (l : List ℤ) (i : ℕ) : dW (v :: l) (i + 1) = dW l i := rfl
theorem packS_eq : ∀ ws : List ℤ, packS ws = ∑ i ∈ range ws.length, dW ws i * BWS ^ i
  | [] => rfl
  | v :: l => by
    have e1 : Int.add v (Int.ofNat (Nat.shiftLeft 1 wB)) = v + 2 ^ 840 := by
      rw [wB_eq, Int.ofNat_eq_coe]; push_cast; rfl
    show Nat.add (Int.toNat (Int.add v (Int.ofNat (Nat.shiftLeft 1 wB)))) (Nat.shiftLeft (packS l) w2loc) = _
    rw [e1, shl_eq, packS_eq l, List.length_cons, sum_range_succ']
    simp only [dW_cons_succ, dW_cons_zero, pow_zero, mul_one, Nat.add_eq]
    rw [add_comm, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_assoc]
    rfl
theorem dW_lt {ws : List ℤ} (h : ∀ w ∈ ws, |w| < 2 ^ 840) (i : ℕ) : dW ws i < 2 ^ 841 := by
  unfold dW
  have hb : |ws.getD i 0| < 2 ^ 840 := by
    rcases Nat.lt_or_ge i ws.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]; norm_num
  rw [abs_lt] at hb
  have : (0 : ℤ) ≤ ws.getD i 0 + 2 ^ 840 := by linarith
  have h2 : ((Int.toNat (ws.getD i 0 + 2 ^ 840) : ℕ) : ℤ) < 2 ^ 841 := by
    rw [Int.toNat_of_nonneg this]; linarith
  exact_mod_cast h2
theorem dW_cast {ws : List ℤ} (h : ∀ w ∈ ws, |w| < 2 ^ 840) (i : ℕ) : (dW ws i : ℤ) = ws.getD i 0 + 2 ^ 840 := by
  unfold dW
  have hb : |ws.getD i 0| < 2 ^ 840 := by
    rcases Nat.lt_or_ge i ws.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]; norm_num
  rw [abs_lt] at hb
  exact Int.toNat_of_nonneg (by linarith)
def accL (ps : List (ℕ × List ℤ)) : Acc :=
  ⟨(ps.map fun x => x.1 * packS x.2).sum, (ps.map Prod.fst).sum, (ps.map fun x => packS x.2).sum, ps.length⟩
theorem accL_cons (x : ℕ × List ℤ) (ps : List (ℕ × List ℤ)) :
    accL (x :: ps) = Acc.add ⟨Nat.mul x.1 (packS x.2), x.1, packS x.2, 1⟩ (accL ps) := by
  simp only [accL, Acc.add, List.map_cons, List.sum_cons, List.length_cons, Nat.add_eq, Nat.mul_eq]
  rw [Nat.add_comm ps.length 1]
theorem accL_nil : accL [] = ⟨0, 0, 0, 0⟩ := rfl
theorem accL_append (ps qs : List (ℕ × List ℤ)) : accL (ps ++ qs) = Acc.add (accL ps) (accL qs) := by
  simp only [accL, Acc.add, List.map_append, List.sum_append, List.length_append, Nat.add_eq]
theorem list_sum_range_comm {α : Type*} (ps : List α) (m : ℕ) (g : α → ℕ → ℕ) :
    (ps.map fun x => ∑ i ∈ range m, g x i).sum = ∑ i ∈ range m, (ps.map fun x => g x i).sum := by
  induction ps with
  | nil => simp
  | cons x ps ih => simp only [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]
def TermsOK (m : ℕ) (ps : List (ℕ × List ℤ)) : Prop :=
  ps.length ≤ 400 ∧ ∀ x ∈ ps, x.1 < 2 ^ 77 ∧ x.2.length = m ∧ ∀ w ∈ x.2, |w| < 2 ^ 840
theorem list_sum_le_len {α : Type*} (ps : List α) (g : α → ℕ) (M : ℕ) (h : ∀ x ∈ ps, g x ≤ M) :
    (ps.map g).sum ≤ ps.length * M := by
  have := List.sum_le_card_nsmul (ps.map g) M (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx)
  simpa using this
theorem dg_of_eq {x m i : ℕ} (c : ℕ → ℕ) (hi : i < m) (hc : ∀ j < m, c j < BWS)
    (hx : x = ∑ j ∈ range m, c j * BWS ^ j) : dg BWS x i = c i := by
  rw [hx]; exact dg_sum (B := BWS) (Nat.two_pow_pos 928) c m i hi hc
theorem acc_digits {m : ℕ} {ps : List (ℕ × List ℤ)} (h : TermsOK m ps) {i : ℕ} (hi : i < m) :
    dg BWS (accL ps).a i = (ps.map fun x => x.1 * dW x.2 i).sum ∧
      dg BWS (accL ps).p i = (ps.map fun x => dW x.2 i).sum := by
  obtain ⟨hl, hx⟩ := h
  have ea : (accL ps).a = ∑ j ∈ range m, (ps.map fun x => x.1 * dW x.2 j).sum * BWS ^ j := by
    show (ps.map fun x => x.1 * packS x.2).sum = _
    have : ∀ x ∈ ps, x.1 * packS x.2 = ∑ j ∈ range m, x.1 * dW x.2 j * BWS ^ j := by
      intro x hx'
      rw [packS_eq, (hx x hx').2.1, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [List.map_congr_left this, list_sum_range_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
  have ep : (accL ps).p = ∑ j ∈ range m, (ps.map fun x => dW x.2 j).sum * BWS ^ j := by
    show (ps.map fun x => packS x.2).sum = _
    have : ∀ x ∈ ps, packS x.2 = ∑ j ∈ range m, dW x.2 j * BWS ^ j := by
      intro x hx'
      rw [packS_eq, (hx x hx').2.1]
    rw [List.map_congr_left this, list_sum_range_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
  have hba : ∀ j < m, (ps.map fun x => x.1 * dW x.2 j).sum < BWS := by
    intro j _
    refine lt_of_le_of_lt (list_sum_le_len ps _ (2 ^ 77 * 2 ^ 841) fun x hx' => ?_) ?_
    · exact Nat.mul_le_mul (hx x hx').1.le (dW_lt (hx x hx').2.2 j).le
    · calc ps.length * (2 ^ 77 * 2 ^ 841) ≤ 400 * (2 ^ 77 * 2 ^ 841) := Nat.mul_le_mul_right _ hl
        _ < BWS := by norm_num
  have hbp : ∀ j < m, (ps.map fun x => dW x.2 j).sum < BWS := by
    intro j _
    refine lt_of_le_of_lt (list_sum_le_len ps _ (2 ^ 841) fun x hx' => (dW_lt (hx x hx').2.2 j).le) ?_
    calc ps.length * 2 ^ 841 ≤ 400 * 2 ^ 841 := Nat.mul_le_mul_right _ hl
      _ < BWS := by norm_num
  exact ⟨dg_of_eq _ hi hba ea, dg_of_eq _ hi hbp ep⟩
def vAt (acc : Acc) (a p : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc)) (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
    (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))
def SVal (ps : List (ℕ × List ℤ)) (i : ℕ) : ℤ := (ps.map fun x => ((x.1 : ℤ) - OZ) * x.2.getD i 0).sum
theorem SVal_abs {ps : List (ℕ × List ℤ)} {m : ℕ} (h : TermsOK m ps) (i : ℕ) : |SVal ps i| ≤ 2 ^ 926 := by
  obtain ⟨hl, hx⟩ := h
  unfold SVal
  have hb : ∀ x ∈ ps, |((x.1 : ℤ) - OZ) * x.2.getD i 0| ≤ 2 ^ 77 * 2 ^ 840 := by
    intro x hx'
    obtain ⟨h1, -, h3⟩ := hx x hx'
    rw [abs_mul]
    have hw : |x.2.getD i 0| ≤ 2 ^ 840 := by
      rcases Nat.lt_or_ge i x.2.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]; exact (h3 _ (List.getElem_mem hi)).le
      · rw [List.getD_eq_default _ _ hi]; norm_num
    have ht : |((x.1 : ℤ) - OZ)| ≤ 2 ^ 77 := by
      rw [OZ_eq, abs_le]; push_cast
      have : (x.1 : ℤ) < 2 ^ 77 := by exact_mod_cast h1
      constructor <;> linarith [(Nat.cast_nonneg x.1 : (0 : ℤ) ≤ x.1)]
    exact mul_le_mul ht hw (abs_nonneg _) (by norm_num)
  have key : ∀ (l : List (ℕ × List ℤ)), (∀ x ∈ l, |((x.1 : ℤ) - OZ) * x.2.getD i 0| ≤ 2 ^ 77 * 2 ^ 840) →
      |(l.map fun x => ((x.1 : ℤ) - OZ) * x.2.getD i 0).sum| ≤ l.length * (2 ^ 77 * 2 ^ 840) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro hl'
      rw [List.map_cons, List.sum_cons, List.length_cons]
      refine (abs_add_le _ _).trans ?_
      have h1 := hl' y List.mem_cons_self
      have h2 := ih fun x hx' => hl' x (List.mem_cons_of_mem _ hx')
      push_cast; linarith
  refine (key ps hb).trans ?_
  have : (ps.length : ℤ) ≤ 400 := by exact_mod_cast hl
  calc (ps.length : ℤ) * (2 ^ 77 * 2 ^ 840) ≤ 400 * (2 ^ 77 * 2 ^ 840) := by
        exact mul_le_mul_of_nonneg_right this (by norm_num)
    _ ≤ 2 ^ 926 := by norm_num
theorem OV_pow1200 : OV = 2 ^ 1200 := by unfold OV; rw [shiftLeft_one]
theorem vAt_eq {m : ℕ} {ps : List (ℕ × List ℤ)} (h : TermsOK m ps) {i : ℕ} (hi : i < m) :
    ((vAt (accL ps) ((accL ps).a / BWS ^ i) ((accL ps).p / BWS ^ i) : ℕ) : ℤ) = SVal ps i + OV := by
  obtain ⟨da, dp'⟩ := acc_digits h hi
  have ha : Nat.mod ((accL ps).a / BWS ^ i) (Nat.shiftLeft 1 w2loc) = dg BWS (accL ps).a i := by
    rw [w2loc_eq]; rfl
  have hp : Nat.mod ((accL ps).p / BWS ^ i) (Nat.shiftLeft 1 w2loc) = dg BWS (accL ps).p i := by
    rw [w2loc_eq]; rfl
  unfold vAt
  rw [ha, hp, da, dp', wB_eq]
  simp only [Nat.add_eq, Nat.mul_eq]
  have hx := h.2
  have key : (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * (accL ps).c + OV) : ℕ) : ℤ) -
      ((2 ^ 840 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) = SVal ps i + OV := by
    show (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * ps.length + OV) : ℕ) : ℤ) -
      ((2 ^ 840 * (ps.map Prod.fst).sum + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) = SVal ps i + OV
    unfold SVal
    clear da dp' ha hp h
    induction ps with
    | nil => simp
    | cons y l ih =>
      have hy := dW_cast (hx y List.mem_cons_self).2.2 i
      have ih' := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      push_cast at ih' ⊢
      rw [hy]
      linear_combination ih'
  have hS := SVal_abs h i
  rw [abs_le] at hS
  have hpos : (0 : ℤ) ≤ SVal ps i + OV := by rw [OV_pow1200]; push_cast; linarith [hS.1]
  have hle : 2 ^ 840 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum ≤
      (ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * (accL ps).c + OV) := by
    have : (0 : ℤ) ≤ (((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * (accL ps).c + OV) : ℕ) : ℤ) -
        ((2 ^ 840 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum : ℕ) : ℤ) := by rw [key]; exact hpos
    exact_mod_cast sub_nonneg.mp this
  rw [show Nat.sub ((ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * (accL ps).c + OV))
      (2 ^ 840 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum) =
      (ps.map fun x => x.1 * dW x.2 i).sum + (OZ * 2 ^ 840 * (accL ps).c + OV) -
      (2 ^ 840 * (accL ps).s + OZ * (ps.map fun x => dW x.2 i).sum) from rfl, Nat.cast_sub hle, key]
noncomputable def locRec (mk HA HC : ℕ) (acc : Acc) (tail : List Item) (slots : List (ℕ × ℕ)) : ℕ → ℕ → List Item :=
  List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
    (fun g _ ih a p =>
      cond (Nat.beq (vAt acc a p) OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
        ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
          ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots
theorem locItems_eq (mk HA HC : ℕ) (acc : Acc) (slots : List (ℕ × ℕ)) (tail : List Item) :
    locItems mk HA HC acc slots tail = locRec mk HA HC acc tail slots acc.a acc.p := rfl
theorem locRec_cons (mk HA HC : ℕ) (acc : Acc) (tail : List Item) (g : ℕ × ℕ) (sl : List (ℕ × ℕ)) (a p : ℕ) :
    locRec mk HA HC acc tail (g :: sl) a p = cond (Nat.beq (vAt acc a p) OV)
      (locRec mk HA HC acc tail sl (a / BWS) (p / BWS))
      ((pc (g.1 + HA) (g.2 + HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
        locRec mk HA HC acc tail sl (a / BWS) (p / BWS)) := by
  show cond (Nat.beq (vAt acc a p) OV) (locRec mk HA HC acc tail sl (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
      ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk (vAt acc a p)) (Nat.mul (Nat.sub mk 1) OV)) ::
        locRec mk HA HC acc tail sl (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc)) = _
  rw [shr_eq, shr_eq, show (2 : ℕ) ^ w2loc = BWS from rfl]
  rfl
theorem iv_scaled {mk v : ℕ} {S : ℤ} (hmk : 1 ≤ mk) (hv : (v : ℤ) = S + OV) (hb : |(mk : ℤ) * S| ≤ OV) (c : ℕ) :
    iv (c, Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) = mk * S := by
  unfold iv
  dsimp only
  rw [abs_le] at hb
  have h1 : (mk - 1) * OV ≤ mk * v := by
    have : ((mk - 1 : ℕ) : ℤ) * OV ≤ mk * v := by
      rw [hv, Nat.cast_sub hmk]; push_cast; nlinarith
    exact_mod_cast this
  rw [show Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV) = mk * v - (mk - 1) * OV from rfl, Nat.cast_sub h1]
  push_cast
  rw [Nat.cast_sub hmk, hv]; push_cast; ring
theorem locRec_lf {R : Type*} [CommRing R] (f : ℕ → R) {mk HA HC : ℕ} (hmk : 1 ≤ mk) (acc : Acc) (tail : List Item) :
    ∀ (sl : List (ℕ × ℕ)) (a p : ℕ) (S : ℕ → ℤ),
      (∀ i < sl.length, ((vAt acc (a / BWS ^ i) (p / BWS ^ i) : ℕ) : ℤ) = S i + OV) →
      (∀ i < sl.length, |(mk : ℤ) * S i| ≤ OV) →
      lf f (locRec mk HA HC acc tail sl a p) = ∑ i ∈ range sl.length,
          ((((mk : ℤ) * S i : ℤ) : R) * f (pc ((sl.getD i (0, 0)).1 + HA) ((sl.getD i (0, 0)).2 + HC))) + lf f tail ∧
      mass (locRec mk HA HC acc tail sl a p) ≤ ∑ i ∈ range sl.length, ((mk : ℤ) * S i).natAbs + mass tail
  | [], a, p, S, _, _ => by simp [locRec]
  | g :: sl, a, p, S, hv, hb => by
    have ih := locRec_lf f (HA := HA) (HC := HC) hmk acc tail sl (a / BWS) (p / BWS) (fun i => S (i + 1))
      (fun i hi => by
        have := hv (i + 1) (by rw [List.length_cons]; omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']; exact this)
      (fun i hi => hb (i + 1) (by rw [List.length_cons]; omega))
    obtain ⟨ih1, ih2⟩ := ih
    have hv0 := hv 0 (by simp)
    have hb0 := hb 0 (by simp)
    simp only [pow_zero, Nat.div_one] at hv0
    rw [locRec_cons, List.length_cons, sum_range_succ', sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases h0 : vAt acc a p = OV
    · rw [show Nat.beq (vAt acc a p) OV = true from Nat.beq_eq.mpr h0, cond_true]
      have hS : S 0 = 0 := by rw [h0] at hv0; linarith
      rw [hS]
      refine ⟨?_, ?_⟩
      · rw [ih1]; simp
      · simpa using ih2
    · rw [show Nat.beq (vAt acc a p) OV = false from by
        rcases h' : Nat.beq (vAt acc a p) OV with _ | _
        · rfl
        · exact absurd (Nat.beq_eq.mp h') h0, cond_false]
      have hi := iv_scaled (c := pc (g.1 + HA) (g.2 + HC)) hmk hv0 hb0
      refine ⟨?_, ?_⟩
      · rw [lf_cons, ih1, hi]; ring
      · rw [mass_cons, hi]; omega
def FWt (G : ℕ → ℕ → List ℤ) (a : ℕ) : List ℕ := range16.map fun b => packS (G a b)
theorem range16_eq : range16 = List.range 20 := rfl
theorem range16_drop {α : Type*} (F : ℕ → α) {lo : ℕ} (h : lo < 20) :
    (range16.map F).drop lo = F lo :: (range16.map F).drop (lo + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_map, range16_eq, List.length_range]; exact h)]
  congr 1
  rw [List.getElem_map]
  congr 1
  simp [range16_eq]
noncomputable def tzR (n A B : ℕ) : ℕ :=
  zoff (bconst n) (prepRow (bconst n) A []).A (prepRow (bconst n) A []).dsO (prepRow (bconst n) B []).B
    (prepRow (bconst n) B []).dsO
theorem tzR_eq {n A B : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) (h' : rowOK n B = true) :
    (tzR n A B : ℤ) = zint n A B + OZ := by
  rw [tzR, zoff_eq [] [] hn hn2 h h', OZ_eq]; push_cast; ring
theorem prepRows_eq (n : ℕ) (F : ℕ → List ℕ) (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ), lo + rows.length ≤ 20 →
    prepRows (bconst n) rows ((range16.map F).drop lo) =
      (rowsFrom lo u rows).map fun r => prepRow (bconst n) r.A (F r.w)
  | [], _, _ => rfl
  | A :: rows, lo, h => by
    rw [List.length_cons] at h
    rw [range16_drop F (by omega)]
    show prepRow (bconst n) A (F lo) :: prepRows (bconst n) rows ((range16.map F).drop (lo + 1)) = _
    rw [prepRows_eq n F u rows (lo + 1) (by omega)]
    rfl
theorem accRow_eq (n : ℕ) (F : ℕ → List ℕ) (G : ℕ → List ℤ) (A : ℕ) (pwr : List ℕ)
    (hpw : pwr = range16.map fun b => packS (G b)) (u : List UTerm) :
    ∀ (rows : List ℕ) (lo : ℕ), lo + rows.length ≤ 20 →
      accRow (bconst n) (prepRow (bconst n) A pwr) ((rowsFrom lo u rows).map fun r => prepRow (bconst n) r.A (F r.w))
        (pwr.drop lo) = accL ((rowsFrom lo u rows).map fun s => (tzR n A s.A, G s.w))
  | [], _, _ => rfl
  | B :: rows, lo, h => by
    rw [List.length_cons] at h
    have ih := accRow_eq n F G A pwr hpw u rows (lo + 1) (by omega)
    have e : pwr.drop lo = packS (G lo) :: pwr.drop (lo + 1) := by
      rw [hpw]; exact range16_drop (fun b => packS (G b)) (by omega)
    rw [e]
    show Acc.add ⟨Nat.mul (tzR n A B) (packS (G lo)), tzR n A B, packS (G lo), 1⟩
      (accRow (bconst n) (prepRow (bconst n) A pwr) ((rowsFrom (lo + 1) u rows).map fun r =>
        prepRow (bconst n) r.A (F r.w)) (pwr.drop (lo + 1))) = _
    rw [ih, show rowsFrom lo u (B :: rows) = ⟨lo, u, B⟩ :: rowsFrom (lo + 1) u rows from rfl, List.map_cons,
      accL_cons]
noncomputable def accXL (bc : BConst) (rs : List PRow) (Y : PGroup) : Acc :=
  List.rec (motive := fun _ => Acc) ⟨0, 0, 0, 0⟩ (fun r _ ih => Acc.add (accRow bc r Y.rows (r.pw.drop Y.lo)) ih) rs
theorem accXY_eq_XL (bc : BConst) (X Y : PGroup) : accXY bc X Y = accXL bc X.rows Y := rfl
noncomputable def prepG (n : ℕ) (F : ℕ → List ℕ) (g : Group) : PGroup :=
  ⟨g.lo, g.u, prepRows (bconst n) g.rows ((range16.map F).drop g.lo)⟩
def rowsG (g : Group) : List LRow := rowsFrom g.lo g.u g.rows
noncomputable def termsXY (n : ℕ) (G : ℕ → ℕ → List ℤ) (gX gY : Group) : List (ℕ × List ℤ) :=
  (rowsG gX).flatMap fun r => (rowsG gY).map fun s => (tzR n r.A s.A, G r.w s.w)
theorem accXY_eq (n : ℕ) (G : ℕ → ℕ → List ℤ) (gX gY : Group) (hY : gY.lo + gY.rows.length ≤ 20)
    (hX : gX.lo + gX.rows.length ≤ 20) :
    accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY) = accL (termsXY n G gX gY) := by
  rw [accXY_eq_XL]
  show accXL (bconst n) (prepRows (bconst n) gX.rows ((range16.map (FWt G)).drop gX.lo)) (prepG n (FWt G) gY) = _
  rw [prepRows_eq n (FWt G) gX.u gX.rows gX.lo hX]
  unfold termsXY rowsG
  generalize rowsFrom gX.lo gX.u gX.rows = L
  induction L with
  | nil => rfl
  | cons r L ih =>
    show Acc.add (accRow (bconst n) (prepRow (bconst n) r.A (FWt G r.w))
        (prepRows (bconst n) gY.rows ((range16.map (FWt G)).drop gY.lo)) ((FWt G r.w).drop gY.lo))
      (accXL (bconst n) (L.map fun r => prepRow (bconst n) r.A (FWt G r.w)) (prepG n (FWt G) gY)) = _
    rw [ih, List.flatMap_cons, accL_append, prepRows_eq n (FWt G) gY.u gY.rows gY.lo hY,
      accRow_eq n (FWt G) (G r.w) r.A (FWt G r.w) rfl gY.u gY.rows gY.lo hY]
theorem mem_rowsFrom {u : List UTerm} : ∀ {rows : List ℕ} {lo : ℕ} {r : LRow}, r ∈ rowsFrom lo u rows →
    lo ≤ r.w ∧ r.w < lo + rows.length ∧ r.u = u ∧ r.A ∈ rows
  | [], _, _, h => by simp [rowsFrom] at h
  | A :: rows, lo, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := mem_rowsFrom h
      refine ⟨by omega, by rw [List.length_cons]; omega, h3, List.mem_cons_of_mem _ h4⟩
theorem length_rowsFrom (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ), (rowsFrom lo u rows).length = rows.length
  | [], _ => rfl
  | _ :: rows, lo => by simp [rowsFrom, length_rowsFrom u rows (lo + 1)]
def LGroupOK (n : ℕ) (g : Group) : Prop := g.lo + g.rows.length ≤ 20 ∧ ∀ A ∈ g.rows, rowOK n A = true
def SlotsOK (G : ℕ → ℕ → List ℤ) (m : ℕ) : Prop := ∀ a < 20, ∀ b < 20, (G a b).length = m ∧ ∀ w ∈ G a b, |w| < 2 ^ 840
theorem termsXY_ok {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) {G : ℕ → ℕ → List ℤ} {m : ℕ} (hG : SlotsOK G m)
    {gX gY : Group} (hX : LGroupOK n gX) (hY : LGroupOK n gY) : TermsOK m (termsXY n G gX gY) := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold termsXY
    rw [List.length_flatMap]
    have : ∀ r ∈ rowsG gX, ((rowsG gY).map fun s => (tzR n r.A s.A, G r.w s.w)).length ≤ 20 := by
      intro r _; rw [List.length_map, rowsG, length_rowsFrom]; have := hY.1; omega
    refine (list_sum_le_len _ _ 20 this).trans ?_
    rw [rowsG, length_rowsFrom]; have := hX.1; omega
  · unfold termsXY at hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, hr2, -, hr4⟩ := mem_rowsFrom hr
    obtain ⟨-, hs2, -, hs4⟩ := mem_rowsFrom hs
    have hz := zint_abs_le (hX.2 _ hr4) (hY.2 _ hs4)
    have ht := tzR_eq hn hn2 (hX.2 _ hr4) (hY.2 _ hs4)
    obtain ⟨hl, hw⟩ := hG r.w (by have := hX.1; omega) s.w (by have := hY.1; omega)
    refine ⟨?_, hl, hw⟩
    have : (tzR n r.A s.A : ℤ) < 2 ^ 77 := by
      rw [ht, OZ_eq]; rw [abs_le] at hz; push_cast
      have : (n : ℤ) * 2 ^ 66 ≤ 1000 * 2 ^ 66 := by
        have : (n : ℤ) ≤ 1000 := by exact_mod_cast hn2
        nlinarith
      linarith [hz.2]
    exact_mod_cast this
theorem list_sum_flatMap {α β : Type*} {M : Type*} [AddCommMonoid M] (L : List α) (F : α → List β) (g : β → M) :
    ((L.flatMap F).map g).sum = (L.map fun a => ((F a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
theorem list_sum_range_comm' {α : Type*} {M : Type*} [AddCommMonoid M] (ps : List α) (m : ℕ) (g : α → ℕ → M) :
    (ps.map fun x => ∑ i ∈ range m, g x i).sum = ∑ i ∈ range m, (ps.map fun x => g x i).sum := by
  induction ps with
  | nil => simp
  | cons x ps ih => simp only [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]
section
variable {R : Type*} [CommRing R] (f : ℕ → R)
noncomputable def locT (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) (r s : LRow) : R :=
  ((zint n r.A s.A : ℤ) : R) * ∑ i ∈ range slots.length, (((G r.w s.w).getD i 0 : ℤ) : R) *
    f (pc ((slots.getD i (0, 0)).1 + (uA r.u + uC s.u)) ((slots.getD i (0, 0)).2 + (uC r.u + uA s.u)))
noncomputable def TTp (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) (gX gY : Group) : R :=
  ((rowsG gX).map fun r => ((rowsG gY).map fun s => locT f n G slots r s).sum).sum
theorem regroup_slots (ps : List (ℕ × List ℤ)) (m mk : ℕ) (F : ℕ → R) :
    ∑ i ∈ range m, ((((mk : ℤ) * SVal ps i : ℤ) : R) * F i) =
      (mk : R) * (ps.map fun x => ((((x.1 : ℤ) - OZ : ℤ) : R) * ∑ i ∈ range m, ((x.2.getD i 0 : ℤ) : R) * F i)).sum := by
  induction ps with
  | nil => simp [SVal]
  | cons x ps ih =>
    have e : ∀ i, SVal (x :: ps) i = ((x.1 : ℤ) - OZ) * x.2.getD i 0 + SVal ps i := fun i => by simp [SVal]
    simp only [e, mul_add, Int.cast_add, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
theorem locPair_lf {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) {mk : ℕ} (hmk : 1 ≤ mk) (hmk2 : mk ≤ 2 ^ 11)
    {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} (hG : SlotsOK G slots.length)
    {gX gY : Group} (hX : LGroupOK n gX) (hY : LGroupOK n gY) (tail : List Item) :
    lf f (locItems mk (Nat.add (uA gX.u) (uC gY.u)) (Nat.add (uC gX.u) (uA gY.u))
      (accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY)) slots tail) =
        (mk : R) * TTp f n G slots gX gY + lf f tail ∧
      mass (locItems mk (Nat.add (uA gX.u) (uC gY.u)) (Nat.add (uC gX.u) (uA gY.u))
        (accXY (bconst n) (prepG n (FWt G) gX) (prepG n (FWt G) gY)) slots tail) ≤
        slots.length * 2 ^ 937 + mass tail := by
  have hT := termsXY_ok hn hn2 hG hX hY
  rw [accXY_eq n G gX gY hY.1 hX.1, locItems_eq]
  have hSb : ∀ i, |(mk : ℤ) * SVal (termsXY n G gX gY) i| ≤ 2 ^ 937 := by
    intro i
    rw [abs_mul, Nat.abs_cast]
    have h1 := SVal_abs hT i
    have h2 : (mk : ℤ) ≤ 2 ^ 11 := by exact_mod_cast hmk2
    calc (mk : ℤ) * |SVal (termsXY n G gX gY) i| ≤ 2 ^ 11 * 2 ^ 926 :=
          mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = 2 ^ 937 := by norm_num
  obtain ⟨h1, h2⟩ := locRec_lf f hmk (accL (termsXY n G gX gY)) tail slots _ _ (SVal (termsXY n G gX gY))
    (fun i hi => vAt_eq hT hi) (fun i _ => (hSb i).trans (by rw [OV_pow1200]; norm_num))
  refine ⟨?_, ?_⟩
  · rw [h1, regroup_slots, termsXY, list_sum_flatMap]
    unfold TTp
    congr 2
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨-, -, hru, hrA⟩ := mem_rowsFrom hr
    obtain ⟨-, -, hsu, hsA⟩ := mem_rowsFrom hs
    simp only [Function.comp, locT, hru, hsu, Nat.add_eq]
    rw [show ((tzR n r.A s.A : ℤ) - OZ) = zint n r.A s.A by rw [tzR_eq hn hn2 (hX.2 _ hrA) (hY.2 _ hsA)]; ring]
  · refine h2.trans ?_
    have : ∑ i ∈ range slots.length, ((mk : ℤ) * SVal (termsXY n G gX gY) i).natAbs ≤
        ∑ _i ∈ range slots.length, 2 ^ 937 := by
      refine sum_le_sum fun i _ => ?_
      have := hSb i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    simp only [sum_const, card_range, smul_eq_mul] at this
    omega
noncomputable def LGsum (n : ℕ) (G : ℕ → ℕ → List ℤ) (slots : List (ℕ × ℕ)) : List Group → R
  | [] => 0
  | X :: Ys => TTp f n G slots X X + (Ys.map fun Y => 2 * TTp f n G slots X Y).sum + LGsum n G slots Ys
theorem locGroups_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hk : 1 ≤ k) (hk2 : k ≤ 2 ^ 10)
    {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} (hG : SlotsOK G slots.length) :
    ∀ gs : List Group, (∀ g ∈ gs, LGroupOK n g) →
      lf f (locGroups (bconst n) k slots (gs.map (prepG n (FWt G)))) = (k : R) * LGsum f n G slots gs ∧
      mass (locGroups (bconst n) k slots (gs.map (prepG n (FWt G)))) ≤ gs.length ^ 2 * (slots.length * 2 ^ 937)
  | [], _ => by simp [locGroups, LGsum]
  | X :: Ys, h => by
    have hX := h X List.mem_cons_self
    have hYs : ∀ g ∈ Ys, LGroupOK n g := fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨ih1, ih2⟩ := locGroups_lf hn hn2 hk hk2 hG Ys hYs
    have hin : ∀ Zs : List Group, (∀ g ∈ Zs, LGroupOK n g) →
        lf f (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) =
          (k : R) * (Zs.map fun Y => 2 * TTp f n G slots X Y).sum +
            lf f (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G)))) ∧
        mass (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) ≤
          Zs.length * (slots.length * 2 ^ 937) + mass (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G)))) := by
      intro Zs
      induction Zs with
      | nil => intro _; simp
      | cons Z Zs ihZ =>
        intro hZ
        obtain ⟨i1, i2⟩ := ihZ fun g hg => hZ g (List.mem_cons_of_mem _ hg)
        obtain ⟨p1, p2⟩ := locPair_lf f hn hn2 (mk := Nat.mul 2 k) (by rw [Nat.mul_eq]; omega)
          (by rw [Nat.mul_eq]; omega) hG hX (hZ Z List.mem_cons_self)
          (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G))))
        have e : (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) ((Z :: Zs).map (prepG n (FWt G)))) =
            locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Z.u)) (Nat.add (uC X.u) (uA Z.u))
              (accXY (bconst n) (prepG n (FWt G) X) (prepG n (FWt G) Z)) slots
              (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
                (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
                  (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Zs.map (prepG n (FWt G)))) := rfl
        rw [e]
        refine ⟨?_, ?_⟩
        · rw [p1, i1, List.map_cons, List.sum_cons, Nat.mul_eq]; push_cast; ring
        · rw [List.length_cons]
          have : (Zs.length + 1) * (slots.length * 2 ^ 937) = Zs.length * (slots.length * 2 ^ 937) +
            slots.length * 2 ^ 937 := by ring
          omega
    obtain ⟨h1, h2⟩ := hin Ys hYs
    obtain ⟨p1, p2⟩ := locPair_lf f hn hn2 (mk := k) hk (by omega) hG hX hX
      (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
        (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
          (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Ys.map (prepG n (FWt G))))
    have e : locGroups (bconst n) k slots ((X :: Ys).map (prepG n (FWt G))) =
        locItems k (Nat.add (uA X.u) (uC X.u)) (Nat.add (uC X.u) (uA X.u))
          (accXY (bconst n) (prepG n (FWt G) X) (prepG n (FWt G) X)) slots
          (List.rec (motive := fun _ => List Item) (locGroups (bconst n) k slots (Ys.map (prepG n (FWt G))))
            (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
              (accXY (bconst n) (prepG n (FWt G) X) Y) slots ih2) (Ys.map (prepG n (FWt G)))) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [p1, h1, ih1, LGsum]; ring
    · rw [List.length_cons]
      generalize slots.length * 2 ^ 937 = M at p2 h2 ih2 ⊢
      have : (Ys.length + 1) ^ 2 * M = Ys.length ^ 2 * M + Ys.length * M + Ys.length * M + M := by ring
      omega
theorem prepGroups_eq (n : ℕ) (G : ℕ → ℕ → List ℤ) :
    ∀ gs : List Group, prepGroups (bconst n) (range16.map (FWt G)) gs = gs.map (prepG n (FWt G))
  | [] => rfl
  | g :: gs => by
    show prepG n (FWt G) g :: prepGroups (bconst n) (range16.map (FWt G)) gs = _
    rw [prepGroups_eq n G gs]; rfl
theorem pwTable_eq (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu : ℕ) :
    pwTable DL wid Lint mu = range16.map (FWt (wslots DL wid Lint mu)) := rfl
theorem locOut_lf (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block)
    (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000) (hk : 1 ≤ blk.k) (hk2 : blk.k ≤ 2 ^ 10)
    (hg : ∀ g ∈ blk.groups, LGroupOK blk.n g) (hW : SlotsOK (wslots DL wid Lint blk.mu) (locSlots Gs).length)
    (hOV : blk.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) ≤ OV) :
    lf f (locOut DL wid Lint Gs blk) = (blk.k : R) * LGsum f blk.n (wslots DL wid Lint blk.mu) (locSlots Gs) blk.groups ∧
      mass (locOut DL wid Lint Gs blk) ≤ blk.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) := by
  obtain ⟨g1, g2⟩ := locGroups_lf f hn hn2 hk hk2 hW blk.groups hg
  show lf f (msort (locGroups (bconst blk.n) blk.k (locSlots Gs)
    (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups))) = _ ∧
    mass (msort (locGroups (bconst blk.n) blk.k (locSlots Gs)
      (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups))) ≤ _
  rw [pwTable_eq, prepGroups_eq]
  obtain ⟨s1, s2⟩ := msort_lf f _ (g2.trans hOV)
  exact ⟨s1.trans g1, s2.trans g2⟩
def DSum {α : Type*} (F : α → α → R) (A B : List α) : R := (A.map fun r => (B.map fun s => F r s).sum).sum
theorem DSum_append {α : Type*} (F : α → α → R) (A B : List α) :
    DSum F (A ++ B) (A ++ B) = DSum F A A + DSum F A B + DSum F B A + DSum F B B := by
  unfold DSum
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  ring
theorem DSum_swap {α : Type*} (F : α → α → R) (A B : List α) (h : ∀ r ∈ A, ∀ s ∈ B, F r s = F s r) :
    DSum F B A = DSum F A B := by
  unfold DSum
  rw [list_sum_comm]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  congr 1
  exact List.map_congr_left fun s hs => (h r hr s hs).symm
theorem LGsum_eq_DSum {n : ℕ} {G : ℕ → ℕ → List ℤ} {slots : List (ℕ × ℕ)} : ∀ gs : List Group,
    (∀ r ∈ gs.flatMap rowsG, ∀ s ∈ gs.flatMap rowsG, locT f n G slots r s = locT f n G slots s r) →
    LGsum f n G slots gs = DSum (locT f n G slots) (gs.flatMap rowsG) (gs.flatMap rowsG)
  | [], _ => by simp [LGsum, DSum]
  | X :: Ys, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [DSum_append, LGsum, LGsum_eq_DSum Ys fun r hr s hs => h r (List.mem_append_right _ hr) s (List.mem_append_right _ hs),
      DSum_swap (locT f n G slots) (rowsG X) (Ys.flatMap rowsG)
        fun r hr s hs => h r (List.mem_append_left _ hr) s (List.mem_append_right _ hs)]
    have e : DSum (locT f n G slots) (rowsG X) (Ys.flatMap rowsG) = (Ys.map fun Y => TTp f n G slots X Y).sum := by
      unfold DSum TTp
      simp only [list_sum_flatMap]
      rw [list_sum_comm]
    have e2 : (Ys.map fun Y => 2 * TTp f n G slots X Y).sum = 2 * (Ys.map fun Y => TTp f n G slots X Y).sum := by
      rw [List.sum_map_mul_left]
    rw [e, e2]
    unfold DSum TTp
    ring
end
abbrev StrictSorted (l : List Item) : Prop := (l.map Prod.fst).Pairwise (· < ·)
theorem merge_pairwise : ∀ (xs ys : List Item), StrictSorted xs → StrictSorted ys →
    StrictSorted (merge xs ys)
  | [], ys, _, hys => by simpa [merge_nil] using hys
  | x :: xs, ys, hxs, hys => by
    induction ys with
    | nil => simpa [merge_cons_nil] using hxs
    | cons y ys ihy =>
      rw [merge_cons_cons]
      have hxs' := (List.pairwise_cons.mp hxs)
      have hys' := (List.pairwise_cons.mp hys)
      have hxlt : ∀ z ∈ xs, x.1 < z.1 := fun z hz => hxs'.1 z.1 (List.mem_map_of_mem hz)
      have hylt : ∀ z ∈ ys, y.1 < z.1 := fun z hz => hys'.1 z.1 (List.mem_map_of_mem hz)
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          unfold StrictSorted
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun c hc => ?_, merge_pairwise xs ys hxs'.2 hys'.2⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          exact merge_codes (fun k => x.1 < k) xs ys hxlt (fun w hw => by rw [heq]; exact hylt w hw) z hz
        · rw [show Nat.beq x.1 y.1 = false from by
              rcases h' : Nat.beq x.1 y.1 with _ | _
              · rfl
              · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          unfold StrictSorted
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun c hc => ?_, merge_pairwise xs (y :: ys) hxs'.2 hys⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          refine merge_codes (fun k => x.1 < k) xs (y :: ys) hxlt (fun w hw => ?_) z hz
          rcases List.mem_cons.mp hw with rfl | hw
          · omega
          · have := hylt w hw; omega
      · rw [show Nat.ble x.1 y.1 = false from by
            rcases h' : Nat.ble x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        unfold StrictSorted
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun c hc => ?_, ihy hys'.2⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
        refine merge_codes (fun k => y.1 < k) (x :: xs) ys (fun w hw => ?_) hylt z hz
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · have := hxlt w hw; omega
theorem mergeO_codes (O : ℕ) (P : ℕ → Prop) :
    ∀ (xs ys : List Item), (∀ x ∈ xs, P x.1) → (∀ y ∈ ys, P y.1) → ∀ z ∈ mergeO O xs ys, P z.1
  | [], ys, _, hy => by simpa [mergeO_nil] using hy
  | x :: xs, ys, hx, hy => by
    induction ys with
    | nil => simpa [mergeO_cons_nil] using hx
    | cons y ys ihy =>
      rw [mergeO_cons_cons]
      have hx0 : P x.1 := hx x List.mem_cons_self
      have hy0 : P y.1 := hy y List.mem_cons_self
      have hxs : ∀ z ∈ xs, P z.1 := fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hys : ∀ z ∈ ys, P z.1 := fun z hz => hy z (List.mem_cons_of_mem _ hz)
      have ih1 := mergeO_codes O P xs ys hxs hys
      have ih2 := mergeO_codes O P xs (y :: ys) hxs hy
      have ih3 := ihy hys
      cases Nat.ble x.1 y.1 <;> cases Nat.beq x.1 y.1 <;>
        simp only [cond_true, cond_false, List.forall_mem_cons] <;>
        first
        | exact ⟨hy0, ih3⟩
        | exact ⟨hx0, ih2⟩
        | exact ⟨hx0, ih1⟩
theorem mergeO_pairwise (O : ℕ) : ∀ (xs ys : List Item), StrictSorted xs → StrictSorted ys →
    StrictSorted (mergeO O xs ys)
  | [], ys, _, hys => by simpa [mergeO_nil] using hys
  | x :: xs, ys, hxs, hys => by
    induction ys with
    | nil => simpa [mergeO_cons_nil] using hxs
    | cons y ys ihy =>
      rw [mergeO_cons_cons]
      have hxs' := (List.pairwise_cons.mp hxs)
      have hys' := (List.pairwise_cons.mp hys)
      have hxlt : ∀ z ∈ xs, x.1 < z.1 := fun z hz => hxs'.1 z.1 (List.mem_map_of_mem hz)
      have hylt : ∀ z ∈ ys, y.1 < z.1 := fun z hz => hys'.1 z.1 (List.mem_map_of_mem hz)
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          unfold StrictSorted
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun c hc => ?_, mergeO_pairwise O xs ys hxs'.2 hys'.2⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          exact mergeO_codes O (fun k => x.1 < k) xs ys hxlt (fun w hw => by rw [heq]; exact hylt w hw) z hz
        · rw [show Nat.beq x.1 y.1 = false from by
              rcases h' : Nat.beq x.1 y.1 with _ | _
              · rfl
              · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          unfold StrictSorted
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun c hc => ?_, mergeO_pairwise O xs (y :: ys) hxs'.2 hys⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          refine mergeO_codes O (fun k => x.1 < k) xs (y :: ys) hxlt (fun w hw => ?_) z hz
          rcases List.mem_cons.mp hw with rfl | hw
          · omega
          · have := hylt w hw; omega
      · rw [show Nat.ble x.1 y.1 = false from by
            rcases h' : Nat.ble x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        unfold StrictSorted
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun c hc => ?_, ihy hys'.2⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
        refine mergeO_codes O (fun k => y.1 < k) (x :: xs) ys (fun w hw => ?_) hylt z hz
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · have := hxlt w hw; omega
theorem mpAux_pw_len : ∀ (ls : List (List Item)) (o : Option (List Item)),
    (∀ l ∈ optL o, StrictSorted l) → (∀ l ∈ ls, StrictSorted l) →
    (∀ l ∈ mpAux ls o, StrictSorted l) ∧
      (mpAux ls o).length ≤ (ls.length + (optL o).length + 1) / 2
  | [], none, _, _ => by simp [mpAux, optL]
  | [], some a, ho, _ => by
    refine ⟨by simpa [mpAux, optL] using ho, by simp [mpAux, optL]⟩
  | l :: ls, none, _, hl => by
    have ih := mpAux_pw_len ls (some l) (by simpa [optL] using hl l List.mem_cons_self)
      (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    simpa [mpAux, optL] using ih
  | l :: ls, some a, ho, hl => by
    have ih := mpAux_pw_len ls none (by simp [optL]) (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    have e : mpAux (l :: ls) (some a) = merge a l :: mpAux ls none := rfl
    rw [e]
    refine ⟨fun l' hl' => ?_, ?_⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact merge_pairwise a l (by simpa [optL] using ho) (hl l List.mem_cons_self)
      · exact ih.1 l' hl'
    · simp only [optL, Option.elim, List.length_cons, List.length_nil] at ih ⊢
      omega
theorem sortR_pw_len : ∀ (k : ℕ) (ls : List (List Item)),
    (∀ l ∈ ls, StrictSorted l) → ls.length ≤ 2 ^ k →
    (∀ l ∈ sortR k ls, StrictSorted l) ∧ (sortR k ls).length ≤ 1
  | 0, ls, h, hl => by
    show (∀ l ∈ ls, StrictSorted l) ∧ ls.length ≤ 1
    exact ⟨h, by simpa using hl⟩
  | k + 1, ls, h, hl => by
    obtain ⟨h1, h2⟩ := mpAux_pw_len ls none (by simp [optL]) h
    have h2' : (mergePairs ls).length ≤ 2 ^ k := by
      rw [mergePairs_eq]
      simp only [optL, Option.elim, List.length_nil] at h2
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact sortR_pw_len k (mergePairs ls) (by rw [mergePairs_eq]; exact h1) h2'
theorem mpO_pw_len (O : ℕ) : ∀ (ls : List (List Item)) (o : Option (List Item)),
    (∀ l ∈ optL o, StrictSorted l) → (∀ l ∈ ls, StrictSorted l) →
    (∀ l ∈ mpO O ls o, StrictSorted l) ∧
      (mpO O ls o).length ≤ (ls.length + (optL o).length + 1) / 2
  | [], none, _, _ => by simp [mpO, optL]
  | [], some a, ho, _ => by
    refine ⟨by simpa [mpO, optL] using ho, by simp [mpO, optL]⟩
  | l :: ls, none, _, hl => by
    have ih := mpO_pw_len O ls (some l) (by simpa [optL] using hl l List.mem_cons_self)
      (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    simpa [mpO, optL] using ih
  | l :: ls, some a, ho, hl => by
    have ih := mpO_pw_len O ls none (by simp [optL]) (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
    have e : mpO O (l :: ls) (some a) = mergeO O a l :: mpO O ls none := rfl
    rw [e]
    refine ⟨fun l' hl' => ?_, ?_⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact mergeO_pairwise O a l (by simpa [optL] using ho) (hl l List.mem_cons_self)
      · exact ih.1 l' hl'
    · simp only [optL, Option.elim, List.length_cons, List.length_nil] at ih ⊢
      omega
theorem singles_pw_len : ∀ l : List Item, (∀ a ∈ singles l, StrictSorted a) ∧ (singles l).length = l.length
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2⟩ := singles_pw_len l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e]
    refine ⟨fun a ha => ?_, by simp [h2]⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [StrictSorted]
    · exact h1 a ha
theorem flat_pw_of_len_le1 : ∀ (ls : List (List Item)),
    (∀ l ∈ ls, StrictSorted l) → ls.length ≤ 1 → StrictSorted (flat ls)
  | [], _, _ => by simp [flat, StrictSorted]
  | [a], h, _ => by
    have e : flat [a] = a ++ [] := rfl
    rw [e, List.append_nil]
    exact h a List.mem_cons_self
  | _ :: _ :: _, _, hl => by simp at hl
theorem dropZero_pw_nz : ∀ l : List Item, StrictSorted l →
    StrictSorted (dropZero l) ∧ ∀ x ∈ dropZero l, x.2 ≠ OV
  | [], _ => by simp [dropZero, StrictSorted]
  | x :: l, h => by
    have h' := List.pairwise_cons.mp h
    obtain ⟨ih1, ih2⟩ := dropZero_pw_nz l h'.2
    have e : dropZero (x :: l) = cond (Nat.beq x.2 OV) (dropZero l) (x :: dropZero l) := rfl
    rw [e]
    by_cases hx : x.2 = OV
    · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true]
      exact ⟨ih1, ih2⟩
    · rw [show Nat.beq x.2 OV = false from by
          rcases h'' : Nat.beq x.2 OV with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h'') hx, cond_false]
      refine ⟨?_, fun y hy => ?_⟩
      · unfold StrictSorted
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun c hc => ?_, ih1⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
        exact h'.1 z.1 (List.mem_map_of_mem (dropZero_sub l z hz))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih2 y hy
theorem dropZeroO_sub (O : ℕ) : ∀ l : List Item, ∀ x ∈ dropZeroO O l, x ∈ l
  | [] => by simp [dropZeroO]
  | y :: l => by
    have e : dropZeroO O (y :: l) = cond (Nat.beq y.2 O) (dropZeroO O l) (y :: dropZeroO O l) := rfl
    rw [e]
    cases Nat.beq y.2 O <;> intro x hx
    · rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropZeroO_sub O l x hx)
    · exact List.mem_cons_of_mem _ (dropZeroO_sub O l x (by simpa using hx))
theorem dropZeroO_pw_nz (O : ℕ) : ∀ l : List Item, StrictSorted l →
    StrictSorted (dropZeroO O l) ∧ ∀ x ∈ dropZeroO O l, x.2 ≠ O
  | [], _ => by simp [dropZeroO, StrictSorted]
  | x :: l, h => by
    have h' := List.pairwise_cons.mp h
    obtain ⟨ih1, ih2⟩ := dropZeroO_pw_nz O l h'.2
    have e : dropZeroO O (x :: l) = cond (Nat.beq x.2 O) (dropZeroO O l) (x :: dropZeroO O l) := rfl
    rw [e]
    by_cases hx : x.2 = O
    · rw [show Nat.beq x.2 O = true from Nat.beq_eq.mpr hx, cond_true]
      exact ⟨ih1, ih2⟩
    · rw [show Nat.beq x.2 O = false from by
          rcases h'' : Nat.beq x.2 O with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h'') hx, cond_false]
      refine ⟨?_, fun y hy => ?_⟩
      · unfold StrictSorted
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun c hc => ?_, ih1⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
        exact h'.1 z.1 (List.mem_map_of_mem (dropZeroO_sub O l z hz))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih2 y hy
theorem dropZeroO_lf (O : ℕ) (f : ℕ → ℤ) : ∀ l : List Item,
    lfO O f (dropZeroO O l) = lfO O f l ∧ massO O (dropZeroO O l) = massO O l
  | [] => by simp [dropZeroO]
  | x :: l => by
    obtain ⟨ih1, ih2⟩ := dropZeroO_lf O f l
    have e : dropZeroO O (x :: l) = cond (Nat.beq x.2 O) (dropZeroO O l) (x :: dropZeroO O l) := rfl
    rw [e]
    by_cases hx : x.2 = O
    · rw [show Nat.beq x.2 O = true from Nat.beq_eq.mpr hx, cond_true, ih1, ih2]
      have : ivO O x = 0 := by unfold ivO; rw [hx]; ring
      simp [this]
    · rw [show Nat.beq x.2 O = false from by
          rcases h'' : Nat.beq x.2 O with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h'') hx, cond_false]
      simp [ih1, ih2]
theorem msort_pw_nz (l : List Item) (hlen : l.length ≤ 2 ^ 20) :
    StrictSorted (msort l) ∧ ∀ x ∈ msort l, x.2 ≠ OV := by
  obtain ⟨s1, s2⟩ := singles_pw_len l
  obtain ⟨r1, r2⟩ := sortR_pw_len 20 (singles l) s1 (by rw [s2]; exact hlen)
  exact dropZero_pw_nz _ (flat_pw_of_len_le1 _ r1 r2)
theorem lf_ind_eq_zero (c : ℕ) : ∀ (l : List Item), (∀ x ∈ l, c < x.1) →
    lf (fun k => if k = c then (1 : ℤ) else 0) l = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [lf_cons, lf_ind_eq_zero c l (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    have hne : x.1 ≠ c := by have := h x List.mem_cons_self; omega
    simp [hne]
theorem eq_of_lf_eq : ∀ {xs ys : List Item},
    StrictSorted xs → (∀ x ∈ xs, x.2 ≠ OV) →
    StrictSorted ys → (∀ y ∈ ys, y.2 ≠ OV) →
    (∀ f : ℕ → ℤ, lf f xs = lf f ys) → xs = ys
  | [], [], _, _, _, _, _ => rfl
  | [], y :: ys, _, _, hys, hyz, hlf => by
    have h := hlf (fun k => if k = y.1 then 1 else 0)
    have hys' := List.pairwise_cons.mp hys
    rw [lf_nil, lf_cons, lf_ind_eq_zero y.1 ys (fun z hz => hys'.1 z.1 (List.mem_map_of_mem hz))] at h
    simp only [↓reduceIte, mul_one, add_zero, Int.cast_id] at h
    have hy0 : y.2 = OV := by unfold iv at h; omega
    exact absurd hy0 (hyz y List.mem_cons_self)
  | x :: xs, [], hxs, hxz, _, _, hlf => by
    have h := hlf (fun k => if k = x.1 then 1 else 0)
    have hxs' := List.pairwise_cons.mp hxs
    rw [lf_nil, lf_cons, lf_ind_eq_zero x.1 xs (fun z hz => hxs'.1 z.1 (List.mem_map_of_mem hz))] at h
    simp only [↓reduceIte, mul_one, add_zero, Int.cast_id] at h
    have hx0 : x.2 = OV := by unfold iv at h; omega
    exact absurd hx0 (hxz x List.mem_cons_self)
  | x :: xs, y :: ys, hxs, hxz, hys, hyz, hlf => by
    have hxs' := List.pairwise_cons.mp hxs
    have hys' := List.pairwise_cons.mp hys
    have hxlt : ∀ z ∈ xs, x.1 < z.1 := fun z hz => hxs'.1 z.1 (List.mem_map_of_mem hz)
    have hylt : ∀ z ∈ ys, y.1 < z.1 := fun z hz => hys'.1 z.1 (List.mem_map_of_mem hz)
    have h1 : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · have h := hlf (fun k => if k = x.1 then 1 else 0)
        rw [lf_cons, lf_ind_eq_zero x.1 xs hxlt,
            lf_ind_eq_zero x.1 (y :: ys) (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hlt
              · exact lt_trans hlt (hylt z hz))] at h
        simp only [↓reduceIte, mul_one, add_zero, Int.cast_id] at h
        exact absurd (by unfold iv at h; omega : x.2 = OV) (hxz x List.mem_cons_self)
      · exact heq
      · have h := hlf (fun k => if k = y.1 then 1 else 0)
        rw [lf_ind_eq_zero y.1 (x :: xs) (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hgt
              · exact lt_trans hgt (hxlt z hz)),
            lf_cons, lf_ind_eq_zero y.1 ys hylt] at h
        simp only [↓reduceIte, mul_one, add_zero, Int.cast_id] at h
        exact absurd (by unfold iv at h; omega : y.2 = OV) (hyz y List.mem_cons_self)
    have h2 : x.2 = y.2 := by
      have h := hlf (fun k => if k = x.1 then 1 else 0)
      rw [lf_cons, lf_cons, lf_ind_eq_zero x.1 xs hxlt,
          lf_ind_eq_zero x.1 ys (fun z hz => by rw [h1]; exact hylt z hz), h1] at h
      simp only [↓reduceIte, mul_one, add_zero, Int.cast_id] at h
      unfold iv at h; omega
    have hxy : x = y := Prod.ext h1 h2
    rw [hxy]
    congr 1
    refine eq_of_lf_eq hxs'.2 (fun z hz => hxz z (List.mem_cons_of_mem _ hz))
      hys'.2 (fun z hz => hyz z (List.mem_cons_of_mem _ hz)) (fun f => ?_)
    have h := hlf f
    rw [hxy, lf_cons, lf_cons] at h
    linarith
theorem split96_spec : ∀ (L : List Item),
    (split96 L).1.length + (split96 L).2.length = L.length ∧
    (∀ f : ℕ → ℤ, lf f L = lf f (split96 L).1 + (2 : ℤ) ^ 96 * lfO OV96 f (split96 L).2) ∧
    mass L = mass (split96 L).1 + 2 ^ 96 * massO OV96 (split96 L).2
  | [] => by simp [split96]
  | x :: L => by
    obtain ⟨ihlen, ihlf, ihmass⟩ := split96_spec L
    have e : split96 (x :: L) = cond (Nat.beq (Nat.land x.2 mask96) 0)
        ((split96 L).1, (x.1, Nat.shiftRight x.2 96) :: (split96 L).2)
        (x :: (split96 L).1, (split96 L).2) := rfl
    rw [e]
    cases h96 : Nat.beq (Nat.land x.2 mask96) 0
    · simp only [cond_false, List.length_cons, lf_cons, mass_cons]
      refine ⟨by omega, fun f => by rw [ihlf f]; ring, by omega⟩
    · simp only [cond_true, List.length_cons, lf_cons, lfO_cons, mass_cons, massO_cons]
      have hmod : x.2 % 2 ^ 96 = 0 := by rw [← land_mask96]; exact Nat.beq_eq.mp h96
      have hdiv : Nat.shiftRight x.2 96 = x.2 / 2 ^ 96 := shr_eq x.2 96
      have hxmul : (x.2 / 2 ^ 96) * 2 ^ 96 = x.2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hiv : iv x = (2 : ℤ) ^ 96 * ivO OV96 (x.1, Nat.shiftRight x.2 96) := by
        unfold iv ivO
        rw [hdiv]
        have hov : ((OV96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (OV : ℤ) := by rw [← OV96_mul]; push_cast; rfl
        have hxm : ((x.2 / 2 ^ 96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (x.2 : ℤ) := by exact_mod_cast hxmul
        dsimp only; linarith
      have habs : (iv x).natAbs = 2 ^ 96 * (ivO OV96 (x.1, Nat.shiftRight x.2 96)).natAbs := by
        rw [hiv, Int.natAbs_mul]; norm_num
      refine ⟨by omega, fun f => by rw [ihlf f, hiv]; simp only [Int.cast_id]; ring,
        by rw [ihmass, habs]; ring⟩
theorem msortO_mass (O : ℕ) (l : List Item) (h : massO O l ≤ O) :
    massO O (msortO O l) ≤ massO O l := by
  obtain ⟨_, s2, _⟩ := singles_lfO (O := O) (fun _ => 0) l
  obtain ⟨_, r2, _⟩ := iterO_lf (O := O) (fun _ => 0) 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨_, f2, _⟩ := flat_lfO (O := O) (fun _ => 0)
    (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20)
  rw [msortO_eq, f2]; omega
theorem eqMerge96_nil_lo : ∀ (hi lit : List Item),
    StrictSorted hi → eqMerge96 [] hi lit = true →
    StrictSorted lit ∧ (∀ z ∈ lit, z.2 ≠ OV) ∧
    (∀ f : ℕ → ℤ, lf f lit = (2 : ℤ) ^ 96 * lfO OV96 f hi) ∧
    (∀ z ∈ lit, ∃ y ∈ hi, z.1 = y.1)
  | [], lit, _, h => by
    cases lit with
    | nil => exact ⟨by simp [StrictSorted], by simp, fun _ => by simp, by simp⟩
    | cons _ _ => simp [eqMerge96] at h
  | y :: hi, lit, hhi, h => by
    have hhi' := List.pairwise_cons.mp hhi
    have he : eqMerge96 [] (y :: hi) lit = cond (Nat.beq y.2 OV96) (eqMerge96 [] hi lit)
        (List.casesOn (motive := fun _ => Bool) lit false
          (fun z lit' => Nat.beq y.1 z.1 && Nat.beq (Nat.land z.2 mask96) 0 &&
            Nat.beq y.2 (Nat.shiftRight z.2 96) && eqMerge96 [] hi lit')) := rfl
    rw [he] at h
    by_cases hy : y.2 = OV96
    · rw [show Nat.beq y.2 OV96 = true from Nat.beq_eq.mpr hy, cond_true] at h
      obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_nil_lo hi lit hhi'.2 h
      have hy0 : ivO OV96 y = 0 := by unfold ivO; rw [hy]; ring
      refine ⟨s1, s2, fun f => by rw [s3 f, lfO_cons, hy0]; ring,
        fun z hz => let ⟨w, hw, hw1⟩ := s4 z hz; ⟨w, List.mem_cons_of_mem _ hw, hw1⟩⟩
    · rw [show Nat.beq y.2 OV96 = false from by
          rcases h' : Nat.beq y.2 OV96 with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hy, cond_false] at h
      cases lit with
      | nil => simp at h
      | cons z lit' =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨⟨⟨hz1, hzmod⟩, hzdiv⟩, hrec⟩ := h
        obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_nil_lo hi lit' hhi'.2 hrec
        have hz2 : z.2 = y.2 * 2 ^ 96 := by
          have hm : z.2 % 2 ^ 96 = 0 := by rw [← land_mask96]; exact hzmod
          rw [shr_eq] at hzdiv
          rw [hzdiv]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
        have hznz : z.2 ≠ OV := by
          intro heq
          rw [hz2, ← OV96_mul] at heq
          exact hy (Nat.eq_of_mul_eq_mul_right (by positivity) heq)
        have hziv : iv z = (2 : ℤ) ^ 96 * ivO OV96 y := by
          unfold iv ivO
          have hov : ((OV96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (OV : ℤ) := by rw [← OV96_mul]; push_cast; rfl
          have hzm : (z.2 : ℤ) = (y.2 : ℤ) * (2 : ℤ) ^ 96 := by exact_mod_cast hz2
          linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold StrictSorted
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun c hc => ?_, s1⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
          obtain ⟨u, hu, hu1⟩ := s4 w hw
          rw [← hz1, hu1]
          exact hhi'.1 u.1 (List.mem_map_of_mem hu)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hznz
          · exact s2 w hw
        · intro f
          rw [lf_cons, s3 f, lfO_cons, hziv, ← hz1]
          simp only [Int.cast_id]; ring
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨y, List.mem_cons_self, hz1.symm⟩
          · obtain ⟨u, hu, hu1⟩ := s4 w hw
            exact ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
theorem eqMerge96_spec : ∀ (lo hi lit : List Item),
    StrictSorted lo → StrictSorted hi →
    mass lo + 2 ^ 96 * massO OV96 hi ≤ OV →
    eqMerge96 lo hi lit = true →
    StrictSorted lit ∧ (∀ z ∈ lit, z.2 ≠ OV) ∧
    (∀ f : ℕ → ℤ, lf f lit = lf f lo + (2 : ℤ) ^ 96 * lfO OV96 f hi) ∧
    (∀ z ∈ lit, (∃ x ∈ lo, z.1 = x.1) ∨ (∃ y ∈ hi, z.1 = y.1))
  | [], hi, lit, _, hhi, _, h => by
    obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_nil_lo hi lit hhi h
    exact ⟨s1, s2, fun f => by rw [lf_nil, zero_add, s3 f], fun z hz => Or.inr (s4 z hz)⟩
  | x :: lo, hi, lit, hlo, hhi, hmass, h => by
    induction hi generalizing lit with
    | nil =>
      have hlo' := List.pairwise_cons.mp hlo
      have he : eqMerge96 (x :: lo) [] lit = cond (Nat.beq x.2 OV) (eqMerge96 lo [] lit)
          (List.casesOn (motive := fun _ => Bool) lit false
            (fun z lit' => Nat.beq x.1 z.1 && Nat.beq x.2 z.2 && eqMerge96 lo [] lit')) := rfl
      rw [he] at h
      by_cases hx : x.2 = OV
      · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true] at h
        obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo [] lit hlo'.2 (by simp [StrictSorted])
          (by simp only [mass_cons] at hmass; omega) h
        have hx0 : iv x = 0 := by unfold iv; rw [hx]; ring
        refine ⟨s1, s2, fun f => by rw [s3 f, lf_cons, hx0]; simp, fun z hz => ?_⟩
        rcases s4 z hz with ⟨u, hu, hu1⟩ | ⟨u, hu, _⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
        · simp at hu
      · rw [show Nat.beq x.2 OV = false from by
            rcases h' : Nat.beq x.2 OV with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') hx, cond_false] at h
        cases lit with
        | nil => simp at h
        | cons z lit' =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨⟨hz1, hz2⟩, hrec⟩ := h
          obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo [] lit' hlo'.2 (by simp [StrictSorted])
            (by simp only [mass_cons] at hmass; omega) hrec
          have hzx : z = x := Prod.ext hz1.symm hz2.symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · unfold StrictSorted
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun c hc => ?_, s1⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
            rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, _⟩
            · rw [hzx, hu1]; exact hlo'.1 u.1 (List.mem_map_of_mem hu)
            · simp at hu
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · rw [hzx]; exact hx
            · exact s2 w hw
          · intro f
            rw [lf_cons, hzx, s3 f, lf_cons]; ring
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact Or.inl ⟨x, List.mem_cons_self, hz1.symm⟩
            · rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, _⟩
              · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
              · simp at hu
    | cons y hi ihhi =>
      have hlo' := List.pairwise_cons.mp hlo
      have hhi' := List.pairwise_cons.mp hhi
      have hxlt : ∀ u ∈ lo, x.1 < u.1 := fun u hu => hlo'.1 u.1 (List.mem_map_of_mem hu)
      have hylt : ∀ u ∈ hi, y.1 < u.1 := fun u hu => hhi'.1 u.1 (List.mem_map_of_mem hu)
      have he : eqMerge96 (x :: lo) (y :: hi) lit =
          cond (Nat.ble x.1 y.1)
            (cond (Nat.beq x.1 y.1)
              (let v := Nat.sub (Nat.add x.2 (Nat.shiftLeft y.2 96)) OV
               cond (Nat.beq v OV) (eqMerge96 lo hi lit)
                 (List.casesOn (motive := fun _ => Bool) lit false
                   (fun z lit' => Nat.beq x.1 z.1 && Nat.beq v z.2 && eqMerge96 lo hi lit')))
              (cond (Nat.beq x.2 OV) (eqMerge96 lo (y :: hi) lit)
                (List.casesOn (motive := fun _ => Bool) lit false
                  (fun z lit' => Nat.beq x.1 z.1 && Nat.beq x.2 z.2 && eqMerge96 lo (y :: hi) lit'))))
            (cond (Nat.beq y.2 OV96) (eqMerge96 (x :: lo) hi lit)
              (List.casesOn (motive := fun _ => Bool) lit false
                (fun z lit' => Nat.beq y.1 z.1 && Nat.beq (Nat.land z.2 mask96) 0 &&
                  Nat.beq y.2 (Nat.shiftRight z.2 96) && eqMerge96 (x :: lo) hi lit'))) := rfl
      rw [he] at h
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true] at h
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true] at h
          dsimp only at h
          set v := Nat.sub (Nat.add x.2 (Nat.shiftLeft y.2 96)) OV
          have hv_iv : (v : ℤ) - OV = iv x + (2 : ℤ) ^ 96 * ivO OV96 y := by
            have hmass_xy : (iv x).natAbs + 2 ^ 96 * (ivO OV96 y).natAbs ≤ OV := by
              simp only [mass_cons, massO_cons, mul_add] at hmass; omega
            have hov : ((OV96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (OV : ℤ) := by rw [← OV96_mul]; push_cast; rfl
            have hsh : Nat.shiftLeft y.2 96 = y.2 * 2 ^ 96 := shl_eq y.2 96
            have hsub : v = x.2 + y.2 * 2 ^ 96 - OV := by show Nat.sub (Nat.add x.2 (Nat.shiftLeft y.2 96)) OV = _; rw [hsh]; rfl
            have hge : OV ≤ x.2 + y.2 * 2 ^ 96 := by
              have h1 : (iv x).natAbs + (2 ^ 96 * (ivO OV96 y).natAbs) ≤ OV := hmass_xy
              unfold iv ivO at h1
              have : (OV : ℤ) ≤ (x.2 : ℤ) + (y.2 : ℤ) * (2 : ℤ) ^ 96 := by omega
              exact_mod_cast this
            rw [hsub, Nat.cast_sub hge]
            push_cast
            unfold iv ivO; linarith
          by_cases hv : v = OV
          · rw [show Nat.beq v OV = true from Nat.beq_eq.mpr hv, cond_true] at h
            obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo hi lit hlo'.2 hhi'.2
              (by simp only [mass_cons, massO_cons, mul_add] at hmass; omega) h
            have hsum0 : iv x + (2 : ℤ) ^ 96 * ivO OV96 y = 0 := by rw [← hv_iv, hv]; ring
            refine ⟨s1, s2, fun f => ?_, fun z hz => ?_⟩
            · rw [s3 f, lf_cons, lfO_cons, ← heq]
              simp only [Int.cast_id]
              linear_combination -hsum0 * f x.1
            · rcases s4 z hz with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
              · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
              · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
          · rw [show Nat.beq v OV = false from by
                rcases h' : Nat.beq v OV with _ | _
                · rfl
                · exact absurd (Nat.beq_eq.mp h') hv, cond_false] at h
            cases lit with
            | nil => simp at h
            | cons z lit' =>
              simp only [Bool.and_eq_true, Nat.beq_eq] at h
              obtain ⟨⟨hz1, hz2⟩, hrec⟩ := h
              obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo hi lit' hlo'.2 hhi'.2
                (by simp only [mass_cons, massO_cons, mul_add] at hmass; omega) hrec
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold StrictSorted
                rw [List.map_cons, List.pairwise_cons]
                refine ⟨fun c hc => ?_, s1⟩
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
                rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
                · rw [← hz1, hu1]; exact hxlt u hu
                · rw [← hz1, heq, hu1]; exact hylt u hu
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw
                · rw [← hz2]; exact hv
                · exact s2 w hw
              · intro f
                rw [lf_cons, s3 f, lf_cons, lfO_cons, ← hz1, ← heq]
                have hziv : iv z = iv x + (2 : ℤ) ^ 96 * ivO OV96 y := by unfold iv; rw [← hz2]; exact hv_iv
                rw [hziv]; simp only [Int.cast_id]; ring
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw
                · exact Or.inl ⟨x, List.mem_cons_self, hz1.symm⟩
                · rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
                  · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
                  · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
        · rw [show Nat.beq x.1 y.1 = false from by
              rcases h' : Nat.beq x.1 y.1 with _ | _
              · rfl
              · exact absurd (Nat.beq_eq.mp h') heq, cond_false] at h
          by_cases hx : x.2 = OV
          · rw [show Nat.beq x.2 OV = true from Nat.beq_eq.mpr hx, cond_true] at h
            obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo (y :: hi) lit hlo'.2 hhi
              (by simp only [mass_cons] at hmass; omega) h
            have hx0 : iv x = 0 := by unfold iv; rw [hx]; ring
            refine ⟨s1, s2, fun f => by rw [s3 f, lf_cons, hx0]; simp, fun z hz => ?_⟩
            rcases s4 z hz with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
            · exact Or.inr ⟨u, hu, hu1⟩
          · rw [show Nat.beq x.2 OV = false from by
                rcases h' : Nat.beq x.2 OV with _ | _
                · rfl
                · exact absurd (Nat.beq_eq.mp h') hx, cond_false] at h
            cases lit with
            | nil => simp at h
            | cons z lit' =>
              simp only [Bool.and_eq_true, Nat.beq_eq] at h
              obtain ⟨⟨hz1, hz2⟩, hrec⟩ := h
              obtain ⟨s1, s2, s3, s4⟩ := eqMerge96_spec lo (y :: hi) lit' hlo'.2 hhi
                (by simp only [mass_cons] at hmass; omega) hrec
              have hzx : z = x := Prod.ext hz1.symm hz2.symm
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold StrictSorted
                rw [List.map_cons, List.pairwise_cons]
                refine ⟨fun c hc => ?_, s1⟩
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
                rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
                · rw [hzx, hu1]; exact hxlt u hu
                · rcases List.mem_cons.mp hu with rfl | hu
                  · rw [hzx, hu1]; omega
                  · rw [hzx, hu1]; have := hylt u hu; omega
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw
                · rw [hzx]; exact hx
                · exact s2 w hw
              · intro f
                rw [lf_cons, hzx, s3 f, lf_cons]; ring
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw
                · exact Or.inl ⟨x, List.mem_cons_self, hz1.symm⟩
                · rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
                  · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
                  · exact Or.inr ⟨u, hu, hu1⟩
      · rw [show Nat.ble x.1 y.1 = false from by
            rcases h' : Nat.ble x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.ble_eq.mp h') hle, cond_false] at h
        by_cases hy : y.2 = OV96
        · rw [show Nat.beq y.2 OV96 = true from Nat.beq_eq.mpr hy, cond_true] at h
          obtain ⟨s1, s2, s3, s4⟩ := ihhi lit hhi'.2
            (by simp only [massO_cons, mul_add] at hmass; omega) h
          have hy0 : ivO OV96 y = 0 := by unfold ivO; rw [hy]; ring
          refine ⟨s1, s2, fun f => by rw [s3 f, lfO_cons, hy0]; ring, fun z hz => ?_⟩
          rcases s4 z hz with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
          · exact Or.inl ⟨u, hu, hu1⟩
          · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
        · rw [show Nat.beq y.2 OV96 = false from by
              rcases h' : Nat.beq y.2 OV96 with _ | _
              · rfl
              · exact absurd (Nat.beq_eq.mp h') hy, cond_false] at h
          cases lit with
          | nil => simp at h
          | cons z lit' =>
            simp only [Bool.and_eq_true, Nat.beq_eq] at h
            obtain ⟨⟨⟨hz1, hzmod⟩, hzdiv⟩, hrec⟩ := h
            obtain ⟨s1, s2, s3, s4⟩ := ihhi lit' hhi'.2
              (by simp only [massO_cons, mul_add] at hmass; omega) hrec
            have hz2 : z.2 = y.2 * 2 ^ 96 := by
              have hm : z.2 % 2 ^ 96 = 0 := by rw [← land_mask96]; exact hzmod
              rw [shr_eq] at hzdiv
              rw [hzdiv]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
            have hznz : z.2 ≠ OV := by
              intro heq
              rw [hz2, ← OV96_mul] at heq
              exact hy (Nat.eq_of_mul_eq_mul_right (by positivity) heq)
            have hziv : iv z = (2 : ℤ) ^ 96 * ivO OV96 y := by
              unfold iv ivO
              have hov : ((OV96 : ℕ) : ℤ) * (2 : ℤ) ^ 96 = (OV : ℤ) := by rw [← OV96_mul]; push_cast; rfl
              have hzm : (z.2 : ℤ) = (y.2 : ℤ) * (2 : ℤ) ^ 96 := by exact_mod_cast hz2
              linarith
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold StrictSorted
              rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun c hc => ?_, s1⟩
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
              rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · rw [← hz1, hu1]; omega
                · rw [← hz1, hu1]; have := hxlt u hu; omega
              · rw [← hz1, hu1]; exact hylt u hu
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw
              · exact hznz
              · exact s2 w hw
            · intro f
              rw [lf_cons, s3 f, lfO_cons, hziv, ← hz1]
              simp only [Int.cast_id]; ring
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw
              · exact Or.inr ⟨y, List.mem_cons_self, hz1.symm⟩
              · rcases s4 w hw with ⟨u, hu, hu1⟩ | ⟨u, hu, hu1⟩
                · exact Or.inl ⟨u, hu, hu1⟩
                · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hu1⟩
theorem locRec_len (mk HA HC : ℕ) (acc : Acc) (tail : List Item) :
    ∀ (sl : List (ℕ × ℕ)) (a p : ℕ), (locRec mk HA HC acc tail sl a p).length ≤ sl.length + tail.length
  | [], _, _ => by simp [locRec]
  | g :: sl, a, p => by
    rw [locRec_cons]
    have ih := locRec_len mk HA HC acc tail sl (a / BWS) (p / BWS)
    cases Nat.beq (vAt acc a p) OV <;> simp only [cond_true, cond_false, List.length_cons] <;> omega
theorem locGroups_len (bc : BConst) (k : ℕ) (slots : List (ℕ × ℕ)) :
    ∀ Xs : List PGroup, (locGroups bc k slots Xs).length ≤ Xs.length ^ 2 * slots.length
  | [] => by simp [locGroups]
  | X :: Ys => by
    have ih := locGroups_len bc k slots Ys
    have hin : ∀ Zs : List PGroup,
        (List.rec (motive := fun _ => List Item) (locGroups bc k slots Ys)
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY bc X Y) slots ih2) Zs).length ≤ Zs.length * slots.length + (locGroups bc k slots Ys).length := by
      intro Zs
      induction Zs with
      | nil => simp
      | cons Z Zs ihZ =>
        set t := List.rec (motive := fun _ => List Item) (locGroups bc k slots Ys)
          (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
            (accXY bc X Y) slots ih2) Zs
        show (locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Z.u)) (Nat.add (uC X.u) (uA Z.u))
          (accXY bc X Z) slots t).length ≤ _
        rw [locItems_eq]
        have h1 := locRec_len (Nat.mul 2 k) (Nat.add (uA X.u) (uC Z.u)) (Nat.add (uC X.u) (uA Z.u))
          (accXY bc X Z) t slots (accXY bc X Z).a (accXY bc X Z).p
        rw [List.length_cons]
        have : (Zs.length + 1) * slots.length = Zs.length * slots.length + slots.length := by ring
        omega
    have h1 : (locGroups bc k slots (X :: Ys)).length ≤
        slots.length + (Ys.length * slots.length + (locGroups bc k slots Ys).length) := by
      set t := List.rec (motive := fun _ => List Item) (locGroups bc k slots Ys)
        (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
          (accXY bc X Y) slots ih2) Ys
      show (locItems k (Nat.add (uA X.u) (uC X.u)) (Nat.add (uC X.u) (uA X.u)) (accXY bc X X) slots t).length ≤ _
      rw [locItems_eq]
      have h2 := locRec_len k (Nat.add (uA X.u) (uC X.u)) (Nat.add (uC X.u) (uA X.u)) (accXY bc X X) t slots
        (accXY bc X X).a (accXY bc X X).p
      have h3 : t.length ≤ Ys.length * slots.length + (locGroups bc k slots Ys).length := hin Ys
      omega
    rw [List.length_cons]
    have : (Ys.length + 1) ^ 2 * slots.length = Ys.length ^ 2 * slots.length + 2 * (Ys.length * slots.length) + slots.length := by ring
    omega
theorem iterO_pw_len' (O : ℕ) : ∀ (k : ℕ) (ls : List (List Item)),
    (∀ l ∈ ls, StrictSorted l) →
    (∀ l ∈ Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k, StrictSorted l) ∧
      ∀ m : ℕ, ls.length ≤ m * 2 ^ k →
        (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k).length ≤ m
  | 0, ls, h => ⟨h, fun m hm => by simpa using hm⟩
  | k + 1, ls, h => by
    obtain ⟨ih1, ih2⟩ := iterO_pw_len' O k ls h
    set cur := Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k
    obtain ⟨p1, p2⟩ := mpO_pw_len O cur none (by simp [optL]) ih1
    refine ⟨p1, fun m hm => ?_⟩
    have hcm : cur.length ≤ 2 * m := by
      have : m * 2 ^ (k + 1) = (2 * m) * 2 ^ k := by ring
      exact ih2 (2 * m) (by omega)
    simp only [optL, Option.elim, List.length_nil] at p2
    show (mpO O cur none).length ≤ m
    omega
theorem msortO_pw (O : ℕ) (l : List Item) (hlen : l.length ≤ 2 ^ 20) : StrictSorted (msortO O l) := by
  obtain ⟨s1, s2⟩ := singles_pw_len l
  obtain ⟨r1, r2⟩ := iterO_pw_len' O 20 (singles l) s1
  rw [msortO_eq]
  exact flat_pw_of_len_le1 _ r1 (r2 1 (by rw [s2, one_mul]; exact hlen))
theorem msort_eq_of_split96 (L lit : List Item) (hm : mass L ≤ OV) (hlen : L.length ≤ 2 ^ 20)
    (h : eqMerge96 (msort (split96 L).1) (dropZeroO OV96 (msortO OV96 (split96 L).2)) lit = true) :
    msort L = lit := by
  obtain ⟨splen, splf, spmass⟩ := split96_spec L
  have hm1 : mass (split96 L).1 ≤ OV := by omega
  have hm2 : massO OV96 (split96 L).2 ≤ OV96 := by
    have : 2 ^ 96 * massO OV96 (split96 L).2 ≤ 2 ^ 96 * OV96 := by
      rw [mul_comm (2 ^ 96) OV96, OV96_mul]; omega
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  obtain ⟨ml1, ml2⟩ := msort_lf (fun _ => (0 : ℤ)) (split96 L).1 hm1
  have hlo_pw : StrictSorted (msort (split96 L).1) := (msort_pw_nz _ (by omega)).1
  have hhi_pw : StrictSorted (dropZeroO OV96 (msortO OV96 (split96 L).2)) :=
    (dropZeroO_pw_nz OV96 _ (msortO_pw OV96 _ (by omega))).1
  have hhi_mass : massO OV96 (dropZeroO OV96 (msortO OV96 (split96 L).2)) ≤ massO OV96 (split96 L).2 := by
    rw [(dropZeroO_lf OV96 (fun _ => 0) _).2]
    exact msortO_mass OV96 _ hm2
  have hcomb_mass : mass (msort (split96 L).1) + 2 ^ 96 * massO OV96 (dropZeroO OV96 (msortO OV96 (split96 L).2)) ≤ OV := by
    have : 2 ^ 96 * massO OV96 (dropZeroO OV96 (msortO OV96 (split96 L).2)) ≤ 2 ^ 96 * massO OV96 (split96 L).2 :=
      Nat.mul_le_mul_left _ hhi_mass
    omega
  obtain ⟨hlit_pw, hlit_nz, hlit_lf, _⟩ := eqMerge96_spec _ _ lit hlo_pw hhi_pw hcomb_mass h
  obtain ⟨hms_pw, hms_nz⟩ := msort_pw_nz L hlen
  refine eq_of_lf_eq hms_pw hms_nz hlit_pw hlit_nz (fun f => ?_)
  rw [(msort_lf f L hm).1, splf f, hlit_lf f, (msort_lf f (split96 L).1 hm1).1,
      (dropZeroO_lf OV96 f _).1, (msortO_lf f _ hm2).1]
theorem locOut_eq_of_s96 (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block) (lit : List Item)
    (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000) (hk : 1 ≤ blk.k) (hk2 : blk.k ≤ 2 ^ 10)
    (hg : ∀ g ∈ blk.groups, LGroupOK blk.n g) (hW : SlotsOK (wslots DL wid Lint blk.mu) (locSlots Gs).length)
    (hlen : blk.groups.length ^ 2 * (locSlots Gs).length ≤ 2 ^ 20)
    (hOV : blk.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) ≤ OV)
    (hs96 : locOutS96Eq DL wid Lint Gs blk lit = true) :
    locOut DL wid Lint Gs blk = lit := by
  unfold locOut
  unfold locOutS96Eq at hs96
  dsimp only at hs96 ⊢
  have hraw_mass : mass (locGroups (bconst blk.n) blk.k (locSlots Gs)
      (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups)) ≤ OV := by
    rw [pwTable_eq, prepGroups_eq]
    exact (locGroups_lf (fun _ => (0 : ℤ)) hn hn2 hk hk2 hW blk.groups hg).2.trans hOV
  have hraw_len : (locGroups (bconst blk.n) blk.k (locSlots Gs)
      (prepGroups (bconst blk.n) (pwTable DL wid Lint blk.mu) blk.groups)).length ≤ 2 ^ 20 := by
    rw [pwTable_eq, prepGroups_eq]
    have h1 := locGroups_len (bconst blk.n) blk.k (locSlots Gs) (blk.groups.map (prepG blk.n (FWt (wslots DL wid Lint blk.mu))))
    rw [List.length_map] at h1
    exact h1.trans hlen
  exact msort_eq_of_split96 _ lit hraw_mass hraw_len hs96
theorem pwTableDiff_eq (DL : ℕ) (wid : List ℕ) :
    pwTableDiff DL wid = range16.map (FWt (wslotsDiff DL wid)) := rfl
theorem locOutDiff_lf {R : Type*} [CommRing R] (f : ℕ → R) (DL : ℕ) (wid : List ℕ) (blk : Block)
    (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000) (hk : 1 ≤ blk.k) (hk2 : blk.k ≤ 2 ^ 10)
    (hg : ∀ g ∈ blk.groups, LGroupOK blk.n g) (hWd : SlotsOK (wslotsDiff DL wid) 1)
    (hOV : blk.groups.length ^ 2 * 2 ^ 937 ≤ OV) :
    lf f (locOutDiff DL wid blk) = (blk.k : R) * LGsum f blk.n (wslotsDiff DL wid) [(0, 0)] blk.groups ∧
      mass (locOutDiff DL wid blk) ≤ blk.groups.length ^ 2 * 2 ^ 937 := by
  obtain ⟨g1, g2⟩ := locGroups_lf f hn hn2 hk hk2 (slots := [(0, 0)]) hWd blk.groups hg
  simp only [List.length_singleton, one_mul] at g2
  show lf f (msort (locGroups (bconst blk.n) blk.k [(0, 0)]
      (prepGroups (bconst blk.n) (pwTableDiff DL wid) blk.groups))) = _ ∧
    mass (msort (locGroups (bconst blk.n) blk.k [(0, 0)]
      (prepGroups (bconst blk.n) (pwTableDiff DL wid) blk.groups))) ≤ _
  rw [pwTableDiff_eq, prepGroups_eq]
  obtain ⟨s1, s2⟩ := msort_lf f _ (g2.trans hOV)
  exact ⟨s1.trans g1, s2.trans g2⟩
theorem wslots_step_mu (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) (hDL : DL % 400 = 0) :
    (wslots DL wid Lint (mu + 1) a b).getD 0 0 =
      (wslots DL wid Lint mu a b).getD 0 0 + (wslotsDiff DL wid a b).getD 0 0 ∧
    ∀ i, (wslots DL wid Lint (mu + 1) a b).getD (i + 1) 0 = (wslots DL wid Lint mu a b).getD (i + 1) 0 := by
  refine ⟨?_, fun _ => rfl⟩
  simp only [wslots, wslotsDiff, List.getD_cons_zero]
  set ka := lget 0 wid a
  set kb := lget 0 wid b
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hDL
  have h1 : Nat.div (Nat.mul DL (Nat.mul (mu + 1) (Nat.mul ka kb))) 400 =
      q * ((mu + 1) * (ka * kb)) := by
    show (DL * ((mu + 1) * (ka * kb))) / 400 = _
    rw [hq, mul_assoc]; exact Nat.mul_div_right _ (by decide)
  have h2 : Nat.div (Nat.mul DL (Nat.mul mu (Nat.mul ka kb))) 400 = q * (mu * (ka * kb)) := by
    show (DL * (mu * (ka * kb))) / 400 = _
    rw [hq, mul_assoc]; exact Nat.mul_div_right _ (by decide)
  have h3 : Nat.div (Nat.mul DL (Nat.mul ka kb)) 400 = q * (ka * kb) := by
    show (DL * (ka * kb)) / 400 = _
    rw [hq, mul_assoc]; exact Nat.mul_div_right _ (by decide)
  rw [h1, h2, h3]
  show ((Nat.div (Nat.mul DL (Nat.mul 20 (Nat.min ka kb))) 400 : ℕ) : ℤ) -
      ((q * ((mu + 1) * (ka * kb)) : ℕ) : ℤ) - lget 0 (lget [] (lget [] Lint a) b) 0 -
      lget 0 (lget [] (lget [] Lint b) a) 0 =
    ((Nat.div (Nat.mul DL (Nat.mul 20 (Nat.min ka kb))) 400 : ℕ) : ℤ) -
      ((q * (mu * (ka * kb)) : ℕ) : ℤ) - lget 0 (lget [] (lget [] Lint a) b) 0 -
      lget 0 (lget [] (lget [] Lint b) a) 0 + -((q * (ka * kb) : ℕ) : ℤ)
  push_cast; ring
theorem locT_step_mu (f : ℕ → ℤ) (n : ℕ) (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ)))
    (Gs : List ℕ) (mu : ℕ) (hDL : DL % 400 = 0) (r s : LRow) :
    locT f n (wslots DL wid Lint (mu + 1)) (locSlots Gs) r s =
      locT f n (wslots DL wid Lint mu) (locSlots Gs) r s +
      locT f n (wslotsDiff DL wid) [(0, 0)] r s := by
  obtain ⟨h0, hsucc⟩ := wslots_step_mu DL wid Lint mu r.w s.w hDL
  unfold locT
  have hlen : (locSlots Gs).length = (Gs.map (fun G => (Nat.pow 257 G, 0)) ++ Gs.map (fun G => (0, Nat.pow 257 G))).length + 1 := by
    simp [locSlots]
  rw [hlen, sum_range_succ', sum_range_succ', List.length_singleton, sum_range_one]
  have hrest : ∑ x ∈ range (Gs.map (fun G => (Nat.pow 257 G, 0)) ++ Gs.map (fun G => (0, Nat.pow 257 G))).length,
      (wslots DL wid Lint (mu + 1) r.w s.w).getD (x + 1) 0 *
        f (pc (((locSlots Gs).getD (x + 1) (0, 0)).1 + (uA r.u + uC s.u))
              (((locSlots Gs).getD (x + 1) (0, 0)).2 + (uC r.u + uA s.u))) =
    ∑ x ∈ range (Gs.map (fun G => (Nat.pow 257 G, 0)) ++ Gs.map (fun G => (0, Nat.pow 257 G))).length,
      (wslots DL wid Lint mu r.w s.w).getD (x + 1) 0 *
        f (pc (((locSlots Gs).getD (x + 1) (0, 0)).1 + (uA r.u + uC s.u))
              (((locSlots Gs).getD (x + 1) (0, 0)).2 + (uC r.u + uA s.u))) := by
    refine sum_congr rfl fun x _ => ?_
    rw [hsucc x]
  simp only [Int.cast_id] at hrest ⊢
  rw [hrest, h0]
  have hsl0 : (locSlots Gs).getD 0 (0, 0) = (0, 0) := rfl
  have hsg0 : ([(0, 0)] : List (ℕ × ℕ)).getD 0 (0, 0) = (0, 0) := rfl
  rw [hsl0, hsg0]
  ring
theorem TTp_step_mu (f : ℕ → ℤ) (n : ℕ) (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ)))
    (Gs : List ℕ) (mu : ℕ) (hDL : DL % 400 = 0) (gX gY : Group) :
    TTp f n (wslots DL wid Lint (mu + 1)) (locSlots Gs) gX gY =
      TTp f n (wslots DL wid Lint mu) (locSlots Gs) gX gY +
      TTp f n (wslotsDiff DL wid) [(0, 0)] gX gY := by
  unfold TTp
  have hin : ∀ r : LRow,
      ((rowsG gY).map fun s => locT f n (wslots DL wid Lint (mu + 1)) (locSlots Gs) r s).sum =
      ((rowsG gY).map fun s => locT f n (wslots DL wid Lint mu) (locSlots Gs) r s).sum +
      ((rowsG gY).map fun s => locT f n (wslotsDiff DL wid) [(0, 0)] r s).sum := fun r => by
    rw [← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun s _ => locT_step_mu f n DL wid Lint Gs mu hDL r s
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun r _ => hin r
theorem LGsum_step_mu (f : ℕ → ℤ) (n : ℕ) (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ)))
    (Gs : List ℕ) (mu : ℕ) (hDL : DL % 400 = 0) : ∀ gs : List Group,
    LGsum f n (wslots DL wid Lint (mu + 1)) (locSlots Gs) gs =
      LGsum f n (wslots DL wid Lint mu) (locSlots Gs) gs +
      LGsum f n (wslotsDiff DL wid) [(0, 0)] gs
  | [] => by simp [LGsum]
  | X :: Ys => by
    simp only [LGsum]
    rw [TTp_step_mu f n DL wid Lint Gs mu hDL X X, LGsum_step_mu f n DL wid Lint Gs mu hDL Ys]
    have hYs : (Ys.map fun Y => 2 * TTp f n (wslots DL wid Lint (mu + 1)) (locSlots Gs) X Y).sum =
        (Ys.map fun Y => 2 * TTp f n (wslots DL wid Lint mu) (locSlots Gs) X Y).sum +
        (Ys.map fun Y => 2 * TTp f n (wslotsDiff DL wid) [(0, 0)] X Y).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun Y _ => ?_
      rw [TTp_step_mu f n DL wid Lint Gs mu hDL X Y]; ring
    rw [hYs]; ring
theorem locOut_step_mu (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk2 blk3 : Block)
    (hn : blk2.n = blk3.n) (hk : blk2.k = blk3.k) (hg_eq : blk2.groups = blk3.groups) (hmu : blk3.mu = blk2.mu + 1)
    (hDL : DL % 400 = 0)
    (hn1 : 1 ≤ blk2.n) (hn2 : blk2.n ≤ 1000) (hk1 : 1 ≤ blk2.k) (hk2 : blk2.k ≤ 2 ^ 10)
    (hg : ∀ g ∈ blk2.groups, LGroupOK blk2.n g)
    (hW2 : SlotsOK (wslots DL wid Lint blk2.mu) (locSlots Gs).length)
    (hW3 : SlotsOK (wslots DL wid Lint blk3.mu) (locSlots Gs).length)
    (hWd : SlotsOK (wslotsDiff DL wid) 1)
    (hlen : blk2.groups.length ^ 2 * (locSlots Gs).length ≤ 2 ^ 20)
    (hOV : 2 * (blk2.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937)) ≤ OV) :
    locOut DL wid Lint Gs blk3 = dropZero (merge (locOut DL wid Lint Gs blk2) (locOutDiff DL wid blk2)) := by
  have h1sl : 1 ≤ (locSlots Gs).length := by simp [locSlots]
  have hOV1 : blk2.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) ≤ OV := by omega
  have hOVd : blk2.groups.length ^ 2 * 2 ^ 937 ≤ OV := by
    have : blk2.groups.length ^ 2 * 2 ^ 937 ≤ blk2.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1sl)
    omega
  have h3_pw : StrictSorted (locOut DL wid Lint Gs blk3) ∧ ∀ x ∈ locOut DL wid Lint Gs blk3, x.2 ≠ OV := by
    unfold locOut; dsimp only
    rw [pwTable_eq, prepGroups_eq]
    have hl := locGroups_len (bconst blk3.n) blk3.k (locSlots Gs) (blk3.groups.map (prepG blk3.n (FWt (wslots DL wid Lint blk3.mu))))
    rw [List.length_map] at hl
    have hl' : (locGroups (bconst blk3.n) blk3.k (locSlots Gs)
        (blk3.groups.map (prepG blk3.n (FWt (wslots DL wid Lint blk3.mu))))).length ≤
        blk2.groups.length ^ 2 * (locSlots Gs).length := by rw [hg_eq]; exact hl
    exact msort_pw_nz _ (hl'.trans hlen)
  have h2_pw : StrictSorted (locOut DL wid Lint Gs blk2) := by
    unfold locOut; dsimp only
    rw [pwTable_eq, prepGroups_eq]
    have hl := locGroups_len (bconst blk2.n) blk2.k (locSlots Gs) (blk2.groups.map (prepG blk2.n (FWt (wslots DL wid Lint blk2.mu))))
    rw [List.length_map] at hl
    exact (msort_pw_nz _ (hl.trans hlen)).1
  have hd_pw : StrictSorted (locOutDiff DL wid blk2) := by
    unfold locOutDiff; dsimp only
    rw [pwTableDiff_eq, prepGroups_eq]
    have hl := locGroups_len (bconst blk2.n) blk2.k [(0, 0)] (blk2.groups.map (prepG blk2.n (FWt (wslotsDiff DL wid))))
    rw [List.length_map, List.length_singleton, mul_one] at hl
    have : blk2.groups.length ^ 2 ≤ blk2.groups.length ^ 2 * (locSlots Gs).length := Nat.le_mul_of_pos_right _ h1sl
    exact (msort_pw_nz _ (hl.trans (this.trans hlen))).1
  have hr_pw := dropZero_pw_nz _ (merge_pairwise _ _ h2_pw hd_pw)
  have hm2 := (locOut_lf (fun _ => (0 : ℤ)) DL wid Lint Gs blk2 hn1 hn2 hk1 hk2 hg hW2 hOV1).2
  have hmd := (locOutDiff_lf (fun _ => (0 : ℤ)) DL wid blk2 hn1 hn2 hk1 hk2 hg hWd hOVd).2
  have hmsum : mass (locOut DL wid Lint Gs blk2) + mass (locOutDiff DL wid blk2) ≤ OV := by
    have : blk2.groups.length ^ 2 * 2 ^ 937 ≤ blk2.groups.length ^ 2 * ((locSlots Gs).length * 2 ^ 937) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1sl)
    omega
  refine eq_of_lf_eq h3_pw.1 h3_pw.2 hr_pw.1 hr_pw.2 (fun f => ?_)
  have hlf3 := (locOut_lf f DL wid Lint Gs blk3 (hn ▸ hn1) (hn ▸ hn2) (hk ▸ hk1) (hk ▸ hk2)
    (hg_eq ▸ hn ▸ hg) hW3 (hg_eq ▸ hOV1)).1
  have hlf2 := (locOut_lf f DL wid Lint Gs blk2 hn1 hn2 hk1 hk2 hg hW2 hOV1).1
  have hlfd := (locOutDiff_lf f DL wid blk2 hn1 hn2 hk1 hk2 hg hWd hOVd).1
  rw [(dropZero_lf f _).1, (merge_lf f _ _ hmsum).1, hlf3, hlf2, hlfd, ← hn, ← hk, ← hg_eq, hmu,
      LGsum_step_mu f blk2.n DL wid Lint Gs blk2.mu hDL blk2.groups]
  ring
def lintLenOK (Lint : List (List (List ℤ))) (ng : ℕ) : Bool :=
  range16.all fun a => range16.all fun b => Nat.beq (lget [] (lget [] Lint a) b).length (Nat.add ng 1)
theorem slotsOK_abs_local : ∀ l : List ℤ, slotsOK l = true → ∀ w ∈ l, |w| < 2 ^ 840
  | [], _, _, h => by simp at h
  | v :: l, h, w, hw => by
    simp only [slotsOK, Bool.and_eq_true, Nat.blt_eq, wB_eq] at h
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [Int.abs_eq_natAbs]; exact_mod_cast h.1
    · exact slotsOK_abs_local l h.2 w hw
theorem slotsOK_of_pwOK_len (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (mu : ℕ)
    (hp : pwOK DL wid Lint mu = true) (hl : lintLenOK Lint Gs.length = true) :
    SlotsOK (wslots DL wid Lint mu) (locSlots Gs).length := by
  intro a ha b hb
  unfold lintLenOK at hl
  rw [List.all_eq_true] at hl
  have hla := hl a (by rw [range16_eq]; exact List.mem_range.mpr ha)
  rw [List.all_eq_true] at hla
  have hlab : (lget [] (lget [] Lint a) b).length = Gs.length + 1 :=
    Nat.beq_eq.mp (hla b (by rw [range16_eq]; exact List.mem_range.mpr hb))
  have hlb := hl b (by rw [range16_eq]; exact List.mem_range.mpr hb)
  rw [List.all_eq_true] at hlb
  have hlba : (lget [] (lget [] Lint b) a).length = Gs.length + 1 :=
    Nat.beq_eq.mp (hlb a (by rw [range16_eq]; exact List.mem_range.mpr ha))
  have hneg : ∀ xs : List ℤ, (negL xs).length = xs.length := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [negL, ih]
  refine ⟨?_, ?_⟩
  · simp only [wslots, locSlots, List.length_cons, List.length_append, hneg, List.length_drop, List.length_map,
      hlab, hlba]
    omega
  · unfold pwOK at hp
    rw [List.all_eq_true] at hp
    have hpa := hp a (by rw [range16_eq]; exact List.mem_range.mpr ha)
    rw [List.all_eq_true] at hpa
    exact slotsOK_abs_local _ (hpa b (by rw [range16_eq]; exact List.mem_range.mpr hb))
theorem slotsOK_diff_of_pwOKDiff (DL : ℕ) (wid : List ℕ) (hp : pwOKDiff DL wid = true) :
    SlotsOK (wslotsDiff DL wid) 1 := by
  intro a ha b hb
  refine ⟨rfl, ?_⟩
  unfold pwOKDiff at hp
  rw [List.all_eq_true] at hp
  have hpa := hp a (by rw [range16_eq]; exact List.mem_range.mpr ha)
  rw [List.all_eq_true] at hpa
  exact slotsOK_abs_local _ (hpa b (by rw [range16_eq]; exact List.mem_range.mpr hb))
end Distinct67.MarkedPF.LB
end Src_Distinct67_MarkedPF_SoundLoc
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

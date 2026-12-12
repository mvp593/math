/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part55
section Src_Distinct67_WPF_SoundLoc
open Finset
namespace Distinct67.WPF.LB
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
end Distinct67.WPF.LB
end Src_Distinct67_WPF_SoundLoc
section Src_Distinct67_WPF_SoundBlock
open Finset MvPolynomial Matrix
noncomputable section
namespace Distinct67.WPF.LB
attribute [local irreducible] PM OV OZ
set_option exponentiation.threshold 2000
structure LocExtra (ce : Cert) : Prop where
  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k
  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1
  bq : ce.bq < ce.coords.length
  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)).sum ≤ OV
variable (ce : Cert) (bd : Base)
theorem check_facts_blk (hc : check ce = true) :
    ce.blocks.all (blockOK ce) = true ∧ ce.S % ce.Smom = 0 ∧ ce.S % ce.Sloc = 0 ∧
      corrOK (Tsc ce) ce.lam ce.sig ce.cq = true ∧ ce.cq.length = ce.coords.length ∧ ce.lam.length = 3 := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.2,
    Nat.eq_of_beq_eq_true h.1.2⟩
theorem blockOK_mom {b : Block} (h : blockOK ce b = true) (hm : isMom b = true) :
    1 ≤ b.n ∧ ∀ g ∈ b.groups ++ b.rest, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.rows.length = 1 ∧
      g.u.length ≤ 2 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    refine ⟨h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h.1.1 g hg
    exact ⟨h1, h2, h4⟩
  · simp [isMom] at hm
theorem blockOK_loc {b : Block} (h : blockOK ce b = true) (hl : isLoc b = true) :
    b.rest = [] ∧ pwOK ce.DL ce.wid ce.Lint b.mu = true ∧ 1 ≤ b.n ∧
      ∀ g ∈ b.groups, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.u.length = 1 ∧ g.lo + g.rows.length ≤ 20 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq, List.isEmpty_iff] at h
    refine ⟨h.2.1, h.2.2, h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.1.1 g (List.mem_append_left _ hg)
    exact ⟨h1, h2, h3⟩
theorem valAt_cons (x : Item) (l : List Item) (n : ℕ) :
    valAt (x :: l) n = (if x.1 = n then iv x else 0) + valAt l n := by
  unfold valAt
  rw [List.filter_cons]
  by_cases h : x.1 = n
  · simp [h]
  · simp [h]
theorem valAt_sum (S : Finset ℕ) (g : ℕ → ℝ) :
    ∀ l : List Item, (∀ x ∈ l, x.1 ∈ S) → ∑ n ∈ S, (valAt l n : ℝ) * g n = lf g l
  | [], _ => by simp [valAt]
  | x :: l, h => by
    rw [lf_cons, ← valAt_sum S g l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [valAt_cons, Int.cast_add, add_mul, sum_add_distrib]
    congr 1
    have : ∀ n ∈ S, ((if x.1 = n then iv x else 0 : ℤ) : ℝ) * g n = if x.1 = n then (iv x : ℝ) * g n else 0 :=
      fun n _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, if_pos (h x List.mem_cons_self)]
theorem corrAt_cons (c : ℕ) (n : ℕ) (e : CPE) (l : List CPE) :
    ((e :: l).filter fun e => e.code = n).map (kOf c) =
      if e.code = n then kOf c e :: (l.filter fun e => e.code = n).map (kOf c)
      else (l.filter fun e => e.code = n).map (kOf c) := by
  rw [List.filter_cons]
  by_cases h : e.code = n <;> simp [h]
theorem corrAt_sum (S : Finset ℕ) (c : ℕ) (g : ℕ → ℝ) (hS : ∀ e ∈ cpsC ce, e.code ∈ S) :
    ∑ n ∈ S, (corrAt ce c n : ℝ) * g n = ((cpsC ce).map fun e => (kOf c e : ℝ) * g e.code).sum := by
  unfold corrAt
  generalize cpsC ce = l at hS
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun y hy => hS y (List.mem_cons_of_mem _ hy)]
    have : ∀ n ∈ S, ((((e :: l).filter fun e => e.code = n).map (kOf c)).sum : ℝ) * g n =
        (if e.code = n then (kOf c e : ℝ) * g n else 0) +
          ((((l.filter fun e => e.code = n).map (kOf c)).sum : ℤ) : ℝ) * g n := by
      intro n _
      rw [corrAt_cons]
      split_ifs <;> simp [add_mul]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq, if_pos (hS e List.mem_cons_self)]
theorem selOuts_map (c : ℕ) (l : Bool) (F : Block → List Item) :
    ∀ bs : List Block, selOuts c l bs (bs.map F) = (bs.filter (selB c l)).map F
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.filter_cons]
    simp only [selOuts]
    by_cases h : selB c l b = true
    · rw [if_pos h, if_pos h, selOuts_map c l F bs, List.map_cons]
    · rw [if_neg h, if_neg h, selOuts_map c l F bs]
theorem lfs_map {R : Type*} [CommRing R] (g : ℕ → R) (F : Block → List Item) (bs : List Block) :
    lfs g (bs.map F) = (bs.map fun b => lf g (F b)).sum := by
  unfold lfs; rw [List.map_map]; rfl
def bndB (b : Block) : ℕ := ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)
theorem locSlots_length (Gs : List ℕ) : (locSlots Gs).length = 2 * Gs.length + 1 := by
  simp [locSlots]; ring
theorem lget_eq_getD {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by rw [List.getD_cons_succ, ← lget_eq_getD d l k]; rfl
theorem lget_mem {α : Type} (d : α) {l : List α} {k : ℕ} (h : k < l.length) : lget d l k ∈ l := by
  rw [lget_eq_getD, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem slotsOK_abs : ∀ l : List ℤ, slotsOK l = true → ∀ v ∈ l, |v| < 2 ^ 840
  | [], _ => by simp
  | v :: l, h => by
    simp only [slotsOK, Bool.and_eq_true, Nat.blt_eq, wB_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have : (w.natAbs : ℤ) < 2 ^ 840 := by exact_mod_cast h.1
      rwa [Int.natCast_natAbs] at this
    · exact slotsOK_abs l h.2 w hw
theorem negL_length : ∀ l : List ℤ, (negL l).length = l.length
  | [] => rfl
  | _ :: l => by simp [negL, negL_length l]
theorem Lint_len (hs : StructOK ce) {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    (lget [] (lget [] ce.Lint a) b).length = ce.Gs.length + 1 := by
  obtain ⟨-, -, -, -, hL, hr⟩ := hs.win
  have h1 := lget_mem [] (show a < ce.Lint.length by rw [hL]; exact ha)
  obtain ⟨hr1, hr2⟩ := hr _ h1
  exact hr2 _ (lget_mem [] (show b < (lget [] ce.Lint a).length by rw [hr1]; exact hb))
theorem wslots_length (hs : StructOK ce) (mu : ℕ) {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    (wslots ce.DL ce.wid ce.Lint mu a b).length = (locSlots ce.Gs).length := by
  simp only [wslots, List.length_cons, List.length_append, negL_length, List.length_drop, Lint_len ce hs ha hb,
    Lint_len ce hs hb ha, locSlots_length]
  omega
theorem slotsOK_of (hs : StructOK ce) {mu : ℕ} (hp : pwOK ce.DL ce.wid ce.Lint mu = true) :
    SlotsOK (wslots ce.DL ce.wid ce.Lint mu) (locSlots ce.Gs).length := by
  intro a ha b hb
  refine ⟨wslots_length ce hs mu ha hb, ?_⟩
  unfold pwOK at hp
  rw [List.all_eq_true] at hp
  have hpa := hp a (by rw [range16_eq]; exact List.mem_range.mpr ha)
  rw [List.all_eq_true] at hpa
  exact slotsOK_abs _ (hpa b (by rw [range16_eq]; exact List.mem_range.mpr hb))
theorem blockOut_of_mom {b : Block} (hm : isMom b = true) : blockOut ce b = momOut b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · rfl
  · simp [isMom] at hm
theorem blockOut_of_loc {b : Block} (hl : isLoc b = true) :
    blockOut ce b = locOut ce.DL ce.wid ce.Lint ce.Gs b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · rfl
theorem isMom_or_isLoc (b : Block) : isMom b = true ∨ isLoc b = true := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · left; rfl
  · right; rfl
theorem bndB_le (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks) : bndB ce b ≤ OV := by
  refine le_trans ?_ hx.tot
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
section
variable {R : Type*} [CommRing R] (g : ℕ → R)
theorem blockOut_mom (hc : check ce = true) (hs : StructOK ce) {b : Block} (hb : b ∈ ce.blocks)
    (hm : isMom b = true) :
    lf g (blockOut ce b) = TL g b.n b.k ((b.groups ++ b.rest).map mrow) ∧ mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨-, hg⟩ := blockOK_mom ce hbk hm
  obtain ⟨hn, hn2, hlo, hOV⟩ := hs.mom b hb hm
  rw [blockOut_of_mom ce hm]
  have hg' : ∀ g ∈ b.groups ++ b.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK b.n (mrow g) := by
    intro gr hgr
    obtain ⟨h1, h2, h3⟩ := hg gr hgr
    refine ⟨hlo gr hgr, h2, ?_, h3⟩
    show rowOK b.n (gr.rows.headD 0) = true
    match hr : gr.rows, h2 with
    | [A], _ => exact h1 A (by rw [hr]; exact List.mem_singleton_self A)
  obtain ⟨h1, h2⟩ := momOut_lf (f := g) b hn hn2 hg' hOV
  refine ⟨h1, h2.trans ?_⟩
  unfold bndB
  calc (b.groups ++ b.rest).length ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤
      ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
theorem blockOut_loc (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks)
    (hl : isLoc b = true) :
    lf g (blockOut ce b) = (b.k : R) * LGsum g b.n (wslots ce.DL ce.wid ce.Lint b.mu) (locSlots ce.Gs) b.groups ∧
      mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨hrest, hpw, -, hg⟩ := blockOK_loc ce hbk hl
  obtain ⟨hn, hn2, -, hk2, -⟩ := hs.loc b hb hl
  rw [blockOut_of_loc ce hl]
  have hbnd : b.groups.length ^ 2 * ((locSlots ce.Gs).length * 2 ^ 937) ≤ bndB ce b := by
    unfold bndB
    rw [hrest, List.append_nil, locSlots_length]
    calc b.groups.length ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 937) ≤
        (b.groups.length + 1) ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 937) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h1, h2⟩ := locOut_lf (f := g) ce.DL ce.wid ce.Lint ce.Gs b hn hn2 (hx.locK b hb hl) hk2
    (fun gr hgr => ⟨(hg gr hgr).2.2, (hg gr hgr).1⟩) (slotsOK_of ce hs hpw) (hbnd.trans (bndB_le ce hx hb))
  exact ⟨h1, h2.trans hbnd⟩
end
theorem masss_outs (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) : masss (outsC ce) ≤ OV := by
  refine le_trans ?_ hx.tot
  unfold masss outsC
  rw [List.map_map]
  refine List.sum_le_sum fun b hb => ?_
  rcases isMom_or_isLoc b with h | h
  · exact (blockOut_mom ce (g := fun _ => (0 : ℤ)) hc hs hb h).2
  · exact (blockOut_loc ce (g := fun _ => (0 : ℤ)) hc hs hx hb h).2
theorem lf_classList (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : ℕ) (l : Bool)
    {R : Type*} [CommRing R] (g : ℕ → R) :
    lf g (classList c l ce.blocks (outsC ce)) =
      ((ce.blocks.filter (selB c l)).map fun b => lf g (blockOut ce b)).sum := by
  rw [(classList_lf g c l ce.blocks (outsC ce) (masss_outs ce hc hs hx)).1, outsC, selOuts_map, lfs_map]
theorem fin_DSum {α : Type*} {R : Type*} [CommRing R] (L : List α) (F : α → α → R) :
    ∑ i : Fin L.length, ∑ l : Fin L.length, F (L.get i) (L.get l) = DSum F L L := by
  simp only [List.get_eq_getElem]
  unfold DSum
  rw [← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_fun_getElem]
theorem DSum_map {α β : Type*} {R : Type*} [CommRing R] (F : β → β → R) (h : α → β) (L : List α) :
    DSum F (L.map h) (L.map h) = DSum (fun p q => F (h p) (h q)) L L := by
  unfold DSum; simp only [List.map_map]; rfl
theorem DSum_mul {α : Type*} {R : Type*} [CommRing R] (a : R) (F : α → α → R) (L : List α) :
    DSum (fun p q => a * F p q) L L = a * DSum F L L := by
  unfold DSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.sum_map_mul_left]
theorem DSum_congr {α : Type*} {R : Type*} [CommRing R] {F F' : α → α → R} {L : List α}
    (h : ∀ p ∈ L, ∀ q ∈ L, F p q = F' p q) : DSum F L L = DSum F' L L := by
  unfold DSum
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  exact List.map_congr_left fun q hq => h p hp q hq
theorem fin_zip_sum {α β : Type} {R : Type*} [AddCommMonoid R] (d : β) (F : α → β → R) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      ∑ a : Fin xs.length, F (xs.get a) (lget d ys a) = ((xs.zip ys).map fun p => F p.1 p.2).sum
  | [], _, _ => by simp [Finset.univ_eq_empty]
  | x :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    show ∑ a : Fin (xs.length + 1), F ((x :: xs).get a) (lget d (y :: ys) a) = _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := fin_zip_sum d F xs ys h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ← ih]
    rfl
theorem zipIdx_map_fst {α β : Type*} (G : α → β) : ∀ (bs : List α) (k : ℕ),
    (bs.zipIdx k).map (fun bi => G bi.1) = bs.map G
  | [], _ => rfl
  | b :: bs, k => by rw [List.zipIdx_cons, List.map_cons, zipIdx_map_fst G bs (k + 1), List.map_cons]
theorem sum_map_ite_filter {α : Type*} {R : Type*} [AddCommMonoid R] (P : α → Bool) (F : α → R) :
    ∀ bs : List α, (bs.map fun b => if P b = true then F b else 0).sum = ((bs.filter P).map F).sum
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.sum_cons, List.filter_cons, sum_map_ite_filter P F bs]
    by_cases h : P b = true
    · simp [h]
    · simp [h]
theorem DSum_zipIdx {γ : Type*} {R : Type*} [CommRing R] (F : γ → γ → R) (key : γ → ℕ)
    (rowsOf : Block × ℕ → List γ) (hrow : ∀ bi, ∀ r ∈ rowsOf bi, key r = bi.2)
    (hF : ∀ r s, key r ≠ key s → F r s = 0) : ∀ (bs : List Block) (k : ℕ),
      DSum F ((bs.zipIdx k).flatMap rowsOf) ((bs.zipIdx k).flatMap rowsOf) =
        ((bs.zipIdx k).map fun bi => DSum F (rowsOf bi) (rowsOf bi)).sum
  | [], _ => by simp [DSum]
  | b :: bs, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, DSum_append, DSum_zipIdx F key rowsOf hrow hF bs (k + 1),
      List.map_cons, List.sum_cons]
    have hkey : ∀ s ∈ (bs.zipIdx (k + 1)).flatMap rowsOf, k + 1 ≤ key s := by
      intro s hs
      obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
      rw [hrow bi s hs]
      obtain ⟨x, i⟩ := bi
      exact (List.mem_zipIdx hbi).1
    have h1 : DSum F (rowsOf (b, k)) ((bs.zipIdx (k + 1)).flatMap rowsOf) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact hF r s (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    have h2 : DSum F ((bs.zipIdx (k + 1)).flatMap rowsOf) (rowsOf (b, k)) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact hF s r (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    rw [h1, h2]; ring
theorem sum_fin_lt (n : ℕ) (hn : n ≤ 1000) (H : ℕ → ℝ) :
    ∑ d : Fin 1000, (if (d : ℕ) < n then H d else 0) = ∑ d ∈ range n, H d := by
  rw [Fin.sum_univ_eq_sum_range (fun d => if d < n then H d else 0) 1000,
    show 1000 = n + (1000 - n) by omega, sum_range_add]
  rw [sum_congr rfl fun d hd => if_pos (mem_range.mp hd)]
  rw [sum_congr rfl fun d _ => if_neg (by omega : ¬ n + d < n), sum_const_zero, add_zero]
theorem uVec_sum (hSm : 0 < ce.Smom) (r r' : URow) (hbi : r.bi < ce.blocks.length) (hn : r.n ≤ 1000)
    (hk : r.k = r'.k) (hnn : r.n = r'.n) :
    ∑ x, uVec ce r x * uVec ce r' x = if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0 := by
  have hq : (0 : ℝ) ≤ r.k / ce.Smom := by positivity
  have e : ∀ x : Fin ce.blocks.length × Fin 1000, uVec ce r x * uVec ce r' x =
      if (x.1 : ℕ) = r.bi then (if r.bi = r'.bi then
        (if (x.2 : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 x.2 * fint r'.r.2 x.2) else 0) else 0) else 0 := by
    intro x
    unfold uVec
    rw [← hk, ← hnn]
    by_cases h1 : (x.1 : ℕ) = r.bi
    · rw [if_pos h1]
      by_cases h2 : r.bi = r'.bi
      · rw [if_pos h2]
        by_cases h3 : (x.2 : ℕ) < r.n
        · rw [if_pos (show (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n from ⟨h1, h3⟩),
            if_pos (show (x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n from ⟨h1.trans h2, h3⟩), if_pos h3]
          have := Real.mul_self_sqrt hq
          calc √(↑r.k / ↑ce.Smom) * ↑(fint r.r.2 ↑x.2) * (√(↑r.k / ↑ce.Smom) * ↑(fint r'.r.2 ↑x.2)) =
              (√(↑r.k / ↑ce.Smom) * √(↑r.k / ↑ce.Smom)) * (↑(fint r.r.2 ↑x.2) * ↑(fint r'.r.2 ↑x.2)) := by ring
            _ = _ := by rw [this]
        · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h3 h.2), if_neg h3, zero_mul]
      · rw [if_neg h2, if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n) from fun h => h2 (h1.symm.trans h.1)),
          mul_zero]
    · rw [if_neg h1, if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h1 h.1), zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [e]
  have e2 : ∀ a : Fin ce.blocks.length, (∑ y : Fin 1000, if (a : ℕ) = r.bi then (if r.bi = r'.bi then
      (if (y : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y) else 0) else 0) else 0) =
      if (a : ℕ) = r.bi then (if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0 := by
    intro a
    split_ifs
    · rw [sum_fin_lt r.n hn (fun y => (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y)), ← Finset.mul_sum, zint]
      push_cast; rfl
    · simp
    · simp
  simp only [e2]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a = r.bi then (if r.bi = r'.bi then
    (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0) ce.blocks.length, sum_ite_eq',
    if_pos (mem_range.mpr hbi)]
theorem uVec_sum_ne (r r' : URow) (h : r.bi ≠ r'.bi) : ∑ x, uVec ce r x * uVec ce r' x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold uVec
  by_cases h1 : (x.1 : ℕ) = r.bi
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r'.n) from fun h' => h (h1.symm.trans h'.1)), mul_zero]
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h' => h1 h'.1), zero_mul]
def rowsOfC (c : ℕ) (bi : Block × ℕ) : List URow :=
  if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
  else []
theorem uRows_eq (c : ℕ) : uRows ce c = (ce.blocks.tail.zipIdx 1).flatMap (rowsOfC c) := by
  unfold uRows rowsOfC
  rcases ce.blocks with _ | ⟨b, bs⟩
  · rfl
  · rw [List.zipIdx_cons, List.drop_one, List.tail_cons, List.tail_cons]
theorem selB_false (c : ℕ) (b : Block) : selB c false b = true ↔ (b.cls = c ∧ isMom b = true) := by
  unfold selB isMom
  simp [Nat.beq_eq]
theorem selB_true (c : ℕ) (b : Block) : selB c true b = true ↔ (b.cls = c ∧ isLoc b = true) := by
  unfold selB isLoc
  simp [Nat.beq_eq]
theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {k : ℕ} {bi : α × ℕ} (h : bi ∈ l.zipIdx k) : bi.1 ∈ l := by
  obtain ⟨x, i⟩ := bi
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
  rw [h3]; exact List.getElem_mem _
theorem uRows_small (hs : StructOK ce) (c : ℕ) :
    ∀ r ∈ uRows ce c, ∀ t ∈ r.r.1, Small dB t.A ∧ Small dB t.C := by
  intro r hr t ht
  rw [uRows_eq] at hr
  obtain ⟨bi, hbi, hr⟩ := List.mem_flatMap.mp hr
  unfold rowsOfC at hr
  split_ifs at hr with hsel
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact hs.codes.1 bi.1 (List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)) g hg t ht
  · simp at hr
theorem Zu_eq (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (1 / ce.Smom : ℝ) * ((ce.blocks.tail.filter (selB c false)).map fun b =>
        TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow)).sum := by
  have hSm : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hsm := uRows_small ce hs c
  have e1 : ∀ i l : Fin (uRows ce c).length, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1)
        ((uRows ce c).get i) ((uRows ce c).get l) := by
    intro i l
    show (∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x) *
      FPoly.expand (ι c) (FPoly.re (uP ((uRows ce c).get i).r.1 * FPoly.conj (uP ((uRows ce c).get l).r.1))) = _
    rw [expand_uEntry (ι c) _ _ (hsm _ (List.get_mem _ _)) (hsm _ (List.get_mem _ _))]
  simp only [e1]
  rw [fin_DSum (uRows ce c) (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1), uRows_eq,
    DSum_zipIdx _ URow.bi (rowsOfC c) (fun bi r hr => by
      unfold rowsOfC at hr
      split_ifs at hr
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr; rfl
      · simp at hr)
    (fun r s h => by rw [uVec_sum_ne ce r s h, zero_mul])]
  have e2 : ∀ bi ∈ ce.blocks.tail.zipIdx 1, DSum (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) *
      Ent f r.r.1 r'.r.1) (rowsOfC c bi) (rowsOfC c bi) =
      if selB c false bi.1 = true then (1 / ce.Smom : ℝ) * TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow)
      else 0 := by
    intro bi hbi
    have hb : bi.1 ∈ ce.blocks := List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)
    have hlt : bi.2 < ce.blocks.length := by
      obtain ⟨x, i⟩ := bi
      have := (List.mem_zipIdx hbi).2.1
      have h2 : ce.blocks.tail.length + 1 = ce.blocks.length := by
        rcases h : ce.blocks with _ | ⟨b, bs⟩
        · rw [h] at hb; simp at hb
        · simp
      simp only at this ⊢; omega
    unfold rowsOfC
    by_cases hsel : bi.1.cls = c ∧ isMom bi.1 = true
    · rw [if_pos hsel, if_pos ((selB_false c bi.1).mpr hsel), DSum_map]
      have hn2 := (hs.mom bi.1 hb hsel.2).2.1
      rw [DSum_congr (F' := fun p q => (1 / ce.Smom : ℝ) * pairT f bi.1.n bi.1.k (mrow p) (mrow q))
        (fun p _ q _ => by
          dsimp only
          rw [uVec_sum ce hSm ⟨bi.2, bi.1.k, bi.1.n, mrow p⟩ ⟨bi.2, bi.1.k, bi.1.n, mrow q⟩ hlt hn2 rfl rfl,
            if_pos rfl, pairT]
          push_cast; ring), DSum_mul]
      rw [show TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow) = DSum (pairT f bi.1.n bi.1.k)
        ((bi.1.groups ++ bi.1.rest).map mrow) ((bi.1.groups ++ bi.1.rest).map mrow) from rfl, DSum_map]
    · rw [if_neg hsel, if_neg (fun h => hsel ((selB_false c bi.1).mp h))]
      simp [DSum]
  rw [List.map_congr_left e2, zipIdx_map_fst (fun b => if selB c false b = true then
    (1 / ce.Smom : ℝ) * TL f b.n b.k ((b.groups ++ b.rest).map mrow) else 0), sum_map_ite_filter,
    List.sum_map_mul_left]
theorem z0_rows (hs : StructOK ce) :
    ((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow =
      (ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2) := by
  obtain ⟨-, -, -, hrest, -, -, hg, -⟩ := hs.z0
  rw [hrest, List.append_nil]
  generalize (ce.blocks.headD dfltBlock).groups = gs at hg ⊢
  generalize ce.coords.zip ce.y1m = zs at hg ⊢
  induction gs generalizing zs with
  | nil => cases zs <;> simp_all
  | cons g gs ih =>
    cases zs with
    | nil => simp at hg
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hg ⊢
      obtain ⟨⟨-, hu, hr⟩, hrest'⟩ := hg
      refine ⟨?_, ih zs hrest'⟩
      have key : ∀ (u : List UTerm), u.map (fun t => (t.neg, t.A, t.C)) = [(false, z.1.code, 0)] →
          u = [⟨false, z.1.code, 0⟩] := by
        intro u h
        match u, h with
        | [], h => simp at h
        | [t], h =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
          obtain ⟨h1, h2, h3⟩ := h
          cases t; simp_all
        | _ :: _ :: _, h => simp at h
      unfold mrow
      rw [key _ hu, hr]
      rfl
theorem fin_zip_dsum {α β : Type} {R : Type*} [CommRing R] (d : β) (G : α → β → α → β → R) (xs : List α)
    (ys : List β) (h : ys.length = xs.length) :
    ∑ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      DSum (fun p q => G p.1 p.2 q.1 q.2) (xs.zip ys) (xs.zip ys) := by
  have e : ∀ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      ((xs.zip ys).map fun q => G (xs.get a) (lget d ys a) q.1 q.2).sum :=
    fun a => fin_zip_sum d (G (xs.get a) (lget d ys a)) xs ys h
  simp only [e]
  exact fin_zip_sum d (fun x y => ((xs.zip ys).map fun q => G x y q.1 q.2).sum) xs ys h
theorem Ent_single (f : ℕ → ℝ) (a b : ℕ) :
    Ent f [(⟨false, a, 0⟩ : UTerm)] [(⟨false, b, 0⟩ : UTerm)] = f (pc a b) := by
  simp [Ent, sgn, tcode]
theorem Z0_eq (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ a, ∑ b, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := by
  obtain ⟨-, -, -, -, hn0, hSm, -, hy⟩ := hs.z0
  have hSm0 : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  have hk0 : ((ce.blocks.headD dfltBlock).k : ℝ) ≠ 0 := by
    intro h; rw [hSm] at hSm0; have : (ce.blocks.headD dfltBlock).k = 0 := by exact_mod_cast h
    rw [this] at hSm0; simp at hSm0
  rw [z0_rows ce hs, hn0]
  rw [show TL (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) =
    DSum (pairT (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k)
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2))
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) from rfl, DSum_map, ← DSum_mul]
  have e : ∀ a b : Fin ce.coords.length, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
        ι 0 s(kd x.code, kd x'.code)) (ce.coords.get a) (lget 0 ce.y1m a) (ce.coords.get b) (lget 0 ce.y1m b) := by
    intro a b
    show (∑ d : Fin ce.coords.length, ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)) * ι 0 s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) = _
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun d => ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)), zint]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun d _ => by ring
  simp only [e]
  rw [fin_zip_dsum 0 (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
    ι 0 s(kd x.code, kd x'.code)) ce.coords ce.y1m hy]
  refine DSum_congr fun p hp q hq => ?_
  have hpc : p.1.code < PM := (hs.codes.2.1 p.1 (List.of_mem_zip hp).1).lt_PM
  have hqc : q.1.code < PM := (hs.codes.2.1 q.1 (List.of_mem_zip hq).1).lt_PM
  simp only [pairT, Ent_single, dp_pc hpc hqc, hSm]
  push_cast
  field_simp
  ring
theorem conj_conj' (p : FPoly 28) : FPoly.conj (FPoly.conj p) = p := by
  unfold FPoly.conj
  rw [rename_rename, Sum.swap_swap_eq, rename_id_apply]
theorem re_conj' (p : FPoly 28) : FPoly.re (FPoly.conj p) = FPoly.re p := by
  unfold FPoly.re; rw [conj_conj', add_comm]
theorem X_inl_eq (i : Fin 28) : (X (Sum.inl i) : FPoly 28) = monoK (Finsupp.single i 1) 0 := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp
theorem X_inr_eq (i : Fin 28) : (X (Sum.inr i) : FPoly 28) = monoK 0 (Finsupp.single i 1) := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp
theorem expand_neg' (ι : Sym2 K24 → ℝ) (p : FPoly 28) : FPoly.expand ι (-p) = -FPoly.expand ι p := by
  rw [show -p = (-1 : ℚ) • p by simp, expand_smul]; push_cast; ring
theorem expand_sub' (ι : Sym2 K24 → ℝ) (p q : FPoly 28) : FPoly.expand ι (p - q) = FPoly.expand ι p - FPoly.expand ι q := by
  rw [sub_eq_add_neg, expand_add, expand_neg']; ring
theorem expand_CM (ι : Sym2 K24 → ℝ) (x : ℚ) (A C : K24) : FPoly.expand ι (MvPolynomial.C x * monoK A C) = (x : ℝ) * ι s(A, C) := by
  rw [C_mul', expand_smul, expand_monoK]
theorem kd_zero : kd 0 = 0 := by ext i; simp [dg]
theorem fac_eq {G : ℕ} (h : G < 28) : fac G = ⟨G, h⟩ := by ext; simp [fac, Nat.mod_eq_of_lt h]
def locE (c : Fin 3) (r s : LRow) : FPoly 28 :=
  FPoly.re ((-FPoly.holo (qexpC ce (winOf r.w) (winOf s.w)) - FPoly.conj (FPoly.holo (qexpC ce (winOf s.w) (winOf r.w))) -
      MvPolynomial.C ((classMu c : ℚ) * cvalC ce (winOf r.w) * cvalC ce (winOf s.w))) * locP r.u * FPoly.conj (locP s.u))
theorem locEntry_eq (c : Fin 3) (j : Fin (locB ce c).length) (p q : Fin ((toProgramme bd ce).nl c j.succ)) :
    (toProgramme bd ce).locEntry c j.succ p q =
      locE ce c ((lRows (locB ce c)[j]).get p) ((lRows (locB ce c)[j]).get q) := rfl
theorem locE_symm (c : Fin 3) (r s : LRow) : locE ce c r s = locE ce c s r := by
  unfold locE
  conv_lhs => rw [← re_conj']
  congr 1
  simp only [FPoly.conj, map_mul, map_sub, map_neg, rename_C]
  rw [rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply,
    rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply]
  ring
theorem winOf_eq {a : ℕ} (h : a < 20) : winOf a = Fin.succ ⟨a, h⟩ := by
  ext; simp [winOf]; omega
theorem qexpC_win {a b : ℕ} (ha : a < 20) (hb : b < 20) : qexpC ce (winOf a) (winOf b) = qab ce a b := by
  unfold qexpC
  rw [winOf_eq ha, winOf_eq hb, if_neg (fun h => Fin.succ_ne_zero _ h.1), if_pos ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩]
  simp
theorem cvalC_win {a : ℕ} (ha : a < 20) : cvalC ce (winOf a) = (lget 0 ce.wid a : ℚ) / 20 := by
  rw [winOf_eq ha, cvalC, Fin.cases_succ]
theorem locP_mul (u u' : List UTerm) :
    locP u * FPoly.conj (locP u') = monoK (kd (uA u) + kd (uC u')) (kd (uC u) + kd (uA u')) := by
  unfold locP; rw [conj_monoK, monoK_mul]
theorem kd_pow {G : ℕ} (hG : G < 28) : kd (257 ^ G) = Finsupp.single (⟨G, hG⟩ : Fin 28) 1 := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 28)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e, kd_enc _ hK]
theorem dp_slot {x y : ℕ} (hx : Small 1 x) (hy : Small 1 y) {u u' : List UTerm} (hu : TS u) (hu' : TS u') :
    dp (pc (x + (uA u + uC u')) (y + (uC u + uA u'))) =
      s(kd x + (kd (uA u) + kd (uC u')), kd y + (kd (uC u) + kd (uA u'))) := by
  obtain ⟨h1, h1'⟩ := kd_add (uA_small hu) (uC_small hu') (by norm_num)
  obtain ⟨h2, h2'⟩ := kd_add (uC_small hu) (uA_small hu') (by norm_num)
  obtain ⟨h3, h3'⟩ := kd_add hx h1' (by norm_num)
  obtain ⟨h4, h4'⟩ := kd_add hy h2' (by norm_num)
  rw [dp_pc h3'.lt_PM h4'.lt_PM, h3, h4, h1, h2]
theorem zipIdx_sum_range {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∀ (l : List ℕ) (k : ℕ), ((l.zipIdx k).map fun gi => F gi.1 gi.2).sum = ∑ i ∈ range l.length, F (l.getD i 0) (k + i)
  | [], _ => by simp
  | x :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum_range F l (k + 1), List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega
theorem expand_sumX_inl (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 28) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inl (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(Finsupp.single (I gi) 1 + A, C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inl ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inl_eq, monoK_mul, expand_CM, zero_add]
theorem expand_sumX_inr (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 28) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inr (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(A, Finsupp.single (I gi) 1 + C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inr ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inr_eq, monoK_mul, expand_CM, zero_add]
theorem holo_qab (a b : ℕ) : FPoly.holo (qab ce a b) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inl (fac gi.1))).sum := by
  unfold FPoly.holo qab
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]
theorem conj_holo_qab (a b : ℕ) : FPoly.conj (FPoly.holo (qab ce a b)) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inr (fac gi.1))).sum := by
  rw [holo_qab]
  unfold FPoly.conj
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]
theorem coe_list_eq (l : List ℕ) : (do let a ← l; pure (a : ℚ) : List ℚ) = l.map (fun a => (a : ℚ)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show [(x : ℚ)] ++ (do let a ← l; pure (a : ℚ) : List ℚ) = _
    rw [ih]; rfl
theorem lget_map_cast (l : List ℕ) (k : ℕ) : lget 0 (l.map (fun a => (a : ℚ))) k = ((lget 0 l k : ℕ) : ℚ) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lget_coe (l : List ℕ) (k : ℕ) : lget 0 (do let a ← l; pure (a : ℚ) : List ℚ) k = ((lget 0 l k : ℕ) : ℚ) := by
  rw [coe_list_eq]; exact lget_map_cast l k
theorem negL_getD : ∀ (l : List ℤ) (i : ℕ), (negL l).getD i 0 = -(l.getD i 0)
  | [], i => by simp [negL]
  | v :: l, 0 => rfl
  | v :: l, i + 1 => by
    show (negL l).getD i 0 = -((v :: l).getD (i + 1) 0)
    rw [List.getD_cons_succ, negL_getD l i]
theorem drop1_getD {α : Type} (l : List α) (d : α) (i : ℕ) : (l.drop 1).getD i d = l.getD (i + 1) d := by
  cases l <;> simp
theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem W_zero (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) :
    (wslots DL wid Lint mu a b).getD 0 0 =
      Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul 20 (Nat.min (lget 0 wid a) (lget 0 wid b)))) 400))
        (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul mu (Nat.mul (lget 0 wid a) (lget 0 wid b)))) 400)))
        (lget 0 (lget [] (lget [] Lint a) b) 0)) (lget 0 (lget [] (lget [] Lint b) a) 0) := rfl
theorem W_succ (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) (hx : x < g) :
    (wslots DL wid Lint mu a b).getD (x + 1) 0 = -(lget 0 (lget [] (lget [] Lint a) b) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hx), negL_getD, drop1_getD]
  simp only [lget_eq_getD]
theorem W_succ' (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) :
    (wslots DL wid Lint mu a b).getD (g + x + 1) 0 = -(lget 0 (lget [] (lget [] Lint b) a) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, show g + x - g = x by omega, negL_getD, drop1_getD]
  simp only [lget_eq_getD]
theorem slot_zero (Gs : List ℕ) : (locSlots Gs).getD 0 (0, 0) = (0, 0) := rfl
theorem slot_succ (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (x + 1) (0, 0) = (257 ^ Gs.getD x 0, 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [List.length_map]; exact hx),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl
theorem slot_succ' (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (Gs.length + x + 1) (0, 0) = (0, 257 ^ Gs.getD x 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
    show Gs.length + x - Gs.length = x by omega,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl
theorem locE_expand (hs : StructOK ce) (c : Fin 3) (ι : Sym2 K24 → ℝ) (r s : LRow) (hr : r.w < 20) (hs' : s.w < 20)
    (hru : TS r.u) (hsu : TS s.u) :
    (ce.DL : ℝ) * FPoly.expand ι (locE ce c r s) = ∑ i ∈ range (locSlots ce.Gs).length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD i 0 : ℤ) : ℝ) *
        ι (dp (pc (((locSlots ce.Gs).getD i (0, 0)).1 + (uA r.u + uC s.u))
          (((locSlots ce.Gs).getD i (0, 0)).2 + (uC r.u + uA s.u)))) := by
  obtain ⟨hDL, hDL0, -, -, -, -⟩ := hs.win
  obtain ⟨D, hD⟩ : 400 ∣ ce.DL := Nat.dvd_of_mod_eq_zero hDL
  have hG : ∀ G ∈ ce.Gs, G < 28 := hs.codes.2.2.2
  have hla := Lint_len ce hs hr hs'
  have hlb := Lint_len ce hs hs' hr
  unfold locE
  rw [qexpC_win ce hr hs', qexpC_win ce hs' hr, cvalC_win ce hr, cvalC_win ce hs', lget_coe, lget_coe, expand_re, mul_assoc, locP_mul,
    sub_mul, sub_mul, neg_mul, expand_sub', expand_sub', expand_neg', holo_qab, conj_holo_qab, add_mul, add_mul,
    expand_add, expand_add, expand_CM, expand_CM, expand_CM, expand_sumX_inl, expand_sumX_inr,
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(Finsupp.single (fac G) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))))),
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac G) 1 + (kd (uC r.u) + kd (uA s.u))))))]
  simp only [lget_coe]
  rw [locSlots_length, sum_range_succ', two_mul, sum_range_add]
  have hgx : ∀ x < ce.Gs.length, ce.Gs.getD x 0 < 28 := fun x hx =>
    hG _ (by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx)
  have e1 : ∀ x ∈ range ce.Gs.length, (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (x + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ _ _ _ _ _ _ hla hx, slot_succ _ hx, dp_slot (small_pow _ (hgx x hx)) (small_zero 1) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  have e2 : ∀ x ∈ range ce.Gs.length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (ce.Gs.length + x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (x + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uC r.u) + kd (uA s.u)))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ' _ _ _ _ _ _ hla, slot_succ' _ hx, dp_slot (small_zero 1) (small_pow _ (hgx x hx)) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, W_zero, slot_zero, dp_slot (small_zero 1) (small_zero 1) hru hsu, kd_zero,
    zero_add, zero_add, sum_neg_distrib, sum_neg_distrib]
  simp only [zero_add]
  set ι0 := ι s(kd (uA r.u) + kd (uC s.u), kd (uC r.u) + kd (uA s.u))
  have hDLr : (ce.DL : ℝ) ≠ 0 := by positivity
  have hs1 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  have hs2 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  set la0 : ℤ := lget 0 (lget [] (lget [] ce.Lint r.w) s.w) 0 with hla0
  set lb0 : ℤ := lget 0 (lget [] (lget [] ce.Lint s.w) r.w) 0 with hlb0
  set ka : ℕ := lget 0 ce.wid r.w with hka
  set kb : ℕ := lget 0 ce.wid s.w with hkb
  have hc0 : (ce.DL : ℝ) * (-((((la0 : ℚ) / ce.DL - (min (ka : ℚ) (kb : ℚ)) / 40 : ℚ) : ℝ)) -
      ((((lb0 : ℚ) / ce.DL - (min (kb : ℚ) (ka : ℚ)) / 40 : ℚ) : ℝ)) -
      ((((classMu c : ℚ) * ((ka : ℚ) / 20) * ((kb : ℚ) / 20) : ℚ) : ℝ))) =
      ((Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb))) 400))
        (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 400))) la0) lb0 : ℤ) : ℝ) := by
    have h1 : Nat.div (Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb))) 400 = D * (20 * min ka kb) := by
      rw [show Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb)) = 400 * (D * (20 * min ka kb)) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have h2 : Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 400 = D * ((c.val + 1) * (ka * kb)) := by
      rw [show Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb)) = 400 * (D * ((c.val + 1) * (ka * kb))) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [h1, h2]
    simp only [isub, Int.ofNat_eq_natCast]
    rw [min_comm (kb : ℚ)]
    have hD' : (ce.DL : ℝ) = 400 * D := by rw [hD]; push_cast; ring
    unfold classMu
    push_cast [Nat.cast_min]
    rw [hD']
    have hD0 : (D : ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hD'; exact hDLr hD'
    field_simp
    ring
  linear_combination (-1 : ℝ) * hs1 + (-1 : ℝ) * hs2 + ι0 * hc0
theorem lVec_sum (blk : Block) (r s : LRow) (hn : blk.n ≤ 1000) :
    ∑ d, lVec ce blk r d * lVec ce blk s d = (blk.k * ce.DL / ce.Sloc : ℝ) * zint blk.n r.A s.A := by
  have hq : (0 : ℝ) ≤ blk.k * ce.DL / ce.Sloc := by positivity
  have e : ∀ d : Fin 1000, lVec ce blk r d * lVec ce blk s d =
      if (d : ℕ) < blk.n then (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d) else 0 := by
    intro d
    unfold lVec
    split_ifs with h
    · have := Real.mul_self_sqrt hq
      calc √(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint r.A ↑d) * (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint s.A ↑d)) =
          (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * √(↑blk.k * ↑ce.DL / ↑ce.Sloc)) * (↑(fint r.A ↑d) * ↑(fint s.A ↑d)) := by ring
        _ = _ := by rw [this]
    · simp
  simp only [e]
  rw [sum_fin_lt blk.n hn (fun d => (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d)), ← Finset.mul_sum, zint]
  push_cast; rfl
theorem mem_lRows {blk : Block} {r : LRow} (h : r ∈ lRows blk) :
    ∃ g ∈ blk.groups, r.w < g.lo + g.rows.length ∧ r.u = g.u ∧ r.A ∈ g.rows := by
  obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨-, h2, h3, h4⟩ := mem_rowsFrom hr
  exact ⟨g, hg, h2, h3, h4⟩
theorem locB_mem {c : ℕ} {b : Block} (h : b ∈ locB ce c) : b ∈ ce.blocks ∧ b.cls = c ∧ isLoc b = true := by
  unfold locB at h
  rw [List.mem_filter] at h
  simpa using h
theorem H_loc_eq (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ)
    (j : Fin (locB ce c).length) :
    ∑ p, ∑ q, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      lf (fun n => ι c (dp n)) (blockOut ce (locB ce c)[j]) / ce.Sloc := by
  have hmem : (locB ce c)[j] ∈ locB ce c := List.getElem_mem j.2
  set B := (locB ce c)[j] with hB
  obtain ⟨hBb, hBc, hBl⟩ := locB_mem ce hmem
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 B hBb
  obtain ⟨-, -, -, hg⟩ := blockOK_loc ce hbk hBl
  obtain ⟨-, hn2, -, -, -⟩ := hs.loc B hBb hBl
  have hmu : B.mu = c.val + 1 := by rw [hx.mu B hBb hBl, hBc]
  have hSl : 0 < ce.Sloc := hs.dims.2.2.2.2.2.2.2.2.2.2.2
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hrow : ∀ r ∈ lRows B, r.w < 20 ∧ TS r.u ∧ rowOK B.n r.A = true := by
    intro r hr
    obtain ⟨g, hgm, h1, h2, h3⟩ := mem_lRows hr
    obtain ⟨g1, -, g3⟩ := hg g hgm
    exact ⟨by omega, h2 ▸ fun t ht => hs.codes.1 B hBb g (List.mem_append_left _ hgm) t ht, g1 _ h3⟩
  have key : ∀ r ∈ lRows B, ∀ s ∈ lRows B,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        (zint B.n r.A s.A : ℝ) * ((ce.DL : ℝ) * FPoly.expand (ι c) (locE ce c r s)) := by
    intro r hr s hs'
    obtain ⟨h1, h2, -⟩ := hrow r hr
    obtain ⟨h1', h2', -⟩ := hrow s hs'
    rw [locE_expand ce hs c (ι c) r s h1 h1' h2 h2', hmu]
    rfl
  have hsym : ∀ r ∈ B.groups.flatMap rowsG, ∀ s ∈ B.groups.flatMap rowsG,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) s r := by
    intro r hr s hs'
    rw [key r hr s hs', key s hs' r hr, zint_comm, locE_symm]
  obtain ⟨h1, -⟩ := blockOut_loc ce (g := f) hc hs hx hBb hBl
  rw [h1, LGsum_eq_DSum f B.groups hsym]
  have e : ∀ p q : Fin (lRows B).length, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))
        ((lRows B).get p) ((lRows B).get q) := by
    intro p q
    rw [show HW ce c j.succ p q = ∑ d, lVec ce B ((lRows B).get p) d * lVec ce B ((lRows B).get q) d from by
      simp only [HW, Fin.cases_succ]; exact Matrix.of_apply _ _ _]
    rfl
  show ∑ p : Fin (lRows B).length, ∑ q : Fin (lRows B).length, _ = _
  simp only [e]
  rw [fin_DSum (lRows B) (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))]
  rw [DSum_congr (F' := fun r s => (B.k / ce.Sloc : ℝ) * locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu)
    (locSlots ce.Gs) r s) (fun r hr s hs' => by
      rw [lVec_sum ce B r s hn2, key r hr s hs']
      have : (ce.DL : ℝ) ≠ 0 := by have := hs.win.2.1; positivity
      field_simp), DSum_mul]
  show _ = _ / _
  rw [show B.groups.flatMap rowsG = lRows B from rfl]
  ring
theorem monoK_zero : monoK (0 : K24) 0 = 1 := by
  unfold monoK
  rw [show Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : K24), (0 : K24)) = 0 from by ext x; rcases x with i | i <;> simp]
  rfl
theorem mapDomain_inl (K : K24) :
    Finsupp.mapDomain Sum.inl K = Finsupp.sumFinsuppEquivProdFinsupp.symm (K, (0 : K24)) := by
  ext y
  rcases y with i | i
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; simp
  · rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · simp
theorem holo_CM (x : ℚ) (K : K24) : FPoly.holo (MvPolynomial.C x * monomial K 1) = MvPolynomial.C x * monoK K 0 := by
  unfold FPoly.holo monoK
  rw [map_mul, rename_C, rename_monomial, mapDomain_inl]
theorem expand_C (ι : Sym2 K24 → ℝ) (x : ℚ) : FPoly.expand ι (MvPolynomial.C x) = (x : ℝ) * ι s(0, 0) := by
  rw [← mul_one (MvPolynomial.C x), ← monoK_zero, expand_CM]
theorem expand_holo_q00 (ι : Sym2 K24 → ℝ) : FPoly.expand ι (FPoly.holo (q00 ce)) =
    -ι s(0, 0) + (dy ce.sig : ℝ) * ι s(kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code, 0) +
      ((ce.coords.zip ce.cq).map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
  unfold q00
  have h1 : FPoly.holo (nF := 28) (MvPolynomial.C (-1 : ℚ)) = MvPolynomial.C (-1) := by unfold FPoly.holo; rw [rename_C]
  have hsum : ∀ l : List (Coord × (ℤ × ℕ)), FPoly.expand ι (FPoly.holo ((l.map fun x =>
      MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum)) =
      (l.map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
    intro l
    induction l with
    | nil => simp [FPoly.holo, expand_zero]
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, show FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1 +
        (l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
        FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1) +
          FPoly.holo ((l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from map_add _ _ _,
        expand_add, ih, holo_CM, expand_CM, List.map_cons, List.sum_cons]
  rw [show FPoly.holo (MvPolynomial.C (-1) + MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
      ((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
      FPoly.holo (MvPolynomial.C (-1)) + FPoly.holo (MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1) +
      FPoly.holo (((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from by
        unfold FPoly.holo; rw [map_add, map_add],
    expand_add, expand_add, hsum, h1, expand_C, holo_CM, expand_CM]
  push_cast; ring
def locE0 (c : Fin 3) : FPoly 28 :=
  FPoly.re ((-FPoly.holo (qexpC ce 0 0) - FPoly.conj (FPoly.holo (qexpC ce 0 0)) -
    MvPolynomial.C ((classMu c : ℚ) * cvalC ce 0 * cvalC ce 0)) * 1 * FPoly.conj 1)
theorem locEntry_zero (c : Fin 3) (p q : Fin 1) :
    (toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q = locE0 ce c := rfl
theorem lam_eq (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ p, ∑ q, HW ce c (0 : Fin ((locB ce c).length + 1)) p q *
      FPoly.expand (ι c) ((toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  show ∑ p : Fin 1, ∑ q : Fin 1, _ = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rw [show HW ce c 0 (0 : Fin 1) (0 : Fin 1) = (dy (lget (0, 0) ce.lam c) : ℝ) / 2 from by
    simp only [HW, Fin.cases_zero]; exact Matrix.of_apply _ _ _, locEntry_zero]
  congr 1
  unfold locE0
  rw [show qexpC ce 0 0 = q00 ce from by unfold qexpC; rw [if_pos ⟨rfl, rfl⟩],
    show cvalC ce 0 = 1 from by rw [cvalC, Fin.cases_zero],
    show FPoly.conj (1 : FPoly 28) = 1 from map_one _, mul_one, mul_one, mul_one, mul_one, expand_re, expand_sub',
    expand_sub', expand_neg', expand_conj, expand_C]
  unfold classMu
  push_cast; ring
def kOfT (c : ℕ) (k : ℤ × ℤ × ℤ) : ℤ := if c = 0 then k.1 else if c = 1 then k.2.1 else k.2.2
theorem cpRow_sum (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ))
    (os : List (ℤ × ℕ)) (tail : List CPE), os.length = ys.length → ks.length = ys.length →
    ((cpRow x ks ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      ((ys.zip ks).map fun p => (kOfT c p.2 : ℝ) * F (pc x.code p.1.code)).sum +
        (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], ks, os, tail, _, _ => by
    show (tail.map fun e => (kOf c e : ℝ) * F e.code).sum = _
    simp
  | y :: ys, [], _, _, _, h2 => by simp at h2
  | y :: ys, _ :: _, [], _, h1, _ => by simp at h1
  | y :: ys, k :: ks, o :: os, tail, h1, h2 => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_sum x F c ys ks os tail (by simpa using h1) (by simpa using h2),
      List.zip_cons_cons, List.map_cons, List.sum_cons]
    simp only [kOf, kOfT]
    ring
theorem cpRow_zero (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (os : List (ℤ × ℕ)) (tail : List CPE),
    ((cpRow x [] ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], os, tail => rfl
  | y :: ys, [], tail => rfl
  | y :: ys, o :: os, tail => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_zero x F c ys os tail]
    simp [kOf]
theorem cpList_zero (F : ℕ → ℝ) (c : ℕ) : ∀ ds : List Coord,
    ((cpList ds []).map fun e => (kOf c e : ℝ) * F e.code).sum = 0
  | [] => rfl
  | x :: ys => by
    rw [show cpList (x :: ys) [] = cpRow x [] (x :: ys) x.orow (cpList ys []) from rfl, cpRow_zero, cpList_zero F c ys]
theorem corrRow_eq (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig : ℤ × ℕ) : ∀ (cq : List (ℤ × ℕ)) (b0 : ℕ),
    (List.rec (motive := fun _ => Nat → List (Int × Int × Int)) (fun _ => [])
      (fun cb _ ih b => (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
        corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) :: ih (Nat.add b 1)) cq) b0 =
      (cq.zipIdx b0).map fun p => (corr T (lam.getD 0 (0, 0)) 0 p.2 bq sig p.1,
        corr T (lam.getD 1 (0, 0)) 1 p.2 bq sig p.1, corr T (lam.getD 2 (0, 0)) 2 p.2 bq sig p.1)
  | [], _ => rfl
  | cb :: cq, b0 => by
    rw [List.zipIdx_cons, List.map_cons, ← corrRow_eq T lam bq sig cq (b0 + 1)]
theorem zip_zipIdx_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℕ → ℝ) : ∀ (ys : List α) (cs : List β) (k : ℕ),
    ys.length = cs.length →
    ((ys.zip (cs.zipIdx k)).map fun p => H p.1 p.2.1 p.2.2).sum =
      ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc) (k + b)
  | [], _, _, _ => by simp
  | y :: ys, [], _, h => by simp at h
  | y :: ys, c :: cs, k, h => by
    rw [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_zipIdx_sum dy' dc H ys cs (k + 1) (by simpa using h), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega
theorem zip_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℝ) : ∀ (ys : List α) (cs : List β),
    ys.length = cs.length →
    ((ys.zip cs).map fun p => H p.1 p.2).sum = ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc)
  | [], _, _ => by simp
  | y :: ys, [], h => by simp at h
  | y :: ys, c :: cs, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum dy' dc H ys cs (by simpa using h),
      List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem cond_beq {α : Type*} (x y : ℕ) (a b : α) : cond (Nat.beq x y) a b = if x = y then a else b := by
  by_cases h : x = y
  · rw [show Nat.beq x y = true from Nat.beq_eq.mpr h, cond_true, if_pos h]
  · rw [show Nat.beq x y = false from by
      rcases h' : Nat.beq x y with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h, cond_false, if_neg h]
theorem div_pow_cast {T e : ℕ} (h : T % 2 ^ e = 0) :
    ((Nat.div T (Nat.shiftLeft 1 e) : ℕ) : ℝ) = (T : ℝ) / 2 ^ e := by
  rw [shiftLeft_one, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]
  push_cast; ring
theorem classA_val (c : Fin 3) : classA c = if (c : ℕ) = 0 then 1 else if (c : ℕ) = 1 then 1 / 2 else 0 := by
  fin_cases c <;> simp [classA]
theorem corr_val (T : ℕ) (lam sig cb : ℤ × ℕ) (c : Fin 3) (b bq : ℕ) (h2 : T % 2 = 0)
    (h1 : T % 2 ^ (lam.2 + 1) = 0) (hs : T % 2 ^ (lam.2 + sig.2) = 0) (hb : T % 2 ^ (lam.2 + cb.2) = 0) :
    (corr T lam c b bq sig cb : ℝ) = T * ((if b = 0 then classA c - (dy lam : ℝ) * (1 - c) / 2 else 0) +
      (if b = bq then (dy lam : ℝ) * dy sig else 0) + (dy lam : ℝ) * dy cb) := by
  unfold corr
  generalize hq1 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 1)) = q1
  generalize hq2 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 sig.2)) = q2
  generalize hq3 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 cb.2)) = q3
  generalize hq4 : Nat.div T 2 = q4
  have e1 : (q1 : ℝ) = T / 2 ^ (lam.2 + 1) := by rw [← hq1]; exact div_pow_cast h1
  have e2 : (q2 : ℝ) = T / 2 ^ (lam.2 + sig.2) := by rw [← hq2]; exact div_pow_cast hs
  have e3 : (q3 : ℝ) = T / 2 ^ (lam.2 + cb.2) := by rw [← hq3]; exact div_pow_cast hb
  have e4 : (q4 : ℝ) = T / 2 := by
    rw [← hq4, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h2) (by norm_num)]; push_cast; ring
  simp only [isub, iadd, imul, cond_beq, Int.subNatNat_eq_coe, Int.ofNat_eq_natCast]
  rw [classA_val]
  unfold dy
  split_ifs <;> push_cast <;> simp only [e1, e2, e3, e4] <;> field_simp <;> ring
theorem check_T_pos (hc : check ce = true) : 0 < Tsc ce := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.ble_eq.mp h.1.1.1.1.1.1.1.1.2
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  rw [show Nat.shiftLeft ce.S KB = Tsc ce from rfl, hT] at h1
  simp [ndiv, Nat.mul_eq] at h1
theorem coords_cons (hs : StructOK ce) : ∃ x0 ys, ce.coords = x0 :: ys ∧ x0.code = 0 := by
  obtain ⟨hne, -, hm, -, hn0, -⟩ := hs.z0
  have hb0 : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    rcases h : ce.blocks with _ | ⟨b, bs⟩
    · exact absurd h hne
    · simp
  have h1 := (hs.mom _ hb0 hm).1
  rw [hn0] at h1
  rcases h : ce.coords with _ | ⟨x0, ys⟩
  · rw [h] at h1; simp at h1
  · refine ⟨x0, ys, rfl, ?_⟩
    have := hs.first
    rw [h] at this
    exact this
theorem kOfT_corr (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig cb : ℤ × ℕ) (b : ℕ) (c : Fin 3) :
    kOfT c (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
      corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) = corr T (lam.getD c (0, 0)) c b bq sig cb := by
  fin_cases c <;> rfl
theorem corr_part (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce =
      classA c * ι c s(0, 0) - (dy (lget (0, 0) ce.lam c) : ℝ) / 2 *
        (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) - ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  obtain ⟨-, -, -, hcorr, hcq, hlam⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  obtain ⟨x0, ys, hco, hx0⟩ := coords_cons ce hs
  have horow : x0.orow.length = (x0 :: ys).length := by
    have := hs.orow; rw [hco] at this
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1, List.length_cons]
  set F : ℕ → ℝ := fun n => ι c (dp n)
  have hks : (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) = (ce.cq.zipIdx 0).map fun p =>
      (corr (Tsc ce) (ce.lam.getD 0 (0, 0)) 0 p.2 ce.bq ce.sig p.1, corr (Tsc ce) (ce.lam.getD 1 (0, 0)) 1 p.2 ce.bq ce.sig p.1,
        corr (Tsc ce) (ce.lam.getD 2 (0, 0)) 2 p.2 ce.bq ce.sig p.1) := corrRow_eq _ _ _ _ ce.cq 0
  have hcq' : ce.cq.length = (x0 :: ys).length := by rw [hcq, hco]
  rw [show cpsC ce = cpRow x0 (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) (x0 :: ys) x0.orow (cpList ys []) from by
      unfold cpsC; rw [hco]; rfl,
    cpRow_sum x0 F c (x0 :: ys) _ x0.orow _ horow (by rw [hks, List.length_map, List.length_zipIdx, hcq']),
    cpList_zero F c ys, add_zero, hks, List.zip_map_right, List.map_map]
  have hl : ce.lam.getD c (0, 0) ∈ ce.lam := by
    rw [List.getD_eq_getElem _ _ (by rw [hlam]; exact c.2)]; exact List.getElem_mem _
  unfold corrOK at hcorr
  simp only [Bool.and_eq_true, List.all_eq_true] at hcorr
  obtain ⟨h2, hall⟩ := hcorr
  obtain ⟨⟨h1, hsg⟩, hcb⟩ := hall _ hl
  have h2' : Tsc ce % 2 = 0 := Nat.beq_eq.mp h2
  have h1' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + 1) = 0 := by
    have := Nat.beq_eq.mp h1; rwa [shiftLeft_one] at this
  have hsg' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + ce.sig.2) = 0 := by
    have := Nat.beq_eq.mp hsg; rwa [shiftLeft_one] at this
  have hcb' : ∀ b < (x0 :: ys).length, Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + (ce.cq.getD b (0, 0)).2) = 0 := by
    intro b hb
    have hm : ce.cq.getD b (0, 0) ∈ ce.cq := by
      rw [List.getD_eq_getElem _ _ (by rw [hcq']; exact hb)]; exact List.getElem_mem _
    have := Nat.beq_eq.mp (hcb _ hm); rwa [shiftLeft_one] at this
  rw [List.map_congr_left (g := fun p => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c p.2.2 ce.bq ce.sig p.2.1 : ℝ) *
      F (pc x0.code p.1.code)) (fun p _ => by simp only [Function.comp, Prod.map, id, kOfT_corr]),
    zip_zipIdx_sum ⟨0, 1, 0, []⟩ (0, 0) (fun y cb b => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c b ce.bq ce.sig cb : ℝ) *
      F (pc x0.code y.code)) (x0 :: ys) ce.cq 0 hcq'.symm, Finset.sum_div]
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set N := (x0 :: ys).length with hN
  have hbqN : ce.bq < N := by rw [hN, ← hco]; exact hx.bq
  have hF : ∀ b, F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) =
      ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) := by
    intro b
    have hP : ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code < PM := by
      rcases Nat.lt_or_ge b N with h | h
      · rw [List.getD_eq_getElem _ _ h]
        exact (hs.codes.2.1 _ (by rw [hco]; exact List.getElem_mem h)).lt_PM
      · rw [List.getD_eq_default _ _ h]; exact (small_zero dB).lt_PM
    simp only [F]
    rw [hx0, dp_pc (small_zero dB).lt_PM hP, kd_zero]
  have hsum : ∀ b ∈ range N, (corr (Tsc ce) (ce.lam.getD c (0, 0)) c (0 + b) ce.bq ce.sig (ce.cq.getD b (0, 0)) : ℝ) *
      F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) / Tsc ce =
      (if b = 0 then classA c - (dy (ce.lam.getD c (0, 0)) : ℝ) * (1 - c) / 2 else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (if b = ce.bq then (dy (ce.lam.getD c (0, 0)) : ℝ) * dy ce.sig else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (dy (ce.lam.getD c (0, 0)) : ℝ) * (dy (ce.cq.getD b (0, 0)) * ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code)) := by
    intro b hb
    rw [zero_add, corr_val _ _ _ _ c b ce.bq h2' h1' hsg' (hcb' b (mem_range.mp hb)), hF]
    field_simp
  rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, if_pos (show 0 < N by simp [hN]), if_pos hbqN]
  rw [← Finset.mul_sum]
  rw [expand_holo_q00, hco, zip_sum ⟨0, 1, 0, []⟩ (0, 0) (fun x y => (dy y : ℝ) * ι c s(kd x.code, 0)) (x0 :: ys) ce.cq
    hcq'.symm, lget_eq_getD, lget_eq_getD]
  simp only [List.getD_cons_zero, hx0, kd_zero]
  rw [Sym2.eq_swap (a := kd ((x0 :: ys).getD ce.bq ⟨0, 1, 0, []⟩).code)]
  simp only [Sym2.eq_swap (b := (0 : K24))]
  rw [← hN]
  ring
theorem codes_X (c : Fin 3) : ∀ x ∈ Xc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))
theorem codes_Y (c : Fin 3) : ∀ x ∈ Yc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
    | exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
    | exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
theorem codes_cps : ∀ e ∈ cpsC ce, e.code ∈ codesC ce := by
  intro e he
  unfold codesC
  rw [List.mem_toFinset, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
theorem div_cast_of_mod {T S : ℕ} (h : T % S = 0) : ((Nat.div T S : ℕ) : ℝ) = (T : ℝ) / S := by
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · subst h0; simp [ndiv]
  · rw [ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]
theorem Tsc_mod {S' : ℕ} (h : ce.S % S' = 0) : Tsc ce % S' = 0 := by
  unfold Tsc
  rw [show Nat.shiftLeft ce.S KB = ce.S * 2 ^ KB from shl_eq _ _]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _)
theorem Vsum (hc : check ce = true) (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce -
        lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom - lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  obtain ⟨-, hSm, hSl, -⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have e : ∀ n, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) = (corrAt ce c n : ℝ) * ι c (dp n) / Tsc ce -
      ((cmS ce : ℝ) / Tsc ce) * ((valAt (Xc ce c) n : ℝ) * ι c (dp n)) -
      ((clS ce : ℝ) / Tsc ce) * ((valAt (Yc ce c) n : ℝ) * ι c (dp n)) := by
    intro n; unfold Vc; push_cast; ring
  simp only [e, sum_sub_distrib, ← sum_div, ← mul_sum]
  rw [corrAt_sum ce _ c _ (codes_cps ce), valAt_sum _ _ _ (codes_X ce c), valAt_sum _ _ _ (codes_Y ce c)]
  have hSm0 : (ce.Smom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hSl0 : (ce.Sloc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.2.ne'
  have h1 : (cmS ce : ℝ) / Tsc ce = 1 / ce.Smom := by
    unfold cmS; rw [div_cast_of_mod (Tsc_mod ce hSm)]
    field_simp
  have h2 : (clS ce : ℝ) / Tsc ce = 1 / ce.Sloc := by
    unfold clS; rw [div_cast_of_mod (Tsc_mod ce hSl)]
    field_simp
  rw [h1, h2]
  ring
theorem blocks_cons (hs : StructOK ce) : ce.blocks = ce.blocks.headD dfltBlock :: ce.blocks.tail := by
  obtain ⟨hne, -⟩ := hs.z0
  rcases h : ce.blocks with _ | ⟨b, bs⟩
  · exact absurd h hne
  · rfl
theorem mom_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) := by
  obtain ⟨-, h0c, h0m, -⟩ := hs.z0
  have hf : ∀ b ∈ ce.blocks.filter (selB c false), lf (fun n => ι c (dp n)) (blockOut ce b) =
      TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow) := by
    intro b hb
    rw [List.mem_filter] at hb
    exact (blockOut_mom ce (g := fun n => ι c (dp n)) hc hs hb.1 ((selB_false c b).mp hb.2).2).1
  rw [Zu_eq ce bd hs c ι]
  unfold Xc
  rw [lf_classList ce hc hs hx, List.map_congr_left hf, blocks_cons ce hs, List.filter_cons, List.tail_cons]
  by_cases h : (c : ℕ) = 0
  · rw [if_pos ((selB_false _ _).mpr ⟨h0c.trans h.symm, h0m⟩), if_pos h, List.map_cons, List.sum_cons]
    simp only [List.headD_cons]
    ring
  · rw [if_neg (fun h' => h (((selB_false _ _).mp h').1.symm.trans h0c)), if_neg h]
    ring
theorem locB_eq (c : ℕ) : locB ce c = ce.blocks.filter (selB c true) := by
  unfold locB
  refine List.filter_congr fun b _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, selB_true]
theorem loc_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ b, ∑ p, ∑ q, HW ce c b p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  show ∑ b : Fin ((locB ce c).length + 1), _ = _
  rw [Fin.sum_univ_succ, lam_eq ce bd c ι]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => H_loc_eq ce bd hc hs hx c ι j]
  have := Fin.sum_univ_fun_getElem (locB ce c) (fun B => lf (fun n => ι c (dp n)) (blockOut ce B) / ce.Sloc)
  refine this.trans ?_
  unfold Yc
  rw [lf_classList ce hc hs hx, ← locB_eq]
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]
theorem blockSum_eq_of (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  have hV := fun c => Vsum ce hc hs c ι
  have hC := fun c => corr_part ce hc hs hx c ι
  have hM : ∀ c : Fin 3, lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i : Fin ((toProgramme bd ce).nu c), ∑ l : Fin ((toProgramme bd ce).nu c),
        ZuW ce c i l * FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).uEntry c i l) :=
    fun c => mom_class ce bd hc hs hx c ι
  have hH : ∀ c : Fin 3, ∑ b : Fin ((toProgramme bd ce).nlb c), ∑ p : Fin ((toProgramme bd ce).nl c b),
      ∑ q : Fin ((toProgramme bd ce).nl c b), HW ce c b p q *
        FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc :=
    fun c => loc_class ce bd hc hs hx c ι
  have hZ : ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := Z0_eq ce bd hs ι
  have hZM : (∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * (toProgramme bd ce).Mtap a b) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, Z0W ce a b * (toProgramme bd ce).Mtap a b := rfl
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)] at hM0
  rw [if_neg (show ((1 : Fin 3) : ℕ) ≠ 0 by decide)] at hM1
  rw [if_neg (show ((2 : Fin 3) : ℕ) ≠ 0 by decide)] at hM2
  have hO : (toProgramme bd ce).objective ι = ∑ c : Fin 3, classA c * ι c s((0 : K24), 0) := rfl
  rw [hO]
  unfold Programme.blockSum
  simp only [hV, mul_sub, sum_sub_distrib, Fin.sum_univ_three]
  erw [hZ]
  linear_combination -(hC 0 + hC 1 + hC 2) + (hM0 + hM1 + hM2) - (hH 0 + hH 1 + hH 2) + hZM
end Distinct67.WPF.LB
end
end Src_Distinct67_WPF_SoundBlock
section Src_Distinct67_WPF_SoundMain
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
variable (ce : Cert) (bd : Base)
theorem blockSum_eq (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  exact LB.blockSum_eq_of ce bd hc hs ⟨hs.locK, hs.mu, hs.bq, hs.tot⟩ ι
theorem verified_of_check (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce)
    (hf : finalOK ce = true) :
    (toProgramme bd ce).Verified (857506646000000 / 1000000000000000) := by
  refine ⟨Z0W ce, ZuW ce, HW ce, betaW ce bd, sW ce, kapW ce, BW ce, Z0W_psd ce, ZuW_psd ce,
    HW_psd ce hs, fun ι => ?_, bounds_ok ce bd hc hs hm, ?_⟩
  · rw [blockSum_eq ce bd hc hs ι, coef_split ce bd hc hs ι, betaW]
    have e : ∀ a b : Fin (toProgramme bd ce).N, (if a ≤ b then sW ce a b * ((∑ c : Fin 3,
        ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)) - (toProgramme bd ce).Oval a b) else 0) =
        (if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0)
          - (if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0) := by
      intro a b; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    abel
  · exact_mod_cast final_ineq ce bd hc hs hm hf
end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundMain
section Src_Distinct67_WPF_Base16Data
namespace Distinct67.WPF.B16
def Rd : List (List (ℤ × ℕ)) :=
  [[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6808802639214567, 54), (6808802639214567, 51), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(2408174800746719, 103), ((-4503599627370487 : ℤ), 49), (1688849860263933, 46), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(73016795427889, 95), ((-1422032015874303 : ℤ), 43), (689470068302651, 45), (2585512756135103, 44), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(1181757634540381, 97), ((-4577755889589299 : ℤ), 42), ((-2985492971473265 : ℤ), 43), (8956478914414163, 43), (3483075133384799, 41), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6285513512084249, 56), (4149421029366447, 48), ((-8249736484730233 : ℤ), 50), ((-3093651181635811 : ℤ), 48), (4852124047610373, 83), (2062434121152649, 46), (0, 0), (0, 0), (0, 0)],
    [(8528624009257551, 59), (5630224443481957, 51), ((-5596909506156447 : ℤ), 52), ((-4197682129430051 : ℤ), 51), (411481313030219, 82), (5596909506075281, 50), (4691159641810893, 43), (0, 0), (0, 0)],
    [((-6613643932884315 : ℤ), 60), ((-996850200925297 : ℤ), 44), ((-2339641127532295 : ℤ), 48), (7527541019171133, 47), (515681770265999, 43), ((-5018360679544143 : ℤ), 45), ((-8893542671470033 : ℤ), 46), (6188181243356823, 43), (0, 0)],
    [((-4394073438141355 : ℤ), 63), ((-2649210047678791 : ℤ), 49), ((-777223194777387 : ℤ), 50), (5001262296930825, 50), (5481864079178129, 50), ((-1667087432342405 : ℤ), 47), ((-1007697328323177 : ℤ), 38), (4111398059493113, 46), (7033685111304757, 38)]]
def sd : List (ℤ × ℕ) :=
  [(2437644803610613, 45), (3447350341514429, 47), (2437644803610613, 47), (124395540479019, 43), (3447350341514429, 48), (6166807764706703, 49), (10, 0), (5211903820434723, 49), (2437644803610613, 48), (8721183177395931, 50), (259853809175157, 45), (124395540479019, 44), (7648983643580657, 50), (7370745068642933, 50), (3560408122994089, 49), (3447350341514429, 49), (418052634899209, 46), (6500386142961635, 50), (1581752817014929, 48)]
end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

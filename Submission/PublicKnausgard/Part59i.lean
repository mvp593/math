/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59h
section Src_Distinct67_WPF_MomJSChk
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.Raw
open B16 Distinct67.WPF.MJ
namespace MJ
def pfDen (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 20 else if x = 2 then 300 else if x = 3 then 8000
  else if x = 27 then 45622886400000000000000000000000000000000000 else 1
def validB (x : ℕ) : Bool := (Nat.blt x 4 || Nat.ble 8 x) && Nat.blt x 28
def denW (a : List ℕ) : ℕ := (a.map pfDen).prod
def DnN : ℕ := 400 * 3099044504245996706400
def chkPair (a b : List ℕ) (x : ℤ × ℕ) (D0 : ℕ) : Bool :=
  a.all validB && b.all validB &&
    Mom.ieq (x.1 * ((2 ^ x.2 * denW a * denW b * DnN ^ max a.length b.length : ℕ) : ℤ))
      ((D0 : ℤ) * Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx))
def chkRow (a : List ℕ) (Ws : List (List ℕ)) : List (ℤ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → Bool)
    (fun row => List.casesOn (motive := fun _ => Bool) row true (fun _ _ => false))
    (fun b _ ih row => List.casesOn (motive := fun _ => Bool) row false
      (fun x row' => (!(isJ a && isJ b) || chkPair a b x oDen) && ih row')) Ws
def chkO (Ws : List (List ℕ)) : List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool)
    (fun rows => List.casesOn (motive := fun _ => Bool) rows true (fun _ _ => false))
    (fun a Ws' ih rows => List.casesOn (motive := fun _ => Bool) rows false
      (fun row rows' => chkRow a (a :: Ws') row && ih rows')) Ws
def chkN (l : List (List ℕ × List ℕ × (ℤ × ℕ))) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => chkPair x.1 x.2.1 x.2.2 nDen && ih) l
theorem ieq_eq {a b : ℤ} (h : Mom.ieq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
    | negSucc n => exact absurd h (by simp [Mom.ieq])
  | negSucc m =>
    cases b with
    | ofNat n => exact absurd h (by simp [Mom.ieq])
    | negSucc n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
theorem pfDen_pos (x : ℕ) : 0 < pfDen x := by
  unfold pfDen; split_ifs <;> norm_num
theorem pfScale_eq (x : ℕ) : (pfScale x : ℝ) = 1 / (pfDen x : ℝ) := by
  unfold pfScale pfDen
  split_ifs <;> norm_num
theorem Sc_eq (a : List ℕ) : Sc a = 1 / (denW a : ℝ) := by
  induction a with
  | nil => simp [Sc, denW]
  | cons x a ih =>
    simp only [Sc, denW, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pfScale_eq]
    push_cast
    have h1 : (pfDen x : ℝ) ≠ 0 := by exact_mod_cast (pfDen_pos x).ne'
    have h2 : ((a.map pfDen).prod : ℝ) ≠ 0 := by
      have : 0 < (a.map pfDen).prod := List.prod_pos fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact pfDen_pos z
      exact_mod_cast this.ne'
    field_simp
theorem denW_pos (a : List ℕ) : 0 < denW a :=
  List.prod_pos fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact pfDen_pos z
theorem validB_valid {x : ℕ} (h : validB x = true) : validL x := by
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨h.1, h.2⟩
theorem chkPair_sound {a b : List ℕ} {x : ℤ × ℕ} {D0 : ℕ} (hD : 0 < D0) (h : chkPair a b x D0 = true) :
    ev x D0 = pairing (wkern a) (wkern b) := by
  unfold chkPair at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  have hval := ieq_eq he
  rw [pairing_num a b (fun x hx => validB_valid (ha x hx)) (fun y hy => validB_valid (hb y hy)), Sc_eq, Sc_eq]
  have hr : (x.1 : ℝ) * ((2 : ℝ) ^ x.2 * (denW a : ℝ) * (denW b : ℝ) * (DnN : ℝ) ^ max a.length b.length) =
      (D0 : ℝ) * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hval
    push_cast at this
    exact this
  have hDq : Dq = (DnN : ℝ) := by simp only [Dq, DnN]; push_cast; ring
  rw [hDq]
  have h1 : (D0 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (denW a : ℝ) ≠ 0 := by exact_mod_cast (denW_pos a).ne'
  have h3 : (denW b : ℝ) ≠ 0 := by exact_mod_cast (denW_pos b).ne'
  have h4 : (DnN : ℝ) ≠ 0 := by simp [DnN]
  unfold ev
  rw [div_eq_div_iff h1 (pow_ne_zero _ h4)]
  field_simp
  linear_combination hr
theorem chkRow_sound (a : List ℕ) : ∀ (Ws : List (List ℕ)) (row : List (ℤ × ℕ)), chkRow a Ws row = true →
    ∀ k, k < Ws.length → isJ a = true → isJ (Ws.getD k []) = true →
      ev (row.getD k (0, 0)) oDen = pairing (wkern a) (wkern (Ws.getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro row _ k hk; simp at hk
  | cons b Ws ih =>
    intro row h k hk hJa hJb
    cases row with
    | nil => exact absurd h (by simp [chkRow])
    | cons x row =>
      have h' : ((!(isJ a && isJ b) || chkPair a b x oDen) && chkRow a Ws row) = true := h
      rw [Bool.and_eq_true] at h'
      cases k with
      | zero =>
        simp only [List.getD_cons_zero] at hJb ⊢
        have := h'.1
        rw [hJa, hJb] at this
        exact chkPair_sound (by simp [oDen]) (by simpa using this)
      | succ k =>
        simp only [List.getD_cons_succ] at hJb ⊢
        exact ih row h'.2 k (by simp at hk; omega) hJa hJb
theorem chkO_sound : ∀ (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), chkO Ws rows = true →
    ∀ i, i < Ws.length → ∀ k, k < (Ws.drop i).length → isJ (Ws.getD i []) = true →
      isJ ((Ws.drop i).getD k []) = true →
      ev ((rows.getD i []).getD k (0, 0)) oDen = pairing (wkern (Ws.getD i [])) (wkern ((Ws.drop i).getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro rows _ i hi; simp at hi
  | cons a Ws ih =>
    intro rows h i hi k hk hJa hJb
    cases rows with
    | nil => exact absurd h (by simp [chkO])
    | cons row rows =>
      have h' : (chkRow a (a :: Ws) row && chkO Ws rows) = true := h
      rw [Bool.and_eq_true] at h'
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.drop_zero] at hJa hJb hk ⊢
        exact chkRow_sound a (a :: Ws) row h'.1 k hk hJa hJb
      | succ i =>
        simp only [List.getD_cons_succ, List.drop_succ_cons] at hJa hJb hk ⊢
        exact ih rows h'.2 i (by simp at hi; omega) k hk hJa hJb
theorem chkN_sound : ∀ (l : List (List ℕ × List ℕ × (ℤ × ℕ))), chkN l = true →
    ∀ x ∈ l, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1) := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    have h' : (chkPair y.1 y.2.1 y.2.2 nDen && chkN l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact chkPair_sound (by simp [nDen]) h'.1
    · exact ih h'.2 x hx
theorem getD_drop (l : List (List ℕ)) (i k : ℕ) : (l.drop i).getD k [] = l.getD (i + k) [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
end MJ
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomJSChk
section Src_Distinct67_WPF_MomJSKerN
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.Raw.MJ
set_option maxRecDepth 100000 in
theorem chkN_ok : chkN nTab = true := by rfl
end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerN
section Src_Distinct67_WPF_MomJSKerO
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.Raw.MJ
noncomputable def chkOSlice : ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | k + 1, a :: Ws', row :: rows' => chkRow a (a :: Ws') row && chkOSlice k Ws' rows'
theorem chkO_of_slice : ∀ (k : ℕ) (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))),
    chkOSlice k Ws rows = true → chkO (Ws.drop k) (rows.drop k) = true → chkO Ws rows = true
  | 0, Ws, rows, _, h2 => by simpa using h2
  | k + 1, [], _, h1, _ => by simp [chkOSlice] at h1
  | k + 1, _ :: _, [], h1, _ => by simp [chkOSlice] at h1
  | k + 1, a :: Ws', row :: rows', h1, h2 => by
    simp only [chkOSlice, Bool.and_eq_true] at h1
    simp only [chkO, Bool.and_eq_true]
    exact ⟨h1.1, chkO_of_slice k Ws' rows' h1.2 h2⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
theorem chkO_s0 : chkOSlice 26 (rawW.drop 0) (oTab.drop 0) = true := by rfl
theorem chkO_s1 : chkOSlice 26 (rawW.drop 26) (oTab.drop 26) = true := by rfl
theorem chkO_s2 : chkOSlice 26 (rawW.drop 52) (oTab.drop 52) = true := by rfl
theorem chkO_s3 : chkOSlice 26 (rawW.drop 78) (oTab.drop 78) = true := by rfl
theorem chkO_s4 : chkOSlice 26 (rawW.drop 104) (oTab.drop 104) = true := by rfl
theorem chkO_s5 : chkOSlice 26 (rawW.drop 130) (oTab.drop 130) = true := by rfl
theorem chkO_s6 : chkOSlice 26 (rawW.drop 156) (oTab.drop 156) = true := by rfl
theorem chkO_s7 : chkOSlice 26 (rawW.drop 182) (oTab.drop 182) = true := by rfl
theorem chkO_s8 : chkOSlice 26 (rawW.drop 208) (oTab.drop 208) = true := by rfl
theorem chkO_s9 : chkO (rawW.drop 234) (oTab.drop 234) = true := by rfl
theorem chkO_ok : chkO rawW oTab = true := by
  have h8 : chkO (rawW.drop 208) (oTab.drop 208) = true :=
    chkO_of_slice 26 _ _ chkO_s8 (by simpa [List.drop_drop] using chkO_s9)
  have h7 : chkO (rawW.drop 182) (oTab.drop 182) = true :=
    chkO_of_slice 26 _ _ chkO_s7 (by simpa [List.drop_drop] using h8)
  have h6 : chkO (rawW.drop 156) (oTab.drop 156) = true :=
    chkO_of_slice 26 _ _ chkO_s6 (by simpa [List.drop_drop] using h7)
  have h5 : chkO (rawW.drop 130) (oTab.drop 130) = true :=
    chkO_of_slice 26 _ _ chkO_s5 (by simpa [List.drop_drop] using h6)
  have h4 : chkO (rawW.drop 104) (oTab.drop 104) = true :=
    chkO_of_slice 26 _ _ chkO_s4 (by simpa [List.drop_drop] using h5)
  have h3 : chkO (rawW.drop 78) (oTab.drop 78) = true :=
    chkO_of_slice 26 _ _ chkO_s3 (by simpa [List.drop_drop] using h4)
  have h2 : chkO (rawW.drop 52) (oTab.drop 52) = true :=
    chkO_of_slice 26 _ _ chkO_s2 (by simpa [List.drop_drop] using h3)
  have h1 : chkO (rawW.drop 26) (oTab.drop 26) = true :=
    chkO_of_slice 26 _ _ chkO_s1 (by simpa [List.drop_drop] using h2)
  exact chkO_of_slice 26 _ _ chkO_s0 (by simpa [List.drop_drop] using h1)
end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerO
section Src_Distinct67_WPF_MomJSound
namespace Distinct67.WPF.Raw
set_option maxRecDepth 10000 in
theorem MJ.rawW_len : rawW.length = 259 := by rfl
theorem jj_slice : PairSlice fun a b => isJ a = true ∧ isJ b = true := by
  intro i j hij hj hJ
  obtain ⟨hJa, hJb⟩ := hJ
  have hi : i < rawW.length := by rw [MJ.rawW_len]; omega
  have hk : j - i < (rawW.drop i).length := by rw [List.length_drop, MJ.rawW_len]; omega
  have hgd : (rawW.drop i).getD (j - i) [] = rawW.getD j [] := by
    rw [MJ.getD_drop]
    congr 1
    omega
  have h := MJ.chkO_sound rawW oTab MJ.chkO_ok i hi (j - i) hk hJa (by rw [hgd]; exact hJb)
  rw [hgd] at h
  exact h
theorem norm_ok : NormOK := MJ.chkN_sound nTab MJ.chkN_ok
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomJSound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

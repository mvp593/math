/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordLow
import Submission.Astra.ChordCell
import Submission.Astra.ChordBare
import Submission.Astra.ChordGlue
namespace Astra.Tri
open Set Filter CatalanMeasure.GenD.Signed.RouteI.TerminalC CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.T4LeafDefs
  CatalanMeasure.GenD.Signed.RouteI.T4LeafAll CatalanMeasure.GenD.Signed.RouteI.ShiftGAsm
  CatalanMeasure.GenD.Signed.RouteI.ShiftGSecond CatalanMeasure.GenD.Signed.RouteI.ShiftGFirst
  CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance
  CatalanMeasure.GenD.Signed.RouteI CatalanMeasure.GenD.Signed.RouteI.CompletedGas
  CatalanMeasure.GenD.Signed.RouteI.CapFields CatalanMeasure.GenD.Signed.RouteI.CapSourceData
  CatalanMeasure.GenD.Signed.RouteI.Family
  CatalanMeasure.GenD.Signed.PhysicalPick OAI.InternalCatalan CatalanMeasure.GenD.Analytic CatalanMeasure.Parametric

noncomputable section

open Measure270
open CatalanMeasure.GenD.Signed.RouteI.AnchorE2
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
open CatalanMeasure.GenD.Signed.RouteI.IntervalNodesData

theorem cmp_net (ι : Option Mode) {a b : ℝ} (hab : a < b) {S : ℝ → ℝ → ℝ}
    (hS : ContinuousOn (fun q : ℝ × ℝ => S q.1 q.2) (Icc a b ×ˢ Icc a b))
    (hdiag : ∀ α ∈ Icc a b, 0 < S α α) {Q : Test}
    (hQ : ∀ N p m x y s, Q N p m x y s → frac N m ∈ Icc a b)
    (hc : ∀ lo hi, a ≤ lo → lo ≤ hi → hi ≤ b → (∀ α ∈ Icc lo hi, 0 ≤ S α hi) →
      Cmp ι (fun N p m x y s => Q N p m x y s ∧ frac N m ∈ Icc lo hi)) : Cmp ι Q := by
  obtain ⟨n,hn,h⟩ := net_cells hab hS hdiag
  let R : Fin n → Test := fun i N p m x y s => Q N p m x y s ∧
    frac N m ∈ Icc (cLo a b n i) (cHi a b n i)
  have all : ∀ i, Cmp ι (R i) := fun i => by
    have hsub := cell_sub i.2 hn hab.le
    have hlh := cLo_le_cHi hab.le hn i
    exact hc _ _ (hsub ⟨le_rfl,hlh⟩).1 hlh (hsub ⟨hlh,le_rfl⟩).2 (h i i.2)
  intro ε hε
  filter_upwards [eventually_all.mpr (fun i => all i ε hε)] with N hN
  intro p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hq
  obtain ⟨i,hi,hi'⟩ := cells_cover hab hn (hQ N p m x y s hq)
  exact hN ⟨i,hi⟩ p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase ⟨hq,hi'⟩

def accept (ι : Option Mode) {p : ℕ} (N m : ℕ) (s : Fin p → ℝ) : Prop :=
  match ι with
  | none => True
  | some i => Good i N m s

theorem le0 (ι : Option Mode) : 2 * barrierInner (aT capSource 0) Chord.updatedA +
    barrierInner (aV capSource 0) Column.updatedV ≤ (lit ι).L0 := by
  have h := Chord.linear
  have e : ((lit ι).L0 : ℝ) = 11614/1000000000 := by norm_num [lit]
  rw [e]; exact h

theorem qu0 (ι : Option Mode) : barrierInner Chord.updatedA Chord.updatedA +
    barrierInner Column.updatedV Column.updatedV / 2 ≤ (lit ι).Q00 := by
  rw [show ((lit ι).Q00 : ℝ) = 1716/1000000000 by norm_num [lit]]; exact Chord.quad0

theorem qu1 (ι : Option Mode) : barrierInner Chord.updatedA da1S +
    barrierInner Column.updatedV dv1S / 2 ≤ (lit ι).Q01 := by
  rw [show ((lit ι).Q01 : ℝ) = -1338/1000000000 by norm_num [lit]]; exact Chord.quad1

theorem ro0 (ι : Option Mode) : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm Chord.updatedA da1S Column.updatedV dv1S 0 x ≤ (lit ι).c0R := by
  rw [show ((lit ι).c0R : ℝ) = (lC.c0R : ℝ)-6595/100000000 - 7/2000000-5748/100000000+1568/100000000 by norm_num [lit,lC]]
  intro x hx
  linarith only [Chord.row0 x hx, Chord.row_change 0 x hx]

theorem ro1 (ι : Option Mode) : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm Chord.updatedA da1S Column.updatedV dv1S 1 x ≤ (lit ι).c1R := by
  rw [show ((lit ι).c1R : ℝ) = (lC.c1R : ℝ)-6595/100000000 - 7/2000000-5748/100000000+1568/100000000 by norm_num [lit,lC]]
  intro x hx
  linarith only [Chord.row1 x hx, Chord.row_change 1 x hx]

def Allowed (ι : Option Mode) : Test := fun N _ m _ _ s => frac N m ∈ Icc (0:ℝ) (51/500) ∧ accept ι N m s

theorem cmp_all (ev : Column.Evidence) (ι : Option Mode) : Cmp ι (Allowed ι) := by
  let B := bundle0 (d := nodeD P58 δc) (G := Gd) (R := Classical.choose (row_cap_exists 0))
    (C := Classical.choose (col_cap_exists 0)) (nc := nearData.nc) (oc := nearData.oc)
    (Classical.choose_spec (row_cap_exists 0)) (Classical.choose_spec (col_cap_exists 0))
    nearData.ho nearData.hn nearData.ha
  have hM : markCap B ≤ -976/1000 := max_le (max_le (nearData.hoc Sign.pos) (nearData.hoc Sign.neg)) nearData.hnc
  have h1 : Cmp ι (fun N p m _ _ s => frac N m ∈ Icc (0:ℝ) (14/1000) ∧
      (∀ i, ι = some i → (∑ j, F (s j)) ≤ threshold i * p)) := by
    cases ι with
    | none =>
      refine cmp_net none (a := 0) (b := 14/1000) (S := small none) (by norm_num)
        (by unfold small sigV sigJ1 sigR1 sigC1; fun_prop) plain_pos (fun _ _ _ _ _ _ h => h.1) ?_
      intro lo hi hlo hlh hhi hc
      exact bare1 (P := P58) B (fun _ => le_rfl) le_rfl le_rfl hM Chord.a_support nearData.ha1
        Column.v_support nearData.hv1 (lit none) hI1_lC (le0 none) hL1_lC (qu0 none) (qu1 none) hQ11_lC (ζ := 3/4)
        (by norm_num) (ro0 none) (ro1 none) (Column.cm0 ev none) (Column.cm1 ev none) (Column.cm2 ev none) hG_d hlo hlh (hhi.trans (by norm_num [aeQ]))
        (fun α ha => sub_nonneg.mp (hc α ha)) (fun _ _ _ _ _ _ h => h.2)
    | some i =>
      refine cmp_net (some i) (a := 0) (b := 14/1000) (S := tiny i) (by norm_num)
        (by unfold tiny sigV sigJ1 sigR1 sigC1; cases i <;> simp only [adj] <;> fun_prop) (tiny_pos i) (fun _ _ _ _ _ _ h => h.1) ?_
      intro lo hi hlo hlh hhi hc
      have hhi' : hi ≤ aeQ := hhi.trans (by norm_num [aeQ])
      exact tilt_sig1 (ι := i) (P := P58) B (fun _ => le_rfl) le_rfl le_rfl hM Chord.a_support nearData.ha1
        Column.v_support nearData.hv1 (lit (some i)) hI1_lC (le0 (some i)) hL1_lC (qu0 (some i)) (qu1 (some i)) hQ11_lC (ζ := 3/4)
        (by norm_num) (ro0 (some i)) (ro1 (some i)) (Column.cm0 ev (some i)) (Column.cm1 ev (some i)) (Column.cm2 ev (some i)) hG_d hlo hlh hhi'
        (Chord.shifted_tilt i _ (div_nonneg (hlo.trans hlh) (by norm_num [aeQ])))
        (fun α ha => sub_nonneg.mp (hc α ha)) (fun _ _ _ _ _ _ h => h.1.2 i rfl) (fun _ _ _ _ _ _ h => h.2)
  have h2 : Cmp ι (fun N _ m _ _ _ => frac N m ∈ Icc (14/1000:ℝ) aeQ) := by
    refine cmp_net ι (a := 14/1000) (b := aeQ) (S := small ι) (by norm_num [aeQ])
      (by unfold small sigV sigJ1 sigR1 sigC1; fun_prop) (small_pos ι) (fun _ _ _ _ _ _ h => h) ?_
    intro lo hi hlo hlh hhi hc
    exact bare1 (P := P58) B (fun _ => le_rfl) le_rfl le_rfl hM Chord.a_support nearData.ha1
      Column.v_support nearData.hv1 (lit ι) hI1_lC (le0 ι) hL1_lC (qu0 ι) (qu1 ι) hQ11_lC (ζ := 3/4)
      (by norm_num) (ro0 ι) (ro1 ι) (Column.cm0 ev ι) (Column.cm1 ev ι) (Column.cm2 ev ι) hG_d (le_trans (by norm_num) hlo) hlh hhi
      (fun α ha => sub_nonneg.mp (hc α ha)) (fun _ _ _ _ _ _ h => h.2)
  have h3 : Cmp ι (fun N _ m _ _ _ => frac N m ∈ Icc (aeQ:ℝ) a1Q) := by
    refine cmp_net ι (a := aeQ) (b := a1Q) (S := upper ι) (by norm_num [aeQ,a1Q])
      (by unfold upper sigV sigC2; fun_prop) (upper_pos ι) (fun _ _ _ _ _ _ h => h) ?_
    intro lo hi hlo hlh hhi hc
    exact bare2 (P := P58) B (fun _ => le_rfl) le_rfl le_rfl hM Chord.a_support nearData.ha1
      Column.v_support nearData.hv1 (lit ι) hI1_lC (le0 ι) hL1_lC (qu0 ι) (qu1 ι) hQ11_lC (ζ := 3/4)
      (by norm_num) (ro0 ι) (ro1 ι) (Column.cm0 ev ι) (Column.cm1 ev ι) (Column.cm2 ev ι) hG_d hlo hlh hhi
      (fun α ha => sub_nonneg.mp (hc α ha)) (fun _ _ _ _ _ _ h => h.2)
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε, h3 ε hε, eventually_gt_atTop 0] with N c1 c2 c3 hN
  intro p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hq
  obtain ⟨⟨h0,h51⟩,hg⟩ := hq
  rcases lt_or_ge (frac N m) (14/1000) with ht|ht
  · refine c1 p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase ⟨⟨h0,ht.le⟩,?_⟩
    intro i he; subst ι
    change Good i N m s at hg
    refine hg.resolve_left ?_
    unfold frac at ht
    rw [Shape58.n_eq] at ht
    push_cast at ht
    exact not_le.mpr ((div_lt_iff₀ (by positivity : (0:ℝ) < 58 * N)).mp ht)
  rcases le_total (frac N m) (aeQ:ℝ) with he|he
  · exact c2 p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase ⟨ht,he⟩
  · exact c3 p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase ⟨he,h51.trans a1Q_real.ge⟩

#print axioms cmp_all
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

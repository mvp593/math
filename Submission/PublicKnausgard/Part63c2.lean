/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c1
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
def BDRel : BD → BD' → Prop
  | BD.a x, BD'.a y => x = y
  | BD.r s ps, BD'.r s' sc sp => s = s' ∧ HasSpec ps (toSpec sc sp) ∧ (∀ z ∈ ps, (0 : ℚ) ≤ z.1)
  | BD.r s ps, BD'.rSum c1 sc1 sp1 c2 sc2 sp2 =>
      s = 1 ∧ ∃ ps1 ps2, ps = scalePcs c1 ps1 ++ scalePcs c2 ps2 ∧
        HasSpec ps1 (toSpec sc1 sp1) ∧ HasSpec ps2 (toSpec sc2 sp2) ∧
        (∀ z ∈ ps1, (0 : ℚ) ≤ z.1) ∧ (∀ z ∈ ps2, (0 : ℚ) ≤ z.1)
  | BD.r2 s ps1 ps2, BD'.r2 s' sc1 sp1 sc2 sp2 =>
      s = s' ∧ HasSpec ps1 (toSpec sc1 sp1) ∧ HasSpec ps2 (toSpec sc2 sp2) ∧
      (∀ z ∈ ps1, (0 : ℚ) ≤ z.1) ∧ (∀ z ∈ ps2, (0 : ℚ) ≤ z.1)
  | _, _ => False
def mulnz (c : ℚ) (f : Unit → ℚ) : ℚ := if c = 0 then 0 else c * f ()
theorem mulnz_eq (c x : ℚ) : mulnz c (fun _ => x) = c * x := by
  unfold mulnz; split_ifs with h
  · rw [h, zero_mul]
  · rfl
def tensFast (gI : Bool) (j : ℕ) (d1 d2 : BD') : ℚ :=
  match d1, d2 with
  | BD'.a a1, BD'.a a2 => a1 * a2 * g0q gI j
  | BD'.a a1, BD'.r s2 sc2 sp2 => mulnz (a1 * s2) fun _ => oneGZ gI j sc2 sp2
  | BD'.a a1, BD'.rSum c1 sc1 sp1 c2 sc2 sp2 =>
      mulnz (a1 * c1) (fun _ => oneGZ gI j sc1 sp1) + mulnz (a1 * c2) (fun _ => oneGZ gI j sc2 sp2)
  | BD'.a a1, BD'.r2 s2 sc2a sp2a sc2b sp2b => mulnz (a1 * s2) fun _ => twoGZ gI j sc2a sp2a sc2b sp2b
  | BD'.r s1 sc1 sp1, BD'.a a2 => mulnz (a2 * s1) fun _ => oneGZ gI j sc1 sp1
  | BD'.r s1 sc1 sp1, BD'.r s2 sc2 sp2 => mulnz (s1 * s2) fun _ => twoGZ gI j sc1 sp1 sc2 sp2
  | BD'.r s1 sc1 sp1, BD'.rSum c1 sc2a sp2a c2 sc2b sp2b =>
      mulnz (s1 * c1) (fun _ => twoGZ gI j sc2a sp2a sc1 sp1) +
        mulnz (s1 * c2) (fun _ => twoGZ gI j sc2b sp2b sc1 sp1)
  | BD'.r s1 sc1 sp1, BD'.r2 s2 sc2a sp2a sc2b sp2b =>
      mulnz (s1 * s2) fun _ => threeGZ gI j sc2a sp2a sc2b sp2b sc1 sp1
  | BD'.rSum c1 sc1 sp1 c2 sc2 sp2, BD'.a a2 =>
      mulnz (a2 * c1) (fun _ => oneGZ gI j sc1 sp1) + mulnz (a2 * c2) (fun _ => oneGZ gI j sc2 sp2)
  | BD'.rSum c1 sc1 sp1 c2 sc2 sp2, BD'.r s3 sc3 sp3 =>
      mulnz (s3 * c1) (fun _ => twoGZ gI j sc1 sp1 sc3 sp3) +
        mulnz (s3 * c2) (fun _ => twoGZ gI j sc2 sp2 sc3 sp3)
  | BD'.rSum _ _ _ _ _ _, BD'.rSum _ _ _ _ _ _ => 0
  | BD'.rSum _ _ _ _ _ _, BD'.r2 _ _ _ _ _ => 0
  | BD'.r2 s1 sc1a sp1a sc1b sp1b, BD'.a a2 => mulnz (a2 * s1) fun _ => twoGZ gI j sc1a sp1a sc1b sp1b
  | BD'.r2 s1 sc1a sp1a sc1b sp1b, BD'.r s2 sc2 sp2 =>
      mulnz (s1 * s2) fun _ => threeGZ gI j sc1a sp1a sc1b sp1b sc2 sp2
  | BD'.r2 _ _ _ _ _, BD'.rSum _ _ _ _ _ _ => 0
  | BD'.r2 _ _ _ _ _, BD'.r2 _ _ _ _ _ => 0
theorem tens_eq_tensFast_rSum_r {s1 s2 c1 c2 sc1 sc2 sc3 : ℚ}
    {ps1 ps2 ps3 : List (ℚ × List ℚ)} {sp1 sp2 sp3 : List (ℕ × ℕ × ℤ)}
    (hs1 : s1 = 1) (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (h3 : HasSpec ps3 (toSpec sc3 sp3))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (hp2 : ∀ z ∈ ps2, (0 : ℚ) ≤ z.1)
    (gI : Bool) (j : ℕ) :
    tens gI j (BD.r s1 (scalePcs c1 ps1 ++ scalePcs c2 ps2)) (BD.r s2 ps3) =
      tensFast gI j (BD'.rSum c1 sc1 sp1 c2 sc2 sp2) (BD'.r s2 sc3 sp3) := by
  subst hs1
  dsimp only [tens, tensFast]
  rw [one_mul, mulnz_eq, mulnz_eq, twoG_append_l, twoG_scalePcs_l gI j c1 ps1 ps3 h3 hp1,
    twoG_scalePcs_l gI j c2 ps2 ps3 h3 hp2, twoG_eq_twoGZ h1 h3 hp1, twoG_eq_twoGZ h2 h3 hp2,
    mul_add, mul_assoc, mul_assoc]
theorem tens_eq_tensFast_rSum_a {s1 a2 c1 c2 sc1 sc2 : ℚ}
    {ps1 ps2 : List (ℚ × List ℚ)} {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (hs1 : s1 = 1) (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (gI : Bool) (j : ℕ) :
    tens gI j (BD.r s1 (scalePcs c1 ps1 ++ scalePcs c2 ps2)) (BD.a a2) =
      tensFast gI j (BD'.rSum c1 sc1 sp1 c2 sc2 sp2) (BD'.a a2) := by
  subst hs1
  dsimp only [tens, tensFast]
  rw [mul_one, mulnz_eq, mulnz_eq, oneG_append, oneG_scalePcs, oneG_scalePcs,
    oneG_eq_oneGZ h1, oneG_eq_oneGZ h2, mul_add, mul_assoc, mul_assoc]
def isBasicBD : BD' → Prop
  | BD'.a _ => True
  | BD'.r _ _ _ => True
  | _ => False
theorem tens_eq_tensFast {d1 d2 : BD} {d1' d2' : BD'} (h1 : BDRel d1 d1') (h2 : BDRel d2 d2')
    (hn : isBasicBD d2') (gI : Bool) (j : ℕ) : tens gI j d1 d2 = tensFast gI j d1' d2' := by
  cases d1 <;> cases d1' <;> cases d2 <;> cases d2' <;> simp only [BDRel, isBasicBD] at h1 h2 hn
  · subst h1; subst h2; rfl
  · rcases h2 with ⟨rfl, hs2, _⟩; subst h1
    dsimp only [tens, tensFast]; rw [mulnz_eq, oneG_eq_oneGZ hs2]
  · rcases h1 with ⟨rfl, hs1, _⟩; subst h2
    dsimp only [tens, tensFast]; rw [mulnz_eq, oneG_eq_oneGZ hs1]
  · rcases h1 with ⟨rfl, hs1, hp1⟩; rcases h2 with ⟨rfl, hs2, _⟩
    dsimp only [tens, tensFast]; rw [mulnz_eq, twoG_eq_twoGZ hs1 hs2 hp1]
  · rcases h1 with ⟨rfl, ps1, ps2, rfl, hs1, hs2, _, _⟩; subst h2
    exact tens_eq_tensFast_rSum_a rfl hs1 hs2 gI j
  · rcases h1 with ⟨rfl, ps1, ps2, rfl, hs1, hs2, hp1, hp2⟩; rcases h2 with ⟨rfl, hs3, _⟩
    exact tens_eq_tensFast_rSum_r rfl hs1 hs2 hs3 hp1 hp2 gI j
  · rcases h1 with ⟨rfl, hs1a, hs1b, hp1a, _⟩; subst h2
    dsimp only [tens, tensFast]; rw [mulnz_eq, twoG_eq_twoGZ hs1a hs1b hp1a]
  · rcases h1 with ⟨rfl, hs1a, hs1b, hp1a, hp1b⟩; rcases h2 with ⟨rfl, hs2, _⟩
    dsimp only [tens, tensFast]; rw [mulnz_eq, threeG_eq_threeGZ hs1a hs1b hs2 hp1a hp1b]
def bdataFastE (w : ℕ) : BD' := BD'.a (w0 w)
def bdataFastJ (x : ℕ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (k w : ℕ) : BD' :=
  match k with
  | 0 => BD'.a (momJF x w)
  | _ + 1 => BD'.r (w0 w) sc sp
def bdataFastJ2 (x1 x2 : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ))
    (sc2 : ℚ) (sp2 : List (ℕ × ℕ × ℤ)) (k w : ℕ) : BD' :=
  match k with
  | 0 => BD'.a (momJ2F x1 x2 w)
  | 1 => BD'.rSum (momJF x2 w) sc1 sp1 (momJF x1 w) sc2 sp2
  | _ + 2 => BD'.r2 (2 * w0 w) sc1 sp1 sc2 sp2
theorem bdRel_J {x : ℕ} {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (hf : fastSpec x = some (ps, sc, sp)) (hs : HasSpec ps (toSpec sc sp))
    (hp : ∀ z ∈ ps, (0 : ℚ) ≤ z.1) (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDRel (bdata (LD.J ps) k w) (bdataFastJ x sc sp k w) := by
  cases k with
  | zero => exact momJ_eq_momJF hf hw
  | succ k' => exact ⟨rfl, hs, hp⟩
theorem bdRel_J2 {x1 x2 : ℕ} {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (hf1 : fastSpec x1 = some (ps1, sc1, sp1)) (hf2 : fastSpec x2 = some (ps2, sc2, sp2))
    (hs1 : HasSpec ps1 (toSpec sc1 sp1)) (hs2 : HasSpec ps2 (toSpec sc2 sp2))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (hp2 : ∀ z ∈ ps2, (0 : ℚ) ≤ z.1)
    (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDRel (bdata (LD.J2 ps1 ps2) k w) (bdataFastJ2 x1 x2 sc1 sp1 sc2 sp2 k w) := by
  cases k with
  | zero => exact momJ2_eq_momJ2F hf1 hf2 hw
  | succ k' =>
    cases k' with
    | zero =>
      dsimp only [bdata, bdataFastJ2, BDRel]
      rw [momJ_eq_momJF hf1 hw, momJ_eq_momJF hf2 hw]
      exact ⟨rfl, ps1, ps2, rfl, hs1, hs2, hp1, hp2⟩
    | succ k'' => exact ⟨rfl, hs1, hs2, hp1, hp2⟩
def term7Fast (f1 f2 : ℕ → ℕ → BD') (j k1 k2 : ℕ) : ℚ :=
  tensFast false j (f1 k1 1) (f2 k2 0) + tensFast false j (f1 k1 0) (f2 k2 1)
    - 1 / 2 * tensFast false j (f1 k1 0) (f2 k2 0) + tensFast false j (f1 k1 2) (f2 k2 2)
    + tensFast true j (f1 k1 0) (f2 k2 0) - tensFast true j (f1 k1 2) (f2 k2 0)
    - tensFast true j (f1 k1 0) (f2 k2 2)
theorem term7_eq_term7Fast {L1 L2 : LD} {f1 f2 : ℕ → ℕ → BD'}
    (h1 : ∀ k w, w < 3 → BDRel (bdata L1 k w) (f1 k w))
    (h2 : ∀ k w, w < 3 → BDRel (bdata L2 k w) (f2 k w))
    (hn2 : ∀ k w, isBasicBD (f2 k w))
    (j k1 k2 : ℕ) : term7 L1 L2 j k1 k2 = term7Fast f1 f2 j k1 k2 := by
  have w0 : (0 : ℕ) < 3 := by decide
  have w1 : (1 : ℕ) < 3 := by decide
  have w2 : (2 : ℕ) < 3 := by decide
  unfold term7 term7Fast
  rw [tens_eq_tensFast (h1 k1 1 w1) (h2 k2 0 w0) (hn2 k2 0),
    tens_eq_tensFast (h1 k1 0 w0) (h2 k2 1 w1) (hn2 k2 1),
    tens_eq_tensFast (h1 k1 0 w0) (h2 k2 0 w0) (hn2 k2 0),
    tens_eq_tensFast (h1 k1 2 w2) (h2 k2 2 w2) (hn2 k2 2),
    tens_eq_tensFast (h1 k1 0 w0) (h2 k2 0 w0) (hn2 k2 0),
    tens_eq_tensFast (h1 k1 2 w2) (h2 k2 0 w0) (hn2 k2 0),
    tens_eq_tensFast (h1 k1 0 w0) (h2 k2 2 w2) (hn2 k2 2)]
theorem term7Fast_J2_J_21 (x1 x2 x3 : ℕ) (sc1 sc2 sc3 : ℚ)
    (sp1 sp2 sp3 : List (ℕ × ℕ × ℤ)) (j : ℕ) :
    term7Fast (bdataFastJ2 x1 x2 sc1 sp1 sc2 sp2) (bdataFastJ x3 sc3 sp3) j 2 1 =
      threeGZ false j sc1 sp1 sc2 sp2 sc3 sp3 + 2 * threeGZ true j sc1 sp1 sc2 sp2 sc3 sp3 := by
  dsimp only [term7Fast, bdataFastJ2, bdataFastJ, tensFast, mulnz]
  have hw0 : w0 0 = 1 := rfl
  have hw1 : w0 1 = 1 / 2 := rfl
  have hw2 : w0 2 = 0 := rfl
  rw [hw0, hw1, hw2]
  have h1 : (2 : ℚ) * (1 / 2) * 1 = 1 := by decide +kernel
  have h2 : (2 : ℚ) * 1 * (1 / 2) = 1 := by decide +kernel
  have h3 : (2 : ℚ) * 1 * 1 = 2 := by decide +kernel
  have h4 : (2 : ℚ) * 0 * 0 = 0 := by decide +kernel
  have h5 : (2 : ℚ) * 0 * 1 = 0 := by decide +kernel
  have h6 : (2 : ℚ) * 1 * 0 = 0 := by decide +kernel
  rw [h1, h2, h3, h4, h5, h6]
  have h1ne : (1 : ℚ) ≠ 0 := by decide +kernel
  have h2ne : (2 : ℚ) ≠ 0 := by decide +kernel
  simp only [h1ne, h2ne, ite_true, ite_false, one_mul, add_zero, sub_zero]
  rw [← mul_assoc (1 / 2 : ℚ), show (1 / 2 : ℚ) * 2 = 1 by decide +kernel, one_mul, add_sub_cancel_right]
def term7FastJ3 (x1 x2 x3 : ℕ) (sc1 sc2 sc3 : ℚ)
    (sp1 sp2 sp3 : List (ℕ × ℕ × ℤ)) (j k1 k2 : ℕ) : ℚ :=
  if k1 = 2 ∧ k2 = 1 then
    threeGZ false j sc1 sp1 sc2 sp2 sc3 sp3 + 2 * threeGZ true j sc1 sp1 sc2 sp2 sc3 sp3
  else
    term7Fast (bdataFastJ2 x1 x2 sc1 sp1 sc2 sp2) (bdataFastJ x3 sc3 sp3) j k1 k2
theorem term7FastJ3_eq (x1 x2 x3 : ℕ) (sc1 sc2 sc3 : ℚ)
    (sp1 sp2 sp3 : List (ℕ × ℕ × ℤ)) (j k1 k2 : ℕ) :
    term7Fast (bdataFastJ2 x1 x2 sc1 sp1 sc2 sp2) (bdataFastJ x3 sc3 sp3) j k1 k2 =
      term7FastJ3 x1 x2 x3 sc1 sc2 sc3 sp1 sp2 sp3 j k1 k2 := by
  unfold term7FastJ3
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact term7Fast_J2_J_21 x1 x2 x3 sc1 sc2 sc3 sp1 sp2 sp3 j
  · rfl
theorem fastSpec_sound (kq : List ℚ) {x : ℕ} {ps : List (ℚ × List ℚ)} {sc : ℚ}
    {sp : List (ℕ × ℕ × ℤ)} (h : fastSpec x = some (ps, sc, sp)) :
    ldOf kq x = LD.J ps ∧ HasSpec ps (toSpec sc sp) ∧ (∀ z ∈ ps, (0 : ℚ) ≤ z.1) := by
  unfold fastSpec at h
  split_ifs at h with h0 h1 h2 h3 h8
  · cases h; refine ⟨by unfold ldOf; simp [h0], hasSpec_j0, ?_⟩
    intro z hz; simp at hz; subst hz; decide +kernel
  · cases h; refine ⟨by unfold ldOf; simp [h1], hasSpec_j1, ?_⟩
    intro z hz; simp at hz; subst hz; decide +kernel
  · cases h; refine ⟨by unfold ldOf; simp [h2], hasSpec_j2, ?_⟩
    intro z hz; simp at hz; subst hz; decide +kernel
  · cases h; refine ⟨by unfold ldOf; simp [h3], hasSpec_j3, ?_⟩
    intro z hz; simp at hz; subst hz; decide +kernel
  · cases h
    have hne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 := by omega
    refine ⟨?_, hasSpec_hatPcs _, nonneg_hatPcs _⟩
    unfold ldOf
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, h8.2, ite_false, ite_true]
end FastJ
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

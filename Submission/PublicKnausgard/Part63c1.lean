/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63b
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
def momJTab : List (List ℚ) := [
  [(1 / 2), (5 / 48), (1 / 8)],
  [(1 / 8), (5 / 384), (1 / 24)],
  [(19 / 36), (317 / 2880), (19 / 144)],
  [(1 / 64), (1 / 3840), (1 / 160)],
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
  [(1 / 40), (773 / 64000), (1 / 2400)],
  [(1 / 20), (2153 / 96000), (1 / 400)],
  [(1 / 20), (379 / 19200), (1 / 200)],
  [(1 / 20), (13 / 768), (3 / 400)],
  [(1 / 20), (1343 / 96000), (1 / 100)],
  [(1 / 20), (1049 / 96000), (1 / 80)],
  [(1 / 20), (743 / 96000), (3 / 200)],
  [(1 / 20), (17 / 3840), (7 / 400)],
  [(1 / 20), (19 / 19200), (1 / 50)],
  [(1 / 20), (-601 / 96000), (1 / 40)],
  [(1 / 20), (-967 / 96000), (11 / 400)],
  [(1 / 20), (-269 / 19200), (3 / 100)],
  [(1 / 20), (-347 / 19200), (13 / 400)],
  [(1 / 20), (-2137 / 96000), (7 / 200)],
  [(1 / 20), (-2551 / 96000), (3 / 80)],
  [(1 / 20), (-2977 / 96000), (1 / 25)],
  [(1 / 20), (-683 / 19200), (17 / 400)],
  [(1 / 20), (-773 / 19200), (9 / 200)],
  [(1 / 20), (-4327 / 96000), (19 / 400)]
]
def momJF (x w : ℕ) : ℚ := (momJTab.getD x []).getD w 0
def momJ2F (x1 x2 w : ℕ) : ℚ :=
  let m10 := momJF x1 0
  let m20 := momJF x2 0
  match w with
  | 0 => 2 * m10 * m20
  | 1 => 2 * (momJF x1 1 * m20 + m10 * momJF x2 1 - 1 / 2 * m10 * m20 + momJF x1 2 * momJF x2 2)
  | _ => 2 * (momJF x1 2 * m20 + m10 * momJF x2 2)
def fastSpec (x : ℕ) : Option (List (ℚ × List ℚ) × ℚ × List (ℕ × ℕ × ℤ)) :=
  if x = 0 then some ([(1 / 2, [1])], 1, [(0, 0, 1)])
  else if x = 1 then some ([(1 / 2, [0, 1])], 1, [(0, 1, 1)])
  else if x = 2 then some ([(1 / 2, [1, 2 / 3, -4 / 3])], 1 / 3, [(0, 0, 3), (0, 1, 2), (0, 2, -8)])
  else if x = 3 then some ([(1 / 2, [0, 0, 0, 1])], 1, [(0, 3, 6)])
  else if 8 ≤ x ∧ x < 27 then some (hatPcs (hnode (x - 8)), 1, hatSpecZ (hnode (x - 8)))
  else none
def momJFChkB (x w : ℕ) : Bool :=
  match fastSpec x with
  | some (ps, _, _) => decide (momJ ps (wJ w) = momJF x w)
  | none => true
theorem momJF_chk : ∀ x < 27, ∀ w < 3, momJFChkB x w = true := by decide +kernel
theorem fastSpec_lt {x : ℕ} {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : fastSpec x = some (ps, sc, sp)) : x < 27 := by
  unfold fastSpec at h
  split_ifs at h with h0 h1 h2 h3 h8
  · omega
  · omega
  · omega
  · omega
  · exact h8.2
theorem momJ_eq_momJF {x : ℕ} {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : fastSpec x = some (ps, sc, sp)) {w : ℕ} (hw : w < 3) : momJ ps (wJ w) = momJF x w := by
  have hc := momJF_chk x (fastSpec_lt h) w hw
  unfold momJFChkB at hc
  rw [h] at hc
  exact of_decide_eq_true hc
theorem momJ2_eq_momJ2F {x1 x2 : ℕ} {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : fastSpec x1 = some (ps1, sc1, sp1)) (h2 : fastSpec x2 = some (ps2, sc2, sp2))
    {w : ℕ} (hw : w < 3) : momJ2 ps1 ps2 w = momJ2F x1 x2 w := by
  have hm10 := momJ_eq_momJF h1 (show 0 < 3 by decide)
  have hm11 := momJ_eq_momJF h1 (show 1 < 3 by decide)
  have hm12 := momJ_eq_momJF h1 (show 2 < 3 by decide)
  have hm20 := momJ_eq_momJF h2 (show 0 < 3 by decide)
  have hm21 := momJ_eq_momJF h2 (show 1 < 3 by decide)
  have hm22 := momJ_eq_momJF h2 (show 2 < 3 by decide)
  match w, hw with
  | 0, _ =>
    change 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) = 2 * momJF x1 0 * momJF x2 0
    rw [hm10, hm20]
  | 1, _ =>
    change 2 * (momJ ps1 (wJ 1) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 1) -
      1 / 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) + momJ ps1 (wJ 2) * momJ ps2 (wJ 2)) =
      2 * (momJF x1 1 * momJF x2 0 + momJF x1 0 * momJF x2 1 -
      1 / 2 * momJF x1 0 * momJF x2 0 + momJF x1 2 * momJF x2 2)
    rw [hm10, hm11, hm12, hm20, hm21, hm22]
  | 2, _ =>
    change 2 * (momJ ps1 (wJ 2) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 2)) =
      2 * (momJF x1 2 * momJF x2 0 + momJF x1 0 * momJF x2 2)
    rw [hm10, hm12, hm20, hm22]
  | _ + 3, h => exact absurd h (by omega)
inductive BD' where
  | a : ℚ → BD'
  | r : ℚ → ℚ → List (ℕ × ℕ × ℤ) → BD'
  | rSum : ℚ → ℚ → List (ℕ × ℕ × ℤ) → ℚ → ℚ → List (ℕ × ℕ × ℤ) → BD'
  | r2 : ℚ → ℚ → List (ℕ × ℕ × ℤ) → ℚ → List (ℕ × ℕ × ℤ) → BD'
end FastJ
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

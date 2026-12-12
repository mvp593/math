/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c2
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
def detWFast (kq : List ℚ) (w : List ℕ) (j : ℕ) : ℚ :=
  match w with
  | [a] =>
    match fastSpec a with
    | some (_, sc1, sp1) =>
      (1 / ((Nat.factorial 1 * Nat.factorial 0 : ℕ) : ℚ)) *
        sumN 2 fun k1 => sumN 1 fun k2 =>
          (-1) ^ (k1 + k2) * ((Nat.choose 1 k1 * Nat.choose 0 k2 : ℕ) : ℚ) *
            term7Fast (bdataFastJ a sc1 sp1) (fun _ => bdataFastE) j k1 k2
    | none => detW kq w j
  | [a, b] =>
    match fastSpec a, fastSpec b with
    | some (_, sc1, sp1), some (_, sc2, sp2) =>
      (1 / ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℚ)) *
        sumN 2 fun k1 => sumN 2 fun k2 =>
          (-1) ^ (k1 + k2) * ((Nat.choose 1 k1 * Nat.choose 1 k2 : ℕ) : ℚ) *
            term7Fast (bdataFastJ a sc1 sp1) (bdataFastJ b sc2 sp2) j k1 k2
    | _, _ => detW kq w j
  | [a, b, c] =>
    match fastSpec a, fastSpec b, fastSpec c with
    | some (_, sc1, sp1), some (_, sc2, sp2), some (_, sc3, sp3) =>
      (1 / ((Nat.factorial 2 * Nat.factorial 1 : ℕ) : ℚ)) *
        sumN 3 fun k1 => sumN 2 fun k2 =>
          (-1) ^ (k1 + k2) * ((Nat.choose 2 k1 * Nat.choose 1 k2 : ℕ) : ℚ) *
            term7FastJ3 a b c sc1 sc2 sc3 sp1 sp2 sp3 j k1 k2
    | _, _, _ => detW kq w j
  | _ => detW kq w j
theorem sumN_congr {N : ℕ} {f g : ℕ → ℚ} (h : ∀ k, f k = g k) : sumN N f = sumN N g := by
  induction N with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· + ·) ih (h n)
end FastJ
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

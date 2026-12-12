/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c3a
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
theorem detW_eq_detWFast (kq : List ℚ) (w : List ℕ) (j : ℕ) :
    detW kq w j = detWFast kq w j := by
  match w with
  | [] => rfl
  | [a] =>
    dsimp only [detWFast]
    cases hfa : fastSpec a with
    | none => rfl
    | some p =>
      rcases p with ⟨ps1, sc1, sp1⟩
      rcases fastSpec_sound kq hfa with ⟨hld1, hs1, hp1⟩
      change detQ (ldOf kq a) LD.E j = _
      rw [hld1]; unfold detQ; simp only [LD.deg]; congr 1
      refine sumN_congr fun k1 => sumN_congr fun k2 => congrArg _ ?_
      exact term7_eq_term7Fast (L2 := LD.E) (f2 := fun _ => bdataFastE)
        (fun k _ hw => bdRel_J hfa hs1 hp1 k hw) (fun _ _ _ => rfl) (fun _ _ => trivial) j k1 k2
  | [a, b] =>
    dsimp only [detWFast]
    cases hfa : fastSpec a with
    | none => rfl
    | some pa =>
      cases hfb : fastSpec b with
      | none => rfl
      | some pb =>
        rcases pa with ⟨ps1, sc1, sp1⟩; rcases pb with ⟨ps2, sc2, sp2⟩
        rcases fastSpec_sound kq hfa with ⟨hld1, hs1, hp1⟩
        rcases fastSpec_sound kq hfb with ⟨hld2, hs2, hp2⟩
        change detQ (ldOf kq a) (ldOf kq b) j = _
        rw [hld1, hld2]; unfold detQ; simp only [LD.deg]; congr 1
        refine sumN_congr fun k1 => sumN_congr fun k2 => congrArg _ ?_
        exact term7_eq_term7Fast (fun k _ hw => bdRel_J hfa hs1 hp1 k hw)
          (fun k _ hw => bdRel_J hfb hs2 hp2 k hw) (fun k _ => by cases k <;> trivial) j k1 k2
  | [a, b, c] =>
    dsimp only [detWFast]
    cases hfa : fastSpec a with
    | none => rfl
    | some pa =>
      cases hfb : fastSpec b with
      | none => rfl
      | some pb =>
        cases hfc : fastSpec c with
        | none => rfl
        | some pc =>
          rcases pa with ⟨ps1, sc1, sp1⟩; rcases pb with ⟨ps2, sc2, sp2⟩; rcases pc with ⟨ps3, sc3, sp3⟩
          rcases fastSpec_sound kq hfa with ⟨hld1, hs1, hp1⟩
          rcases fastSpec_sound kq hfb with ⟨hld2, hs2, hp2⟩
          rcases fastSpec_sound kq hfc with ⟨hld3, hs3, hp3⟩
          change detQ (ldPair kq a b) (ldOf kq c) j = _
          unfold ldPair; rw [hld1, hld2, hld3]; change detQ (LD.J2 ps1 ps2) (LD.J ps3) j = _
          unfold detQ; simp only [LD.deg]; congr 1
          refine sumN_congr fun k1 => sumN_congr fun k2 => congrArg _ ?_
          rw [term7_eq_term7Fast (fun k _ hw => bdRel_J2 hfa hfb hs1 hs2 hp1 hp2 k hw)
            (fun k _ hw => bdRel_J hfc hs3 hp3 k hw) (fun k _ => by cases k <;> trivial), term7FastJ3_eq]
  | _ :: _ :: _ :: _ :: _ => rfl
end FastJ
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

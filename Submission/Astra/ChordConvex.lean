/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordCore
import Submission.CatalanMeasure.GenD.Signed.RouteI.T4Instance
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf T4Instance CompactHf
set_option maxHeartbeats 1200000

def atQ : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: t, u => a + u * atQ t u

noncomputable section
theorem at_cast (p : List ℤ) (u : ℚ) : evalZ p u = atQ p u := by
  induction p with
  | nil => simp [atQ,evalZ]
  | cons a t ih => simp only [evalZ,atQ,ih]; push_cast; rfl

theorem positive {p : List ℤ} (h : checkZ p 10 0 0 = true) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ evalZ p u := checkZ_sound h (by simpa using h0) (by simpa using h1)

theorem smooth_of (C : Cov) (G : ℝ → ℝ) (F : List ℤ) (D : ℤ) (hd : 0 < D)
    (hs : C.s = 39/29)
    (he : ∀ u : ℝ, -rawQ C.Cl 0 ((C.α:ℝ)*u+C.β) + G u = evalZ F u / D)
    (hc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ 29 * evalZ (derivZ (derivZ F)) u * (1+u^2)^2 - 78*D*(1-u^2)) : Smooth C G := by
  intro b a hb hab ha
  have hp : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have h : (0:ℝ) < D := by exact_mod_cast hd
  have sm : CE (fun x => -(39/29) * Real.log (1+x^2) + evalZ F x / D) b a (0 * (a-b)^2 / 8) := by
    refine CE_of_deriv2 (f' := fun x => -(39/29) * (2*x/(1+x^2)) + evalZ (derivZ F) x / D)
      (f'' := fun x => -(39/29) * ((2*(1+x^2) - 2*x*(2*x))/(1+x^2)^2) + evalZ (derivZ (derivZ F)) x / D)
      hab le_rfl ?_ ?_ ?_
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => 1 + x^2) (2*x) x := by
        refine ((hasDerivAt_pow 2 x).const_add 1).congr_deriv ?_
        push_cast; ring
      exact ((h1.log (hp x).ne').const_mul (-(39/29))).add ((hasDerivAt_evalZ F x).div_const D)
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => 1 + x^2) (2*x) x := by
        refine ((hasDerivAt_pow 2 x).const_add 1).congr_deriv ?_
        push_cast; ring
      have h2 : HasDerivAt (fun x : ℝ => 2*x) 2 x := by
        refine ((hasDerivAt_id x).const_mul 2).congr_deriv ?_; ring
      exact ((h2.div h1 (hp x).ne').const_mul (-(39/29))).add ((hasDerivAt_evalZ (derivZ F) x).div_const D)
    · intro x hx
      have hx' := hc x (hb.le.trans hx.1) (hx.2.trans ha)
      have := hp x
      rw [neg_zero]; field_simp; linarith only [hx']
  rw [zero_mul,zero_div] at sm
  refine sm.congr hab.le ?_
  intro y _
  rw [add_assoc,he,hs]; push_cast; rfl

#print axioms smooth_of
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

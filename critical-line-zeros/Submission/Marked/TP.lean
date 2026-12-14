/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.SumN
set_option maxHeartbeats 4000000
section Src_MarkedMainTPLead

open MeasureTheory Complex Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
set_option Elab.async false
namespace Distinct67.MarkedGram
open BHB BHB.MT BHB.MTP
private theorem isCompact_sqBdy (r : ℝ) : IsCompact (BHB.MTP.sqBdy r) := by
  have hcl : IsClosed (BHB.MTP.sqBdy r) :=
    isClosed_singleton.preimage (by fun_prop : Continuous fun ε : ℂ => max |ε.re| |ε.im|)
  apply Metric.isCompact_of_isClosed_isBounded hcl
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 / 2 * r)).subset fun ε hε => ?_
  simpa using BHB.MTP.norm_le_of_mem_sqBdy hε
def PPPoly (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, P.eval u
def m00 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.derivative.eval (1 - σ₁ - u) * P₂.derivative.eval (1 - σ₂ - u)
def m10 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.eval (1 - σ₁ - u) * P₂.derivative.eval (1 - σ₂ - u)
def m01 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.derivative.eval (1 - σ₁ - u) * P₂.eval (1 - σ₂ - u)
def m11 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.eval (1 - σ₁ - u) * P₂.eval (1 - σ₂ - u)
def m02 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.derivative.eval (1 - σ₁ - u) * PPPoly P₂ (1 - σ₂ - u)
def m12 (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), P₁.eval (1 - σ₁ - u) * PPPoly P₂ (1 - σ₂ - u)
def a5Core (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  6 * m00 P₁ P₂ σ₁ σ₂
def b5Core (P₁ P₂ : Polynomial ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  -3 * m00 P₁ P₂ σ₁ σ₂
def a4Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  4 * m10 P₁ P₂ σ₁ σ₂ - 2 * m01 P₁ P₂ σ₁ σ₂ + (2 * α₀ + 3 * β₀) * m00 P₁ P₂ σ₁ σ₂
def b4Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  -2 * m10 P₁ P₂ σ₁ σ₂ + m01 P₁ P₂ σ₁ σ₂ + (β₀ - α₀) * m00 P₁ P₂ σ₁ σ₂
def a3Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  -2 * m02 P₁ P₂ σ₁ σ₂ + (2 * α₀ + β₀) * m10 P₁ P₂ σ₁ σ₂
    + (3 * β₀ - 2 * α₀) * m01 P₁ P₂ σ₁ σ₂ + 2 * α₀ * β₀ * m00 P₁ P₂ σ₁ σ₂
def b3Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  m02 P₁ P₂ σ₁ σ₂ + (β₀ - α₀) * m10 P₁ P₂ σ₁ σ₂ + (α₀ - β₀) * m01 P₁ P₂ σ₁ σ₂
def a2Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  -2 * m12 P₁ P₂ σ₁ σ₂ + (3 * β₀ - 2 * α₀) * m11 P₁ P₂ σ₁ σ₂ + 2 * α₀ * β₀ * m10 P₁ P₂ σ₁ σ₂
def b2Core (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  m12 P₁ P₂ σ₁ σ₂ + (α₀ - β₀) * m11 P₁ P₂ σ₁ σ₂
def XiCore (P₁ P₂ : Polynomial ℝ) (ly α₀ β₀ σ₁ σ₂ : ℝ) (ε : ℂ) : ℂ :=
  exp (-ε * ((ly * α₀ : ℝ) : ℂ))
      * ((a5Core P₁ P₂ σ₁ σ₂ : ℂ) / ((ly : ℂ) * ε ^ 5)
        + (a4Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) / ε ^ 4
        + (a3Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) / ε ^ 3
        + (a2Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) ^ 2 / ε ^ 2)
  + exp (ε * ((ly * (β₀ - α₀) : ℝ) : ℂ))
      * ((b5Core P₁ P₂ σ₁ σ₂ : ℂ) / ((ly : ℂ) * ε ^ 5)
        + (b4Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) / ε ^ 4
        + (b3Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) / ε ^ 3
        + (b2Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) ^ 2 / ε ^ 2)
def lpCore (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ L₀ ly : ℝ) : ℝ :=
  a5Core P₁ P₂ σ₁ σ₂ / ly * (L₀ - ly * α₀) ^ 4 / 24
  + a4Core P₁ P₂ α₀ β₀ σ₁ σ₂ * (L₀ - ly * α₀) ^ 3 / 6
  + a3Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ly * (L₀ - ly * α₀) ^ 2 / 2
  + a2Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ly ^ 2 * (L₀ - ly * α₀)
  + b5Core P₁ P₂ σ₁ σ₂ / ly * (L₀ + ly * (β₀ - α₀)) ^ 4 / 24
  + b4Core P₁ P₂ α₀ β₀ σ₁ σ₂ * (L₀ + ly * (β₀ - α₀)) ^ 3 / 6
  + b3Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ly * (L₀ + ly * (β₀ - α₀)) ^ 2 / 2
  + b2Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ly ^ 2 * (L₀ + ly * (β₀ - α₀))
def XiMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (ly : ℝ) (ε : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ((t₁.kh.eval u : ℝ) : ℂ)
    * (XiCore t₁.q P₂ ly u 0 u 0 ε - XiCore t₁.q P₂ ly 0 0 u u ε)
def XiUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (ly : ℝ) (ε : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ((t₂.kh.eval u : ℝ) : ℂ)
    * (XiCore P₁ t₂.q ly 0 u 0 u ε - XiCore P₁ t₂.q ly 0 0 u u ε)
def XiMM (t₁ t₂ : MarkTerm) (ly : ℝ) (ε : ℂ) : ℂ :=
  (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
      ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
        * XiCore t₁.q t₂.q ly u u' u u' ε)
  + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
      ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
        * (XiCore t₁.q t₂.q ly 0 0 (u + u') (u + u') ε
          - XiCore t₁.q t₂.q ly u 0 (u + u') u' ε
          - XiCore t₁.q t₂.q ly 0 u' u (u + u') ε))
  + (∫ u in (0 : ℝ)..1,
      ((u * t₁.kh.eval u * t₂.kh.eval u : ℝ) : ℂ)
        * XiCore t₁.q t₂.q ly 0 0 u u ε)
def XiMarked (g : MarkedTap) (ly : ℝ) (ε : ℂ) : ℂ :=
  XiCore g.f g.f ly 0 0 0 0 ε
    + (g.marks.map fun t₁ => XiMU t₁ g.f ly ε).sum
    + (g.marks.map fun t₂ => XiUM g.f t₂ ly ε).sum
    + (g.marks.map fun t₁ => (g.marks.map fun t₂ => XiMM t₁ t₂ ly ε).sum).sum
def lpMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (L₀ ly : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, t₁.kh.eval u
    * (lpCore t₁.q P₂ u 0 u 0 L₀ ly - lpCore t₁.q P₂ 0 0 u u L₀ ly)
def lpUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (L₀ ly : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, t₂.kh.eval u
    * (lpCore P₁ t₂.q 0 u 0 u L₀ ly - lpCore P₁ t₂.q 0 0 u u L₀ ly)
def lpMM (t₁ t₂ : MarkTerm) (L₀ ly : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
      t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' L₀ ly)
  + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') L₀ ly
          - lpCore t₁.q t₂.q u 0 (u + u') u' L₀ ly
          - lpCore t₁.q t₂.q 0 u' u (u + u') L₀ ly))
  + (∫ u in (0 : ℝ)..1,
      (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u L₀ ly)
def leadPolyMarked (g : MarkedTap) (L₀ ly : ℝ) : ℝ :=
  lpCore g.f g.f 0 0 0 0 L₀ ly
    + (g.marks.map fun t₁ => lpMU t₁ g.f L₀ ly).sum
    + (g.marks.map fun t₂ => lpUM g.f t₂ L₀ ly).sum
    + (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
def cPMarked (g : MarkedTap) (θ : ℝ) : ℝ :=
  -2 * leadPolyMarked g 1 θ
def c2Marked (g : MarkedTap) (θ : ℝ) : ℝ :=
  cMMarked g θ + cPMarked g θ
namespace TPL
theorem hasDerivAt_PPPoly (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (PPPoly P) (P.eval x) x :=
  intervalIntegral.integral_hasDerivAt_right (P.continuous.intervalIntegrable 0 x)
    (P.continuous.stronglyMeasurableAtFilter volume (nhds x)) P.continuous.continuousAt
theorem PPPoly_zero (P : Polynomial ℝ) : PPPoly P 0 = 0 :=
  intervalIntegral.integral_same
theorem continuous_PPPoly (P : Polynomial ℝ) : Continuous (PPPoly P) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_PPPoly P x).continuousAt
theorem continuous_m00 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m00 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.derivative.eval (1 - p.1 - u) * P₂.derivative.eval (1 - p.2 - u))
    ((P₁.derivative.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      (P₂.derivative.continuous.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_m10 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m10 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.eval (1 - p.1 - u) * P₂.derivative.eval (1 - p.2 - u))
    ((P₁.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      (P₂.derivative.continuous.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_m01 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m01 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.derivative.eval (1 - p.1 - u) * P₂.eval (1 - p.2 - u))
    ((P₁.derivative.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      (P₂.continuous.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_m11 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m11 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.eval (1 - p.1 - u) * P₂.eval (1 - p.2 - u))
    ((P₁.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      (P₂.continuous.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_m02 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m02 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.derivative.eval (1 - p.1 - u) * PPPoly P₂ (1 - p.2 - u))
    ((P₁.derivative.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      ((continuous_PPPoly P₂).comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_m12 (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun p : ℝ × ℝ => m12 P₁ P₂ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) u => P₁.eval (1 - p.1 - u) * PPPoly P₂ (1 - p.2 - u))
    ((P₁.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
      ((continuous_PPPoly P₂).comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
    (continuous_const.sub (continuous_fst.max continuous_snd))
theorem continuous_lpCore (P₁ P₂ : Polynomial ℝ) (L₀ ly : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => lpCore P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2 L₀ ly) := by
  have c00 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m00 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m00 P₁ P₂).comp continuous_snd
  have c10 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m10 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m10 P₁ P₂).comp continuous_snd
  have c01 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m01 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m01 P₁ P₂).comp continuous_snd
  have c11 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m11 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m11 P₁ P₂).comp continuous_snd
  have c02 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m02 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m02 P₁ P₂).comp continuous_snd
  have c12 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m12 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m12 P₁ P₂).comp continuous_snd
  unfold lpCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  fun_prop
theorem continuousOn_XiCore (P₁ P₂ : Polynomial ℝ) {r : ℝ} (hr : 0 < r) (ly : ℝ) :
    ContinuousOn (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ =>
        XiCore P₁ P₂ ly p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (Set.univ ×ˢ sqBdy r) := by
  have c00 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m00 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m00 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have c10 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m10 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m10 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have c01 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m01 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m01 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have c11 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m11 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m11 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have c02 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m02 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m02 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have c12 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => m12 P₁ P₂ p.1.2.1 p.1.2.2) :=
    (continuous_m12 P₁ P₂).comp (continuous_snd.comp continuous_fst)
  have hne : ∀ p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ, p ∈ Set.univ ×ˢ sqBdy r → p.2 ≠ 0 :=
    fun _ hp => BHB.MTP.SQ.ne_zero_of_mem_sqBdy hr hp.2
  have hinv : ∀ k : ℕ, ContinuousOn (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => (p.2 ^ k)⁻¹)
      (Set.univ ×ˢ sqBdy r) := fun k =>
    ContinuousOn.inv₀ (by fun_prop) fun p hp => pow_ne_zero k (hne p hp)
  have hdiv : ∀ (f : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ → ℂ) (k : ℕ), Continuous f →
      ContinuousOn (fun p => f p / p.2 ^ k) (Set.univ ×ˢ sqBdy r) := fun f k hf =>
    ContinuousOn.div hf.continuousOn (continuous_snd.pow k).continuousOn
      fun p hp => pow_ne_zero k (hne p hp)
  have hdiv_ly : ∀ (f : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ → ℂ) (k : ℕ), Continuous f →
      ContinuousOn (fun p => f p / ((ly : ℂ) * p.2 ^ k)) (Set.univ ×ˢ sqBdy r) := fun f k hf => by
    have heq : (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => f p / ((ly : ℂ) * p.2 ^ k))
        = fun p => (f p / (ly : ℂ)) / p.2 ^ k := by
      funext p; rw [div_mul_eq_div_div]
    rw [heq]
    exact hdiv (fun p => f p / (ly : ℂ)) k (hf.div_const (ly : ℂ))
  unfold XiCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  refine ContinuousOn.add ?_ ?_
  · refine Continuous.continuousOn (by fun_prop) |>.mul ?_
    exact (((hdiv_ly _ 5 (by fun_prop)).add (hdiv _ 4 (by fun_prop))).add
      (hdiv _ 3 (by fun_prop))).add (hdiv _ 2 (by fun_prop))
  · refine Continuous.continuousOn (by fun_prop) |>.mul ?_
    exact (((hdiv_ly _ 5 (by fun_prop)).add (hdiv _ 4 (by fun_prop))).add
      (hdiv _ 3 (by fun_prop))).add (hdiv _ 2 (by fun_prop))
theorem inner_one_poly (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((P.derivative.eval ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * P.eval (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => -ly * P.eval ((V - v) / ly))
      (P.derivative.eval ((V - v) / ly)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v :=
      (((hasDerivAt_id v).const_sub V).div_const ly).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℝ => P.eval ((V - v) / ly))
        (P.derivative.eval ((V - v) / ly) * (-1 / ly)) v := by
      simpa [Function.comp_def] using (P.hasDerivAt ((V - v) / ly)).comp v h1
    exact (h2.const_mul (-ly)).congr_deriv (by field_simp)
  rw [LR2.integral_ofReal_eq hd (P.derivative.continuous.comp ((continuous_const.sub continuous_id).div_const ly))]
  congr 1
  rw [sub_self, sub_zero, zero_div, hP0]
  ring
theorem inner_id_poly (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((P.derivative.eval ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * PPPoly P (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ => -ly * v * P.eval ((V - v) / ly) - ly ^ 2 * PPPoly P ((V - v) / ly))
      (P.derivative.eval ((V - v) / ly) * v) v := by
    intro v
    have hlin : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v :=
      (((hasDerivAt_id v).const_sub V).div_const ly).congr_deriv (by ring)
    have hP : HasDerivAt (fun v : ℝ => P.eval ((V - v) / ly))
        (P.derivative.eval ((V - v) / ly) * (-1 / ly)) v := by
      simpa [Function.comp_def] using (P.hasDerivAt ((V - v) / ly)).comp v hlin
    have hPP : HasDerivAt (fun v : ℝ => PPPoly P ((V - v) / ly))
        (P.eval ((V - v) / ly) * (-1 / ly)) v := by
      simpa [Function.comp_def] using (hasDerivAt_PPPoly P ((V - v) / ly)).comp v hlin
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul hP
    have h2 := hPP.const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [LR2.integral_ofReal_eq hd
    ((P.derivative.continuous.comp ((continuous_const.sub continuous_id).div_const ly)).mul continuous_id)]
  congr 1
  rw [sub_self, sub_zero, zero_div, hP0, PPPoly_zero]
  ring
def L0s (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(ly - max s₁ s₂),
    AAmPoly P₁ ly lam (ly - s₁ - t) * (((1 / ly : ℝ) : ℂ) * ((P₂.derivative.eval ((ly - s₂ - t) / ly) : ℝ) : ℂ))
def Lfs (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ) (D : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(ly - max s₁ s₂),
    AAmPoly P₁ ly lam (ly - s₁ - t) *
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D v)
theorem continuous_Lfs_integrand (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ)
    {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun t : ℝ => AAmPoly P₁ ly lam (ly - s₁ - t) *
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D v)) := by
  have hA : Continuous (fun t : ℝ => AAmPoly P₁ ly lam (ly - s₁ - t)) :=
    (TPA.contDiff_AAmPoly P₁ ly lam).continuous.comp (continuous_const.sub continuous_id)
  have hI : Continuous (fun t : ℝ => ∫ v in (0 : ℝ)..(ly - s₂ - t),
      ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t v => ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D v)
      ((Complex.continuous_ofReal.comp
        (P₂.derivative.continuous.comp
          ((((continuous_const.sub continuous_fst).sub continuous_snd).div_const ly)))).mul
        (hD.comp continuous_snd))
      (continuous_const.sub continuous_id)
  exact hA.mul (continuous_const.mul hI)
theorem continuous_L0s_integrand (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ) :
    Continuous (fun t : ℝ => AAmPoly P₁ ly lam (ly - s₁ - t) *
      (((1 / ly : ℝ) : ℂ) * ((P₂.derivative.eval ((ly - s₂ - t) / ly) : ℝ) : ℂ))) :=
  ((TPA.contDiff_AAmPoly P₁ ly lam).continuous.comp (continuous_const.sub continuous_id)).mul
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (P₂.derivative.continuous.comp ((continuous_const.sub continuous_id).div_const ly))))
theorem U0Pair_eq_L0s_add_Lfs (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (ε α ν β w : ℂ) :
    U0Pair P₁ P₂ ly ε α ν β w s₁ s₂
      = L0s P₁ P₂ ly s₁ s₂ (ε + w) + Lfs P₁ P₂ ly s₁ s₂ (ε + w) (Dker ε α ν β w) := by
  unfold U0Pair L0s Lfs
  rw [← intervalIntegral.integral_add
    ((continuous_L0s_integrand P₁ P₂ ly s₁ s₂ (ε + w)).intervalIntegrable _ _)
    ((continuous_Lfs_integrand P₁ P₂ ly s₁ s₂ (ε + w) (continuous_Dker ε α ν β w)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold QQmPoly; ring
theorem Lfs_add (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h1 : Continuous D₁) (h2 : Continuous D₂) :
    Lfs P₁ P₂ ly s₁ s₂ lam (fun v => D₁ v + D₂ v)
      = Lfs P₁ P₂ ly s₁ s₂ lam D₁ + Lfs P₁ P₂ ly s₁ s₂ lam D₂ := by
  unfold Lfs
  rw [← intervalIntegral.integral_add
    ((continuous_Lfs_integrand P₁ P₂ ly s₁ s₂ lam h1).intervalIntegrable _ _)
    ((continuous_Lfs_integrand P₁ P₂ ly s₁ s₂ lam h2).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hc1 : Continuous (fun v : ℝ => ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D₁ v) :=
    (Complex.continuous_ofReal.comp (P₂.derivative.continuous.comp
      ((continuous_const.sub continuous_id).div_const ly))).mul h1
  have hc2 : Continuous (fun v : ℝ => ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D₂ v) :=
    (Complex.continuous_ofReal.comp (P₂.derivative.continuous.comp
      ((continuous_const.sub continuous_id).div_const ly))).mul h2
  have hi : (∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * (D₁ v + D₂ v))
      = (∫ v in (0 : ℝ)..(ly - s₂ - t), ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D₁ v)
        + ∫ v in (0 : ℝ)..(ly - s₂ - t), ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D₂ v := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun v _ => by ring
  rw [hi]; ring
theorem Lfs_sub (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h1 : Continuous D₁) (h2 : Continuous D₂) :
    Lfs P₁ P₂ ly s₁ s₂ lam (fun v => D₁ v - D₂ v)
      = Lfs P₁ P₂ ly s₁ s₂ lam D₁ - Lfs P₁ P₂ ly s₁ s₂ lam D₂ := by
  have heq : (fun v => D₁ v - D₂ v) = fun v => D₁ v + (-1) * D₂ v := funext fun v => by ring
  rw [heq, Lfs_add P₁ P₂ ly s₁ s₂ lam h1 (h2.const_mul (-1))]
  have hneg : Lfs P₁ P₂ ly s₁ s₂ lam (fun v => (-1) * D₂ v) = -Lfs P₁ P₂ ly s₁ s₂ lam D₂ := by
    unfold Lfs
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hi : (∫ v in (0 : ℝ)..(ly - s₂ - t),
          ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * ((-1) * D₂ v))
        = (-1) * ∫ v in (0 : ℝ)..(ly - s₂ - t),
          ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D₂ v := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    rw [hi]; ring
  rw [hneg]; ring
theorem Lfs_const_mul (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Lfs P₁ P₂ ly s₁ s₂ lam (fun v => c * D v) = c * Lfs P₁ P₂ ly s₁ s₂ lam D := by
  unfold Lfs
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hi : (∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => by ring
  rw [hi]; ring
theorem Lfs_congr_nonneg (P₁ P₂ : Polynomial ℝ) {ly s₁ s₂ : ℝ} (hhi : max s₁ s₂ ≤ ly)
    (lam : ℂ) {D₁ D₂ : ℝ → ℂ} (h : ∀ v : ℝ, 0 ≤ v → D₁ v = D₂ v) :
    Lfs P₁ P₂ ly s₁ s₂ lam D₁ = Lfs P₁ P₂ ly s₁ s₂ lam D₂ := by
  unfold Lfs
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith : 0 ≤ ly - max s₁ s₂)] at ht
  have hle : 0 ≤ ly - s₂ - t := by linarith [ht.2, le_max_right s₁ s₂]
  congr 2
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le hle] at hv
  rw [h v hv.1]
theorem integral_rescale_ofReal {ly hi : ℝ} (hly : 0 < ly) (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(ly * hi), ((f (t / ly) : ℝ) : ℂ))
      = (ly : ℂ) * ((∫ u in (0 : ℝ)..hi, f u : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
  congr 1
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := hi)
    (f := fun t => f (t / ly)) hly.ne'
  rw [mul_zero] at h
  have h2 : (∫ u in (0 : ℝ)..hi, f (ly * u / ly)) = ∫ u in (0 : ℝ)..hi, f u :=
    intervalIntegral.integral_congr fun u _ => by rw [mul_div_cancel_left₀ u hly.ne']
  rw [h2] at h
  have hly0 : ly ≠ 0 := hly.ne'
  rw [smul_eq_mul] at h
  field_simp at h ⊢
  linarith
theorem L0s_eq (P₁ P₂ : Polynomial ℝ) {ly : ℝ} (hly : 0 < ly) (σ₁ σ₂ : ℝ) (lam : ℂ) :
    L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam
      = (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + lam * (m10 P₁ P₂ σ₁ σ₂ : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have hmax : ly - max (ly * σ₁) (ly * σ₂) = ly * (1 - max σ₁ σ₂) := by
    rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]; ring
  have heq : L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam
      = (1 / (ly : ℂ) ^ 2) * (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.derivative.eval (1 - σ₁ - t / ly) * P₂.derivative.eval (1 - σ₂ - t / ly) : ℝ) : ℂ))
        + (lam / (ly : ℂ)) * (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.eval (1 - σ₁ - t / ly) * P₂.derivative.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) := by
    unfold L0s
    rw [hmax, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have c1 : Continuous (fun t : ℝ => (1 / (ly : ℂ) ^ 2) *
        ((P₁.derivative.eval (1 - σ₁ - t / ly) * P₂.derivative.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((P₁.derivative.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          (P₂.derivative.continuous.comp (continuous_const.sub (continuous_id.div_const ly)))))
    have c2 : Continuous (fun t : ℝ => (lam / (ly : ℂ)) *
        ((P₁.eval (1 - σ₁ - t / ly) * P₂.derivative.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((P₁.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          (P₂.derivative.continuous.comp (continuous_const.sub (continuous_id.div_const ly)))))
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold AAmPoly
    rw [show (ly - ly * σ₁ - t) / ly = 1 - σ₁ - t / ly by field_simp,
      show (ly - ly * σ₂ - t) / ly = 1 - σ₂ - t / ly by field_simp]
    push_cast; field_simp
  rw [heq, integral_rescale_ofReal hly (f := fun u => P₁.derivative.eval (1 - σ₁ - u) * P₂.derivative.eval (1 - σ₂ - u)),
    integral_rescale_ofReal hly (f := fun u => P₁.eval (1 - σ₁ - u) * P₂.derivative.eval (1 - σ₂ - u))]
  unfold m00 m10
  field_simp
theorem Lfs_one_eq (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly : ℝ} (hly : 0 < ly)
    (σ₁ σ₂ : ℝ) (lam : ℂ) :
    Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam (fun _ => 1)
      = (m01 P₁ P₂ σ₁ σ₂ : ℂ) + lam * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have hmax : ly - max (ly * σ₁) (ly * σ₂) = ly * (1 - max σ₁ σ₂) := by
    rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]; ring
  have heq : Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam (fun _ => 1)
      = (1 / (ly : ℂ)) * (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.derivative.eval (1 - σ₁ - t / ly) * P₂.eval (1 - σ₂ - t / ly) : ℝ) : ℂ))
        + lam * (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.eval (1 - σ₁ - t / ly) * P₂.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) := by
    unfold Lfs
    rw [hmax, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have c1 : Continuous (fun t : ℝ => (1 / (ly : ℂ)) *
        ((P₁.derivative.eval (1 - σ₁ - t / ly) * P₂.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((P₁.derivative.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          (P₂.continuous.comp (continuous_const.sub (continuous_id.div_const ly)))))
    have c2 : Continuous (fun t : ℝ => lam *
        ((P₁.eval (1 - σ₁ - t / ly) * P₂.eval (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((P₁.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          (P₂.continuous.comp (continuous_const.sub (continuous_id.div_const ly)))))
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [inner_one_poly P₂ hP₂ hly0 (ly - ly * σ₂ - t)]
    unfold AAmPoly
    rw [show (ly - ly * σ₁ - t) / ly = 1 - σ₁ - t / ly by field_simp,
      show (ly - ly * σ₂ - t) / ly = 1 - σ₂ - t / ly by field_simp]
    push_cast; field_simp
  rw [heq, integral_rescale_ofReal hly (f := fun u => P₁.derivative.eval (1 - σ₁ - u) * P₂.eval (1 - σ₂ - u)),
    integral_rescale_ofReal hly (f := fun u => P₁.eval (1 - σ₁ - u) * P₂.eval (1 - σ₂ - u))]
  unfold m01 m11
  field_simp
theorem Lfs_id_eq (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly : ℝ} (hly : 0 < ly)
    (σ₁ σ₂ : ℝ) (lam : ℂ) :
    Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam (fun v => (v : ℂ))
      = (ly : ℂ) * (m02 P₁ P₂ σ₁ σ₂ : ℂ) + lam * (ly : ℂ) ^ 2 * (m12 P₁ P₂ σ₁ σ₂ : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have hmax : ly - max (ly * σ₁) (ly * σ₂) = ly * (1 - max σ₁ σ₂) := by
    rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]; ring
  have heq : Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) lam (fun v => (v : ℂ))
      = (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.derivative.eval (1 - σ₁ - t / ly) * PPPoly P₂ (1 - σ₂ - t / ly) : ℝ) : ℂ))
        + (lam * (ly : ℂ)) * (∫ t in (0 : ℝ)..(ly * (1 - max σ₁ σ₂)),
            ((P₁.eval (1 - σ₁ - t / ly) * PPPoly P₂ (1 - σ₂ - t / ly) : ℝ) : ℂ)) := by
    unfold Lfs
    rw [hmax, ← intervalIntegral.integral_const_mul]
    have c1 : Continuous (fun t : ℝ =>
        ((P₁.derivative.eval (1 - σ₁ - t / ly) * PPPoly P₂ (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((P₁.derivative.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          ((continuous_PPPoly P₂).comp (continuous_const.sub (continuous_id.div_const ly))))
    have c2 : Continuous (fun t : ℝ => (lam * (ly : ℂ)) *
        ((P₁.eval (1 - σ₁ - t / ly) * PPPoly P₂ (1 - σ₂ - t / ly) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((P₁.continuous.comp (continuous_const.sub (continuous_id.div_const ly))).mul
          ((continuous_PPPoly P₂).comp (continuous_const.sub (continuous_id.div_const ly)))))
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [inner_id_poly P₂ hP₂ hly0 (ly - ly * σ₂ - t)]
    unfold AAmPoly
    rw [show (ly - ly * σ₁ - t) / ly = 1 - σ₁ - t / ly by field_simp,
      show (ly - ly * σ₂ - t) / ly = 1 - σ₂ - t / ly by field_simp]
    push_cast; field_simp
  rw [heq, integral_rescale_ofReal hly (f := fun u => P₁.derivative.eval (1 - σ₁ - u) * PPPoly P₂ (1 - σ₂ - u)),
    integral_rescale_ofReal hly (f := fun u => P₁.eval (1 - σ₁ - u) * PPPoly P₂ (1 - σ₂ - u))]
  unfold m02 m12
  ring
theorem mul_integral_exp_pos (z : ℂ) (v : ℝ) :
    z * (∫ u in (0 : ℝ)..v, exp (z * (u : ℂ))) = exp (z * (v : ℂ)) - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) v, HasDerivAt (fun u : ℝ => exp (z * (u : ℂ)))
      (z * exp (z * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => z * (u : ℂ)) (z * ((1 : ℝ) : ℂ)) u :=
      ((hasDerivAt_id u).ofReal_comp).const_mul z
    exact h1.cexp.congr_deriv (by push_cast; ring)
  have hc : Continuous (fun u : ℝ => z * exp (z * (u : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 v)]
  simp
theorem DkerA_w_zero (ε α : ℂ) (v : ℝ) :
    DkerA ε α 0 v = (ε + α) * exp (ε * (v : ℂ)) := by
  unfold DkerA cv x1 x3
  simp only [add_zero, sub_zero]
  have h1 : (∫ u in (0 : ℝ)..v, ε * exp (ε * (u : ℂ)) * α)
      = α * (ε * ∫ u in (0 : ℝ)..v, exp (ε * (u : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [h1, mul_integral_exp_pos ε v]
  ring
def DkerA0 (ε w : ℂ) (v : ℝ) : ℂ :=
  ε * exp ((ε + w) * (v : ℂ)) - w - w * ε * ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ))
def DkerA1 (ε w : ℂ) (v : ℝ) : ℂ :=
  1 + ε * ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ))
theorem DkerA_affine (ε α w : ℂ) (v : ℝ) :
    DkerA ε α w v = DkerA0 ε w v + α * DkerA1 ε w v := by
  unfold DkerA DkerA0 DkerA1 cv x1 x3
  have h : (∫ u in (0 : ℝ)..v, ε * exp ((ε + w) * (u : ℂ)) * (α - w))
      = (α - w) * ε * ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [h]; ring
theorem DkerA_cancel (ε w : ℂ) (v : ℝ) :
    ε * DkerA1 ε w v - DkerA0 ε w v = w := by
  unfold DkerA0 DkerA1
  have h := mul_integral_exp_pos (ε + w) v
  linear_combination ε * h
theorem continuous_DkerA0 (ε w : ℂ) : Continuous (DkerA0 ε w) := by
  unfold DkerA0
  have hI : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) u => exp ((ε + w) * (u : ℂ))) (by fun_prop) continuous_id
  exact ((continuous_const.mul (by fun_prop)).sub continuous_const).sub (continuous_const.mul hI)
theorem continuous_DkerA1 (ε w : ℂ) : Continuous (DkerA1 ε w) := by
  unfold DkerA1
  have hI : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) u => exp ((ε + w) * (u : ℂ))) (by fun_prop) continuous_id
  exact continuous_const.add (continuous_const.mul hI)
theorem cc_one_holo_div {ρ : ℝ} (hρ : 0 < ρ) {ε : ℂ} (hε : ρ < ‖ε‖) {f : ℂ → ℂ}
    {f0 f1 : ℂ} (hd : Differentiable ℂ f) (h0 : f 0 = f0) (h1 : HasDerivAt f f1 0) :
    cc ρ 1 (fun z => f z / (ε + z)) = f1 / ε - f0 / ε ^ 2 := by
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε
  have hdiff : DifferentiableOn ℂ (fun z => f z / (ε + z)) (Metric.closedBall 0 ρ) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    exact ((hd z).div ((differentiableAt_const ε).add differentiableAt_id)
      (LR2.add_ne_zero_of_norm_le hε hz')).differentiableWithinAt
  have hq : HasDerivAt (fun z => f z / (ε + z)) ((f1 * (ε + 0) - f 0 * 1) / (ε + 0) ^ 2) 0 :=
    h1.div ((hasDerivAt_id (0 : ℂ)).const_add ε) (by simpa using hε0)
  rw [cc_one_eq_deriv hρ hdiff, hq.deriv, h0]
  simp only [add_zero, mul_one]
  field_simp
theorem cc_two_holo_div {ρ : ℝ} (hρ : 0 < ρ) {ε : ℂ} (hε : ρ < ‖ε‖) {f : ℂ → ℂ}
    {f0 f1 f2 : ℂ} (hd : Differentiable ℂ f)
    (h0 : f 0 = f0) (h1 : HasDerivAt f f1 0) (h2 : HasDerivAt (deriv f) f2 0) :
    cc ρ 2 (fun z => f z / (ε + z)) = f0 / ε ^ 3 - f1 / ε ^ 2 + f2 / (2 * ε) := by
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε
  have hdiff : DifferentiableOn ℂ (fun z => f z / (ε + z)) (Metric.closedBall 0 ρ) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    exact ((hd z).div ((differentiableAt_const ε).add differentiableAt_id)
      (LR2.add_ne_zero_of_norm_le hε hz')).differentiableWithinAt
  rw [cc_eq_iteratedDeriv hρ 2 hdiff]
  set g : ℂ → ℂ := fun z => f z / (ε + z)
  set g1 : ℂ → ℂ := fun z => (deriv f z * (ε + z) - f z) / (ε + z) ^ 2
  have hev : deriv g =ᶠ[nhds (0 : ℂ)] g1 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by linarith : 0 < ‖ε‖)) fun z hz => ?_
    have hzn : ‖z‖ < ‖ε‖ := by simpa using hz
    have hne : ε + z ≠ 0 := by
      intro h; have : ε = -z := eq_neg_of_add_eq_zero_left h
      rw [this, norm_neg] at hzn; exact lt_irrefl _ hzn
    have hdg : HasDerivAt g ((deriv f z * (ε + z) - f z * 1) / (ε + z) ^ 2) z :=
      (hd z).hasDerivAt.div ((hasDerivAt_id z).const_add ε) hne
    rw [hdg.deriv]; dsimp only [g1]; ring
  have hnum : HasDerivAt (fun z => deriv f z * (ε + z) - f z)
      (f2 * (ε + 0) + deriv f 0 * 1 - f1) 0 :=
    (h2.mul ((hasDerivAt_id (0 : ℂ)).const_add ε)).sub h1
  have hden : HasDerivAt (fun z : ℂ => (ε + z) ^ 2) (2 * (ε + 0) ^ 1 * 1) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => ε + z) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_add ε
    have h1 := hlin.mul hlin
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv (by ring)
    change (ε + z) ^ 2 = (ε + z) * (ε + z); ring
  have hg1 : HasDerivAt g1
      (((f2 * (ε + 0) + deriv f 0 * 1 - f1) * (ε + 0) ^ 2
        - (deriv f 0 * (ε + 0) - f 0) * (2 * (ε + 0) ^ 1 * 1)) / ((ε + 0) ^ 2) ^ 2) 0 :=
    hnum.div hden (by simp [hε0])
  have hit : iteratedDeriv 2 g 0 = deriv g1 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hev.deriv_eq
  rw [hit, hg1.deriv, h1.deriv, h0]
  simp only [Nat.factorial, add_zero, mul_one, pow_one]
  field_simp; ring
def CoreKernel (P₁ P₂ : Polynomial ℝ) (ly α₀ β₀ σ₁ σ₂ : ℝ) (ε α ν β w : ℂ) : ℂ :=
  Zl ε α ν β * exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ))
    * (1 - msh ε α ν β w (ly * β₀)) * U0Pair P₁ P₂ ly ε α ν β w (ly * σ₁) (ly * σ₂)
def M0b (b : ℝ) (ε α w : ℂ) : ℂ :=
  exp ((w - α) * (b : ℂ)) + exp (w * (b : ℂ)) - exp ((ε + w) * (b : ℂ))
def G1Y (P₁ P₂ : Polynomial ℝ) (ly α₀ β₀ σ₁ σ₂ : ℝ) (ε α ν w : ℂ) : ℂ :=
  exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ)) * M0b (ly * β₀) ε α w
    * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
      + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (Yker α ν w))
    / (ε * (ε + α) * (ε + ν))
def G1A (P₁ P₂ : Polynomial ℝ) (ly α₀ β₀ σ₁ σ₂ : ℝ) (ε α ν w : ℂ) : ℂ :=
  exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
    * exp ((w - ν) * ((ly * β₀ : ℝ) : ℂ))
    * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
      + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA ε α w))
    / (ε * (ε + α))
theorem one_sub_msh_eq (ε α ν β w : ℂ) (b : ℝ) :
    1 - msh ε α ν β w b
      = M0b b ε α w + exp ((w - ν) * (b : ℂ)) * (exp (-β * (b : ℂ)) - 1) := by
  unfold msh M0b
  have h : (w - ν - β) * (b : ℂ) = (w - ν) * (b : ℂ) + (-β * (b : ℂ)) := by ring
  rw [h, Complex.exp_add]
  ring
theorem M0b_eq_exp_mul (b : ℝ) (ε α w : ℂ) :
    M0b b ε α w = exp (w * (b : ℂ)) * M0b b ε α 0 := by
  unfold M0b
  simp only [zero_sub, zero_mul, Complex.exp_zero]
  rw [show (w - α) * (b : ℂ) = w * (b : ℂ) + (-α * (b : ℂ)) by ring,
    show (ε + w) * (b : ℂ) = w * (b : ℂ) + ε * (b : ℂ) by ring,
    Complex.exp_add, Complex.exp_add]
  ring
theorem U0Pair_affine_beta (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ) (ε α ν β w : ℂ) :
    U0Pair P₁ P₂ ly ε α ν β w s₁ s₂
      = (L0s P₁ P₂ ly s₁ s₂ (ε + w) + Lfs P₁ P₂ ly s₁ s₂ (ε + w) (DkerA ε α w))
        + β * Lfs P₁ P₂ ly s₁ s₂ (ε + w) (DkerB ε α ν w) := by
  have hD : Dker ε α ν β w = fun v => DkerA ε α w v + β * DkerB ε α ν w v :=
    funext fun v => Dker_affine ε α ν β w v
  rw [U0Pair_eq_L0s_add_Lfs, hD,
    Lfs_add P₁ P₂ ly s₁ s₂ (ε + w) (LR1.continuous_DkerA ε α w)
      ((LR1.continuous_DkerB ε α ν w).const_mul β),
    Lfs_const_mul]
  ring
theorem cc_beta_CoreKernel (P₁ P₂ : Polynomial ℝ) {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (α₀ β₀ σ₁ σ₂ : ℝ) (hhi : max σ₁ σ₂ ≤ 1)
    {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) {α ν w : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) :
    cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν β w)
      = -(G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν w + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν w) := by
  have hε0 : ε ≠ 0 := by intro h; rw [h, norm_zero] at hε; linarith
  have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le (by linarith : ρ < ‖ε‖) hα
  have hεν_norm : ρ < ‖ε + ν‖ := by
    have h1 : ‖ε‖ ≤ ‖ε + ν‖ + ‖ν‖ := by simpa [sub_add_cancel] using norm_add_le (ε + ν) (-ν)
    linarith
  have hεν : ε + ν ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hεν_norm
  set a : ℝ := ly * α₀
  set b : ℝ := ly * β₀
  set A : ℂ := L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
    + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA ε α w)
  set B : ℂ := Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerB ε α ν w)
  set M0 : ℂ := M0b b ε α w
  set Eν : ℂ := exp ((w - ν) * (b : ℂ))
  set pref : ℂ := ((ε + ν) / (ε * (ε + α))) * exp (-(ε + w) * (a : ℂ))
  have hfun : (fun β : ℂ => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν β w)
      = fun β => pref * (((M0 + Eν * (exp (-β * (b : ℂ)) - 1)) * (A + β * B)) / ((ε + ν) + β)) := by
    funext β
    unfold CoreKernel Zl
    rw [one_sub_msh_eq, U0Pair_affine_beta]
    dsimp only [pref, M0, Eν, A, B, a, b]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hf_diff : Differentiable ℂ (fun β : ℂ => (M0 + Eν * (exp (-β * (b : ℂ)) - 1)) * (A + β * B)) := by
    fun_prop
  have hf0 : (M0 + Eν * (exp (-(0 : ℂ) * (b : ℂ)) - 1)) * (A + 0 * B) = M0 * A := by simp
  have hf1 : HasDerivAt (fun β : ℂ => (M0 + Eν * (exp (-β * (b : ℂ)) - 1)) * (A + β * B))
      (Eν * (-(b : ℂ)) * A + M0 * B) 0 := by
    have h1 : HasDerivAt (fun β : ℂ => -β * (b : ℂ)) (-1 * (b : ℂ)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).neg).mul_const (b : ℂ)
    have h2 : HasDerivAt (fun β : ℂ => M0 + Eν * (exp (-β * (b : ℂ)) - 1))
        (Eν * (exp (-(0 : ℂ) * (b : ℂ)) * (-1 * (b : ℂ)))) 0 :=
      ((h1.cexp.sub_const 1).const_mul Eν).const_add M0
    have h3 : HasDerivAt (fun β : ℂ => A + β * B) (1 * B) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const B).const_add A
    refine (h2.mul h3).congr_deriv ?_
    simp
  have hY : A - (ε + ν) * B
      = L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
        + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (Yker α ν w) := by
    dsimp only [A, B]
    have hmax : max (ly * σ₁) (ly * σ₂) ≤ ly := by
      rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]
      exact mul_le_of_le_one_right hly.le hhi
    rw [add_sub_assoc, ← Lfs_const_mul,
      ← Lfs_sub P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (LR1.continuous_DkerA ε α w)
        ((LR1.continuous_DkerB ε α ν w).const_mul (ε + ν))]
    congr 1
    exact Lfs_congr_nonneg P₁ P₂ hmax (ε + w) fun v hv => DkerA_sub_DkerB ε α ν w hεν hv
  rw [hfun, cc_const_mul, cc_one_holo_div hρ hεν_norm hf_diff hf0 hf1]
  unfold G1Y G1A
  have hAB : (M0 * B - Eν * (b : ℂ) * A) / (ε + ν) - M0 * A / (ε + ν) ^ 2
      = -M0 * (A - (ε + ν) * B) / (ε + ν) ^ 2 - Eν * (b : ℂ) * A / (ε + ν) := by
    field_simp; ring
  have h1' : (Eν * (-(b : ℂ)) * A + M0 * B) / (ε + ν) - M0 * A / (ε + ν) ^ 2
      = (M0 * B - Eν * (b : ℂ) * A) / (ε + ν) - M0 * A / (ε + ν) ^ 2 := by ring
  rw [h1', hAB, hY]
  dsimp only [pref, M0, Eν, A, a, b]
  field_simp; ring
theorem hasDerivAt_Lfs_param (P₁ P₂ : Polynomial ℝ) (ly s₁ s₂ : ℝ)
    {lam lam' : ℂ → ℂ} (hlam : ∀ z, HasDerivAt lam (lam' z) z)
    (hlam_c : Continuous lam) (hlam'_c : Continuous lam')
    {D D' : ℂ → ℝ → ℂ} (hD : Continuous (Function.uncurry D))
    (hD' : Continuous (Function.uncurry D'))
    (hdD : ∀ z v, HasDerivAt (fun z => D z v) (D' z v) z) (z₀ : ℂ) :
    HasDerivAt (fun z => Lfs P₁ P₂ ly s₁ s₂ (lam z) (D z))
      (∫ t in (0 : ℝ)..(ly - max s₁ s₂),
        ((lam' z₀ * ((P₁.eval ((ly - s₁ - t) / ly) : ℝ) : ℂ)) *
          (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(ly - s₂ - t),
            ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D z₀ v)
        + AAmPoly P₁ ly (lam z₀) (ly - s₁ - t) *
          (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(ly - s₂ - t),
            ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D' z₀ v))) z₀ := by
  have hP2d : Continuous (fun q : (ℂ × ℝ) × ℝ =>
      ((P₂.derivative.eval ((ly - s₂ - q.1.2 - q.2) / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (P₂.derivative.continuous.comp
        ((((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd).div_const ly)))
  have hI : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..(ly - s₂ - p.2),
        ((P₂.derivative.eval ((ly - s₂ - p.2 - v) / ly) : ℝ) : ℂ) * D p.1 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) v => ((P₂.derivative.eval ((ly - s₂ - p.2 - v) / ly) : ℝ) : ℂ) * D p.1 v)
      (hP2d.mul (hD.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      (continuous_const.sub continuous_snd)
  have hI' : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..(ly - s₂ - p.2),
        ((P₂.derivative.eval ((ly - s₂ - p.2 - v) / ly) : ℝ) : ℂ) * D' p.1 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) v => ((P₂.derivative.eval ((ly - s₂ - p.2 - v) / ly) : ℝ) : ℂ) * D' p.1 v)
      (hP2d.mul (hD'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      (continuous_const.sub continuous_snd)
  have hAA_c : Continuous (fun p : ℂ × ℝ => AAmPoly P₁ ly (lam p.1) (ly - s₁ - p.2)) := by
    unfold AAmPoly
    exact (Complex.continuous_ofReal.comp
      ((P₁.derivative.continuous.comp ((continuous_const.sub continuous_snd).div_const ly)).div_const ly)).add
      ((hlam_c.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp
          (P₁.continuous.comp ((continuous_const.sub continuous_snd).div_const ly))))
  have hP1_c : Continuous (fun p : ℂ × ℝ => ((P₁.eval ((ly - s₁ - p.2) / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (P₁.continuous.comp ((continuous_const.sub continuous_snd).div_const ly))
  have hd_inner : ∀ z t, HasDerivAt
      (fun z => ∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D z v)
      (∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D' z v) z := fun z t =>
    LR2.hasDerivAt_integral_param
      (f := fun z v => ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D z v)
      (f' := fun z v => ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D' z v)
      ((Complex.continuous_ofReal.comp
        (P₂.derivative.continuous.comp ((continuous_const.sub continuous_snd).div_const ly))).mul hD)
      ((Complex.continuous_ofReal.comp
        (P₂.derivative.continuous.comp ((continuous_const.sub continuous_snd).div_const ly))).mul hD')
      (fun w v => (hdD w v).const_mul _) 0 (ly - s₂ - t) z
  refine LR2.hasDerivAt_integral_param
    (f := fun z t => AAmPoly P₁ ly (lam z) (ly - s₁ - t) * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..(ly - s₂ - t),
        ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D z v))
    (f' := fun z t => (lam' z * ((P₁.eval ((ly - s₁ - t) / ly) : ℝ) : ℂ)) * (((1 / ly : ℝ) : ℂ) *
        ∫ v in (0 : ℝ)..(ly - s₂ - t),
          ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D z v)
      + AAmPoly P₁ ly (lam z) (ly - s₁ - t) * (((1 / ly : ℝ) : ℂ) *
        ∫ v in (0 : ℝ)..(ly - s₂ - t),
          ((P₂.derivative.eval ((ly - s₂ - t - v) / ly) : ℝ) : ℂ) * D' z v))
    (hAA_c.mul (hI.const_mul _))
    ((((hlam'_c.comp continuous_fst).mul hP1_c).mul (hI.const_mul _)).add
      (hAA_c.mul (hI'.const_mul _)))
    (fun z t => ?_) 0 (ly - max s₁ s₂) z₀
  have hAA_d : HasDerivAt (fun z => AAmPoly P₁ ly (lam z) (ly - s₁ - t))
      (lam' z * ((P₁.eval ((ly - s₁ - t) / ly) : ℝ) : ℂ)) z := by
    unfold AAmPoly
    exact (((hlam z).mul_const _).const_add _)
  exact hAA_d.mul ((hd_inner z t).const_mul _)
def PhiNs (P₁ P₂ : Polynomial ℝ) (ly σ₁ σ₂ : ℝ) (ε ν : ℂ) : ℂ :=
  Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (-ν * (v : ℂ)))
theorem hasDerivAt_PhiNs (P₁ P₂ : Polynomial ℝ) (ly σ₁ σ₂ : ℝ) (ε ν₀ : ℂ) :
    HasDerivAt (PhiNs P₁ P₂ ly σ₁ σ₂ ε)
      (Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => -(v : ℂ) * exp (-ν₀ * (v : ℂ)))) ν₀ := by
  have h := hasDerivAt_Lfs_param P₁ P₂ ly (ly * σ₁) (ly * σ₂)
    (lam := fun _ => ε) (lam' := fun _ => 0)
    (fun _ => hasDerivAt_const _ _) continuous_const continuous_const
    (D := fun ν v => exp (-ν * (v : ℂ))) (D' := fun ν v => -(v : ℂ) * exp (-ν * (v : ℂ)))
    (by fun_prop) (by fun_prop)
    (fun ν v => by
      have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) ν :=
        ((hasDerivAt_id ν).neg).mul_const (v : ℂ)
      exact h1.cexp.congr_deriv (by ring)) ν₀
  refine h.congr_deriv ?_
  unfold Lfs
  refine intervalIntegral.integral_congr fun t _ => by ring
theorem PhiNs_zero (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly : ℝ} (hly : 0 < ly)
    (σ₁ σ₂ : ℝ) (ε : ℂ) :
    PhiNs P₁ P₂ ly σ₁ σ₂ ε 0 = (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ) := by
  have e : PhiNs P₁ P₂ ly σ₁ σ₂ ε 0 = Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun _ => 1) := by
    unfold PhiNs; congr 1; funext v; simp
  rw [e, Lfs_one_eq P₁ P₂ hP₂ hly]
theorem deriv_PhiNs_zero (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly : ℝ} (hly : 0 < ly)
    (σ₁ σ₂ : ℝ) (ε : ℂ) :
    deriv (PhiNs P₁ P₂ ly σ₁ σ₂ ε) 0
      = -((ly : ℂ) * (m02 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) ^ 2 * (m12 P₁ P₂ σ₁ σ₂ : ℂ)) := by
  rw [(hasDerivAt_PhiNs P₁ P₂ ly σ₁ σ₂ ε 0).deriv]
  have e : (fun v : ℝ => -(v : ℂ) * exp (-(0 : ℂ) * (v : ℂ))) = fun v : ℝ => (-1 : ℂ) * (v : ℂ) := by
    funext v; simp
  rw [e, Lfs_const_mul, Lfs_id_eq P₁ P₂ hP₂ hly]
  ring
theorem cc_G1Y_alpha_sq (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    cc ρ 2 (fun α => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)
      = exp (-ε * a) * ((2 - exp (ε * b)) * p0 / ε ^ 5
          - ((2 - exp (ε * b)) * p1 - b * p0) / ε ^ 4
          + (b ^ 2 / 2 * p0 - b * p1) / ε ^ 3) := by
  intro a b p0 p1
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  set f : ℂ → ℂ := fun α => (exp (-α * b) + 1 - exp (ε * b)) * (p0 + α * p1)
  have heq : (fun α => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)
      = fun α => (exp (-ε * a) / ε ^ 2) * (f α / (ε + α)) := by
    funext α
    unfold G1Y M0b
    have hY : Yker α 0 0 = fun _ => α * 1 := funext fun v => by rw [Yker_nu_zero]; ring
    rw [hY, Lfs_const_mul, L0s_eq P₁ P₂ hly, Lfs_one_eq P₁ P₂ hP₂ hly]
    simp only [add_zero, zero_sub, zero_mul, Complex.exp_zero]
    dsimp only [f, a, b, p0, p1]
    rw [show ε * (ε + α) * ε = ε ^ 2 * (ε + α) by ring, div_eq_mul_inv, mul_inv]
    ring
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have hf0 : f 0 = (2 - exp (ε * b)) * p0 := by
    dsimp only [f]; simp only [neg_zero, zero_mul, Complex.exp_zero, add_zero]; ring
  have hf_deriv : ∀ α : ℂ, HasDerivAt f
      ((-b * exp (-α * b)) * (p0 + α * p1) + (exp (-α * b) + 1 - exp (ε * b)) * p1) α := fun α => by
    have h1 : HasDerivAt (fun z : ℂ => -z * b) (-1 * b) α := ((hasDerivAt_id α).neg).mul_const b
    have h2 : HasDerivAt (fun z : ℂ => exp (-z * b) + 1 - exp (ε * b))
        (exp (-α * b) * (-1 * b)) α := (h1.cexp.add_const 1).sub_const _
    have h3 : HasDerivAt (fun z : ℂ => p0 + z * p1) (1 * p1) α :=
      ((hasDerivAt_id α).mul_const p1).const_add p0
    exact (h2.mul h3).congr_deriv (by ring)
  have hf1 : HasDerivAt f (-b * p0 + (2 - exp (ε * b)) * p1) 0 :=
    (hf_deriv 0).congr_deriv (by simp only [neg_zero, zero_mul, Complex.exp_zero, add_zero]; ring)
  have hdf_eq : deriv f = fun α =>
      (-b * exp (-α * b)) * (p0 + α * p1) + (exp (-α * b) + 1 - exp (ε * b)) * p1 :=
    funext fun α => (hf_deriv α).deriv
  have hf2 : HasDerivAt (deriv f) (b ^ 2 * p0 - 2 * b * p1) 0 := by
    rw [hdf_eq]
    have h1 : HasDerivAt (fun z : ℂ => -z * b) (-1 * b) 0 := ((hasDerivAt_id (0 : ℂ)).neg).mul_const b
    have ha : HasDerivAt (fun z : ℂ => (-b * exp (-z * b)) * (p0 + z * p1))
        ((-b * (exp (-(0 : ℂ) * b) * (-1 * b))) * (p0 + 0 * p1) + (-b * exp (-(0 : ℂ) * b)) * (1 * p1)) 0 :=
      (h1.cexp.const_mul (-b)).mul (((hasDerivAt_id (0 : ℂ)).mul_const p1).const_add p0)
    have hb : HasDerivAt (fun z : ℂ => (exp (-z * b) + 1 - exp (ε * b)) * p1)
        ((exp (-(0 : ℂ) * b) * (-1 * b)) * p1) 0 :=
      ((h1.cexp.add_const 1).sub_const _).mul_const p1
    refine (ha.add hb).congr_deriv ?_
    simp; ring
  rw [heq, cc_const_mul, cc_two_holo_div hρ hε' hf_diff hf0 hf1 hf2]
  field_simp; ring
theorem cc_G1Y_nu_inner (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) (hhi : max σ₁ σ₂ ≤ 1)
    {ε α : ℂ} (hε : 3 * ρ ≤ ‖ε‖) (hα : ‖α‖ = ρ) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    let p2 : ℂ := (ly : ℂ) * (m02 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) ^ 2 * (m12 P₁ P₂ σ₁ σ₂ : ℂ)
    cc ρ 1 (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
      = (exp (-ε * a) / ε) * ((M0b (ly * β₀) ε α 0 * ((-p0 / ε ^ 2 - p1 / ε) + α * (-p1 / ε ^ 2 - p2 / ε))) / (ε + α)) := by
  intro a p0 p1 p2
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have hmax : max (ly * σ₁) (ly * σ₂) ≤ ly := by
    rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]; exact mul_le_of_le_one_right hly.le hhi
  have heq : (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
      = fun ν => (exp (-ε * a) * M0b (ly * β₀) ε α 0 / (ε * (ε + α)))
          * ((p0 + (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν) / (ε + ν)) := by
    funext ν
    unfold G1Y
    have hY : Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + 0) (Yker α ν 0)
        = (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν := by
      rw [Lfs_congr_nonneg P₁ P₂ hmax (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * (v : ℂ)))
        (fun v hv => Yker_w_zero α ν hv), Lfs_const_mul, add_zero]
      rfl
    rw [hY, L0s_eq P₁ P₂ hly]
    simp only [add_zero]
    dsimp only [a, p0]
    rw [div_eq_mul_inv, mul_inv]; ring
  have hΦ_diff : Differentiable ℂ (PhiNs P₁ P₂ ly σ₁ σ₂ ε) :=
    fun z => (hasDerivAt_PhiNs P₁ P₂ ly σ₁ σ₂ ε z).differentiableAt
  have hf_diff : Differentiable ℂ (fun ν => p0 + (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν) :=
    (differentiable_const p0).add (((differentiable_const α).sub differentiable_id).mul hΦ_diff)
  have hf0 : p0 + (α - 0) * PhiNs P₁ P₂ ly σ₁ σ₂ ε 0 = p0 + α * p1 := by
    rw [sub_zero, PhiNs_zero P₁ P₂ hP₂ hly]
  have hf1 : HasDerivAt (fun ν => p0 + (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν)
      (-p1 + α * (-p2)) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ => α - ν) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub α
    have h2 : HasDerivAt (PhiNs P₁ P₂ ly σ₁ σ₂ ε) (-p2) 0 := by
      have hd := (hΦ_diff 0).hasDerivAt
      rwa [deriv_PhiNs_zero P₁ P₂ hP₂ hly] at hd
    refine ((h1.mul h2).const_add p0).congr_deriv ?_
    rw [sub_zero, PhiNs_zero P₁ P₂ hP₂ hly]; ring
  rw [heq, cc_const_mul, cc_one_holo_div hρ hε' hf_diff hf0 hf1]
  have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
  field_simp; ring
theorem cc_G1Y_alpha_nu (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) (hhi : max σ₁ σ₂ ≤ 1)
    {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    let p2 : ℂ := (ly : ℂ) * (m02 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) ^ 2 * (m12 P₁ P₂ σ₁ σ₂ : ℂ)
    let A0 : ℂ := -p0 / ε ^ 2 - p1 / ε
    let A1 : ℂ := -p1 / ε ^ 2 - p2 / ε
    cc ρ 1 (fun α => cc ρ 1 (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
      = exp (-ε * a) * ((2 - exp (ε * b)) * (A1 / ε ^ 2 - A0 / ε ^ 3) - b * A0 / ε ^ 2) := by
  intro a b p0 p1 p2 A0 A1
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  rw [cc_congr hρ.le 1 fun α hα => cc_G1Y_nu_inner P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε hα]
  rw [cc_const_mul]
  set f : ℂ → ℂ := fun α => M0b (ly * β₀) ε α 0 * (A0 + α * A1)
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; unfold M0b; fun_prop
  have hf0 : f 0 = (2 - exp (ε * b)) * A0 := by
    dsimp only [f, b]; unfold M0b
    simp only [zero_sub, neg_zero, zero_mul, Complex.exp_zero, add_zero]; ring
  have hf1 : HasDerivAt f (-b * A0 + (2 - exp (ε * b)) * A1) 0 := by
    have hM : HasDerivAt (fun α => M0b (ly * β₀) ε α 0) (-b) 0 := by
      have heq : (fun α => M0b (ly * β₀) ε α 0) = fun α => exp (-α * b) + 1 - exp (ε * b) := by
        funext α; unfold M0b; simp [b]
      rw [heq]
      have h1 : HasDerivAt (fun z : ℂ => -z * b) (-1 * b) 0 := ((hasDerivAt_id (0 : ℂ)).neg).mul_const b
      exact ((h1.cexp.add_const 1).sub_const _).congr_deriv (by simp)
    have hlin : HasDerivAt (fun α : ℂ => A0 + α * A1) (1 * A1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const A1).const_add A0
    refine (hM.mul hlin).congr_deriv ?_
    have hM0 : M0b (ly * β₀) ε 0 0 = 2 - exp (ε * b) := by unfold M0b; simp [b]; ring
    rw [hM0]; ring
  rw [cc_one_holo_div hρ hε' hf_diff hf0 hf1]
  field_simp; ring
theorem cc_G1Y_w_inner (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ)
    {ε α : ℂ} (hε : 3 * ρ ≤ ‖ε‖) (hα : ‖α‖ = ρ) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let M10 : ℂ := (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let M11 : ℂ := (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * M10
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * M11
    let B0 : ℂ := (b - a) * p0 + M10 - p1
    let B1 : ℂ := (b - a) * p1 + M11
    cc ρ 1 (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
      = (exp (-ε * a) / ε ^ 2) * ((M0b (ly * β₀) ε α 0 * (B0 + α * B1)) / (ε + α)) := by
  intro a b M10 M11 p0 p1 B0 B1
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
  set q : ℂ → ℂ := fun w => p0 + w * M10 + (α - w) * (p1 + w * M11)
  have heq : (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
      = fun w => (exp (-ε * a) * M0b (ly * β₀) ε α 0 / (ε ^ 2 * (ε + α)))
          * (exp (w * (b - a)) * q w) := by
    funext w
    unfold G1Y
    have hY : Yker α 0 w = fun _ => (α - w) * 1 := funext fun v => by rw [Yker_nu_zero]; ring
    rw [hY, Lfs_const_mul, L0s_eq P₁ P₂ hly, Lfs_one_eq P₁ P₂ hP₂ hly, M0b_eq_exp_mul]
    have hexp : exp (-(ε + w) * a) * exp (w * b) = exp (-ε * a) * exp (w * (b - a)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hq_eq : (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + (ε + w) * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
        + (α - w) * ((m01 P₁ P₂ σ₁ σ₂ : ℂ) + (ε + w) * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)) = q w := by
      dsimp only [q, p0, p1, M10, M11]; ring
    rw [hq_eq, add_zero]
    dsimp only [a, b] at hexp ⊢
    rw [← mul_assoc (exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ))), hexp,
      show ε * (ε + α) * ε = ε ^ 2 * (ε + α) by ring]
    ring
  have hd : HasDerivAt (fun w : ℂ => exp (w * (b - a)) * q w) (B0 + α * B1) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => exp (w * (b - a))) (exp ((0 : ℂ) * (b - a)) * (1 * (b - a))) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const (b - a)).cexp
    have h2 : HasDerivAt q (1 * M10 + (-1 * (p1 + 0 * M11) + (α - 0) * (1 * M11))) 0 := by
      dsimp only [q]
      exact (((hasDerivAt_id (0 : ℂ)).mul_const M10).const_add p0).add
        (((hasDerivAt_id (0 : ℂ)).const_sub α).mul
          (((hasDerivAt_id (0 : ℂ)).mul_const M11).const_add p1))
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [q, B0, B1]; simp; ring
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => exp (w * (b - a)) * q w) (Metric.closedBall 0 ρ) :=
    (by dsimp only [q]; fun_prop : Differentiable ℂ _).differentiableOn
  rw [heq, cc_const_mul, cc_one_eq_deriv hρ hdiff, hd.deriv]
  field_simp
theorem cc_G1Y_alpha_w (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let M10 : ℂ := (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let M11 : ℂ := (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * M10
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * M11
    let B0 : ℂ := (b - a) * p0 + M10 - p1
    let B1 : ℂ := (b - a) * p1 + M11
    cc ρ 1 (fun α => cc ρ 1 (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
      = exp (-ε * a) * ((2 - exp (ε * b)) * (B1 / ε ^ 3 - B0 / ε ^ 4) - b * B0 / ε ^ 3) := by
  intro a b M10 M11 p0 p1 B0 B1
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  rw [cc_congr hρ.le 1 fun α hα => cc_G1Y_w_inner P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hε hα]
  rw [cc_const_mul]
  set f : ℂ → ℂ := fun α => M0b (ly * β₀) ε α 0 * (B0 + α * B1)
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; unfold M0b; fun_prop
  have hf0 : f 0 = (2 - exp (ε * b)) * B0 := by
    dsimp only [f, b]; unfold M0b
    simp only [zero_sub, neg_zero, zero_mul, Complex.exp_zero, add_zero]; ring
  have hf1 : HasDerivAt f (-b * B0 + (2 - exp (ε * b)) * B1) 0 := by
    have hM : HasDerivAt (fun α => M0b (ly * β₀) ε α 0) (-b) 0 := by
      have heq : (fun α => M0b (ly * β₀) ε α 0) = fun α => exp (-α * b) + 1 - exp (ε * b) := by
        funext α; unfold M0b; simp [b]
      rw [heq]
      have h1 : HasDerivAt (fun z : ℂ => -z * b) (-1 * b) 0 := ((hasDerivAt_id (0 : ℂ)).neg).mul_const b
      exact ((h1.cexp.add_const 1).sub_const _).congr_deriv (by simp)
    have hlin : HasDerivAt (fun α : ℂ => B0 + α * B1) (1 * B1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const B1).const_add B0
    refine (hM.mul hlin).congr_deriv ?_
    have hM0 : M0b (ly * β₀) ε 0 0 = 2 - exp (ε * b) := by unfold M0b; simp [b]; ring
    rw [hM0]; ring
  rw [cc_one_holo_div hρ hε' hf_diff hf0 hf1]
  field_simp; ring
theorem G1A_w_zero_eq (P₁ P₂ : Polynomial ℝ) {ly : ℝ} (hly : 0 < ly)
    (α₀ β₀ σ₁ σ₂ : ℝ) {ε α : ℂ} (hεα : ε + α ≠ 0) (ν : ℂ) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0
      = exp (-ν * b) * ((exp (-ε * a) * b * p0 / ε) * (ε + α)⁻¹
          + exp (-ε * a) * b * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε) := by
  intro a b p0
  unfold G1A
  have hD : DkerA ε α 0 = fun v : ℝ => (ε + α) * exp (ε * (v : ℂ)) := funext (DkerA_w_zero ε α)
  rw [add_zero, zero_sub, hD, Lfs_const_mul, L0s_eq P₁ P₂ hly]
  dsimp only [a, b, p0]
  field_simp
theorem cc_G1A_alpha_sq (P₁ P₂ : Polynomial ℝ) {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (α₀ β₀ σ₁ σ₂ : ℝ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    cc ρ 2 (fun α => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0) = exp (-ε * a) * b * p0 / ε ^ 4 := by
  intro a b p0
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  set c1 : ℂ := exp (-ε * a) * b * p0 / ε
  set c2 : ℂ := exp (-ε * a) * b * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε
  have hcongr : cc ρ 2 (fun α => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)
      = cc ρ 2 (fun α => c1 * (ε + α)⁻¹ + c2) :=
    cc_congr hρ.le 2 fun α hα => by
      rw [G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ (LR2.add_ne_zero_of_norm_le hε' hα.le) 0]
      simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
      dsimp only [c1, c2, a, b, p0]
  rw [hcongr, cc_add hρ 2 ((LR2.continuousOn_inv_add hε').const_mul c1) continuousOn_const,
    cc_const_mul, cc_inv_add hρ 2 hε', cc_const hρ 2]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]
  dsimp only [c1]; field_simp; ring
theorem cc_G1A_alpha_nu (P₁ P₂ : Polynomial ℝ) {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (α₀ β₀ σ₁ σ₂ : ℝ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    cc ρ 1 (fun α => cc ρ 1 (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
      = exp (-ε * a) * b ^ 2 * p0 / ε ^ 3 := by
  intro a b p0
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  set c1 : ℂ := exp (-ε * a) * b * p0 / ε
  set c2 : ℂ := exp (-ε * a) * b * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε
  have hinner : ∀ α : ℂ, ‖α‖ = ρ →
      cc ρ 1 (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0) = (-b) * (c1 * (ε + α)⁻¹ + c2) := fun α hα => by
    have heq : (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
        = fun ν => (c1 * (ε + α)⁻¹ + c2) * exp ((-b) * ν) := by
      funext ν
      rw [G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ (LR2.add_ne_zero_of_norm_le hε' hα.le) ν]
      dsimp only [c1, c2]; rw [show -ν * b = (-b) * ν by ring]; ring
    rw [heq, cc_const_mul, cc_exp hρ 1 (-b)]
    simp; ring
  rw [cc_congr hρ.le 1 hinner, cc_const_mul,
    cc_add hρ 1 ((LR2.continuousOn_inv_add hε').const_mul c1) continuousOn_const,
    cc_const_mul, cc_inv_add hρ 1 hε', cc_const hρ 1]
  simp only [one_ne_zero, ↓reduceIte, add_zero]
  dsimp only [c1]; field_simp; ring
theorem hasDerivAt_int_exp_shift (ε w : ℂ) (v : ℝ) :
    HasDerivAt (fun z : ℂ => ∫ u in (0 : ℝ)..v, exp ((ε + z) * (u : ℂ)))
      (∫ u in (0 : ℝ)..v, (u : ℂ) * exp ((ε + w) * (u : ℂ))) w :=
  LR2.hasDerivAt_integral_param
    (f := fun z u => exp ((ε + z) * (u : ℂ)))
    (f' := fun z u => (u : ℂ) * exp ((ε + z) * (u : ℂ)))
    (by fun_prop) (by fun_prop)
    (fun z u => by
      have h1 : HasDerivAt (fun z : ℂ => (ε + z) * (u : ℂ)) (1 * (u : ℂ)) z :=
        ((hasDerivAt_id z).const_add ε).mul_const (u : ℂ)
      exact h1.cexp.congr_deriv (by ring)) 0 v w
theorem cc_G1A_alpha_w (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0) {ly ρ : ℝ}
    (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    let a : ℂ := ((ly * α₀ : ℝ) : ℂ)
    let b : ℂ := ((ly * β₀ : ℝ) : ℂ)
    let M10 : ℂ := (m10 P₁ P₂ σ₁ σ₂ : ℂ)
    let p0 : ℂ := (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * M10
    let p1 : ℂ := (m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)
    cc ρ 1 (fun α => cc ρ 1 (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
      = exp (-ε * a) * b * (p1 - M10 - (b - a) * p0) / ε ^ 3 := by
  intro a b M10 p0 p1
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  set CA0 : ℂ → ℂ := fun w => exp (-ε * a) * b * exp (w * (b - a))
    * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
      + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w))
  set CA1 : ℂ → ℂ := fun w => exp (-ε * a) * b * exp (w * (b - a))
    * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)
  have hI_c : Continuous (fun p : ℂ × ℝ => ∫ u in (0 : ℝ)..p.2, exp ((ε + p.1) * (u : ℂ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) u => exp ((ε + p.1) * (u : ℂ))) (by fun_prop) continuous_snd
  have hI'_c : Continuous (fun p : ℂ × ℝ => ∫ u in (0 : ℝ)..p.2, (u : ℂ) * exp ((ε + p.1) * (u : ℂ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) u => (u : ℂ) * exp ((ε + p.1) * (u : ℂ))) (by fun_prop) continuous_snd
  have hCA0_diff : Differentiable ℂ CA0 := by
    have hL0_d : Differentiable ℂ (fun w => L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)) := by
      have e : (fun w => L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w))
          = fun w => (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + (ε + w) * (m10 P₁ P₂ σ₁ σ₂ : ℂ) :=
        funext fun w => L0s_eq P₁ P₂ hly σ₁ σ₂ (ε + w)
      rw [e]; fun_prop
    have hLf0_d : Differentiable ℂ (fun w => Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w)) := fun w₀ =>
      (hasDerivAt_Lfs_param P₁ P₂ ly (ly * σ₁) (ly * σ₂)
        (lam := fun z => ε + z) (lam' := fun _ => 1)
        (fun z => by simpa using (hasDerivAt_id z).const_add ε) (by fun_prop) continuous_const
        (D := fun z v => DkerA0 ε z v)
        (D' := fun z v => ε * (v : ℂ) * exp ((ε + z) * (v : ℂ)) - 1
          - ε * (∫ u in (0 : ℝ)..v, exp ((ε + z) * (u : ℂ)))
          - z * ε * (∫ u in (0 : ℝ)..v, (u : ℂ) * exp ((ε + z) * (u : ℂ))))
        (by
          show Continuous (fun p : ℂ × ℝ => ε * exp ((ε + p.1) * (p.2 : ℂ)) - p.1
            - p.1 * ε * ∫ u in (0 : ℝ)..p.2, exp ((ε + p.1) * (u : ℂ)))
          exact (((continuous_const.mul (by fun_prop)).sub continuous_fst).sub
            ((continuous_fst.mul continuous_const).mul hI_c)))
        (by
          show Continuous (fun p : ℂ × ℝ => ε * (p.2 : ℂ) * exp ((ε + p.1) * (p.2 : ℂ)) - 1
            - ε * (∫ u in (0 : ℝ)..p.2, exp ((ε + p.1) * (u : ℂ)))
            - p.1 * ε * (∫ u in (0 : ℝ)..p.2, (u : ℂ) * exp ((ε + p.1) * (u : ℂ))))
          exact ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul (by fun_prop)).sub
            continuous_const).sub (continuous_const.mul hI_c)).sub
              ((continuous_fst.mul continuous_const).mul hI'_c))
        (fun z v => by
          unfold DkerA0
          have h1 : HasDerivAt (fun w => ε * exp ((ε + w) * (v : ℂ)))
              (ε * (exp ((ε + z) * (v : ℂ)) * (1 * (v : ℂ)))) z :=
            ((((hasDerivAt_id z).const_add ε).mul_const (v : ℂ)).cexp).const_mul ε
          have h2 : HasDerivAt (fun w => w * ε * ∫ u in (0 : ℝ)..v, exp ((ε + w) * (u : ℂ)))
              ((1 * ε) * (∫ u in (0 : ℝ)..v, exp ((ε + z) * (u : ℂ)))
                + (z * ε) * (∫ u in (0 : ℝ)..v, (u : ℂ) * exp ((ε + z) * (u : ℂ)))) z :=
            ((hasDerivAt_id z).mul_const ε).mul (hasDerivAt_int_exp_shift ε z v)
          exact ((h1.sub (hasDerivAt_id z)).sub h2).congr_deriv (by ring)) w₀).differentiableAt
    dsimp only [CA0]
    exact (by fun_prop : Differentiable ℂ fun w : ℂ => exp (-ε * a) * b * exp (w * (b - a))).mul
      (hL0_d.add hLf0_d)
  have hCA1_diff : Differentiable ℂ CA1 := by
    have hLf1_d : Differentiable ℂ (fun w => Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)) := fun w₀ =>
      (hasDerivAt_Lfs_param P₁ P₂ ly (ly * σ₁) (ly * σ₂)
        (lam := fun z => ε + z) (lam' := fun _ => 1)
        (fun z => by simpa using (hasDerivAt_id z).const_add ε) (by fun_prop) continuous_const
        (D := fun z v => DkerA1 ε z v)
        (D' := fun z v => ε * (∫ u in (0 : ℝ)..v, (u : ℂ) * exp ((ε + z) * (u : ℂ))))
        (by
          show Continuous (fun p : ℂ × ℝ => 1 + ε * ∫ u in (0 : ℝ)..p.2, exp ((ε + p.1) * (u : ℂ)))
          exact continuous_const.add (continuous_const.mul hI_c))
        (by
          show Continuous (fun p : ℂ × ℝ => ε * ∫ u in (0 : ℝ)..p.2, (u : ℂ) * exp ((ε + p.1) * (u : ℂ)))
          exact continuous_const.mul hI'_c)
        (fun z v => by
          unfold DkerA1
          exact ((hasDerivAt_int_exp_shift ε z v).const_mul ε).const_add 1) w₀).differentiableAt
    dsimp only [CA1]
    exact (by fun_prop : Differentiable ℂ fun w : ℂ => exp (-ε * a) * b * exp (w * (b - a))).mul hLf1_d
  have hinner : ∀ α : ℂ, ‖α‖ = ρ →
      cc ρ 1 (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
        = ε⁻¹ * ((deriv CA0 0 + α * deriv CA1 0) / (ε + α)) := fun α hα => by
    have heq : (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
        = fun w => (ε * (ε + α))⁻¹ * (CA0 w + α * CA1 w) := by
      funext w
      unfold G1A
      have hD : DkerA ε α w = fun v => DkerA0 ε w v + α * DkerA1 ε w v :=
        funext (DkerA_affine ε α w)
      rw [hD, Lfs_add P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (continuous_DkerA0 ε w)
        ((continuous_DkerA1 ε w).const_mul α), Lfs_const_mul, sub_zero]
      have hexp : exp (-(ε + w) * a) * exp (w * b) = exp (-ε * a) * exp (w * (b - a)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      dsimp only [CA0, CA1, a, b] at hexp ⊢
      rw [mul_right_comm (exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ))) ((ly * β₀ : ℝ) : ℂ)
        (exp (w * ((ly * β₀ : ℝ) : ℂ))), hexp, div_eq_mul_inv]
      ring
    have hd : HasDerivAt (fun w => CA0 w + α * CA1 w) (deriv CA0 0 + α * deriv CA1 0) 0 :=
      (hCA0_diff 0).hasDerivAt.add ((hCA1_diff 0).hasDerivAt.const_mul α)
    have hdiff_s : DifferentiableOn ℂ (fun w => CA0 w + α * CA1 w) (Metric.closedBall 0 ρ) :=
      (hCA0_diff.fun_add (hCA1_diff.const_mul α)).differentiableOn
    rw [heq, cc_const_mul, cc_one_eq_deriv hρ hdiff_s, hd.deriv, mul_inv, div_eq_mul_inv]
    ring
  rw [cc_congr hρ.le 1 hinner, LR2.cc_one_affine hρ hε']
  have hcomb_eq : (fun w => ε * CA1 w - CA0 w)
      = fun w => exp (-ε * a) * b * exp (w * (b - a))
          * (-(p0 + w * M10) + w * (p1 + w * ((ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))) := by
    funext w
    dsimp only [CA0, CA1]
    have hsub : ε * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)
          - Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w)
        = w * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (fun _ => 1) := by
      rw [← Lfs_const_mul, ← Lfs_sub P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
        ((continuous_DkerA1 ε w).const_mul ε) (continuous_DkerA0 ε w), ← Lfs_const_mul]
      congr 1; funext v; rw [DkerA_cancel]; ring
    have h1 : ε * (exp (-ε * a) * b * exp (w * (b - a)) * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w))
          - exp (-ε * a) * b * exp (w * (b - a))
            * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w))
        = exp (-ε * a) * b * exp (w * (b - a))
          * (-L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
            + (ε * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)
              - Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w))) := by ring
    rw [h1, hsub, L0s_eq P₁ P₂ hly, Lfs_one_eq P₁ P₂ hP₂ hly]
    dsimp only [p0, p1, M10]; ring
  have hd_comb1 : HasDerivAt (fun w => ε * CA1 w - CA0 w) (ε * deriv CA1 0 - deriv CA0 0) 0 :=
    ((hCA1_diff 0).hasDerivAt.const_mul ε).sub (hCA0_diff 0).hasDerivAt
  have hd_comb2 : HasDerivAt (fun w => exp (-ε * a) * b * exp (w * (b - a))
        * (-(p0 + w * M10) + w * (p1 + w * ((ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))))
      (exp (-ε * a) * b * (p1 - M10 - (b - a) * p0)) 0 := by
    have h1 : HasDerivAt (fun w => exp (w * (b - a))) (exp ((0 : ℂ) * (b - a)) * (1 * (b - a))) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const (b - a)).cexp
    have h2 : HasDerivAt (fun w => -(p0 + w * M10) + w * (p1 + w * ((ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ))))
        (-(1 * M10) + (1 * (p1 + 0 * ((ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))
          + 0 * (1 * ((ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ))))) 0 :=
      ((((hasDerivAt_id (0 : ℂ)).mul_const M10).const_add p0).neg).add
        ((hasDerivAt_id (0 : ℂ)).mul (((hasDerivAt_id (0 : ℂ)).mul_const _).const_add p1))
    refine ((h1.const_mul (exp (-ε * a) * b)).mul h2).congr_deriv ?_
    simp; ring
  have hval : ε * deriv CA1 0 - deriv CA0 0 = exp (-ε * a) * b * (p1 - M10 - (b - a) * p0) := by
    rw [← hd_comb1.deriv, hcomb_eq, hd_comb2.deriv]
  have hrel : ε⁻¹ * (deriv CA1 0 / ε - deriv CA0 0 / ε ^ 2) = (ε * deriv CA1 0 - deriv CA0 0) / ε ^ 3 := by
    field_simp
  rw [hrel, hval]
theorem DDc_CoreKernel_eq_XiCore (P₁ P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0)
    {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) (α₀ β₀ σ₁ σ₂ : ℝ) (hhi : max σ₁ σ₂ ≤ 1)
    {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε) = XiCore P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  have hinv := LR2.continuousOn_inv_add hε'
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 β 0))
      = -(cc ρ 2 (fun α => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)
          + cc ρ 2 (fun α => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)) := by
    rw [cc_congr hρ.le 2 fun α hα => by
      rw [cc_beta_CoreKernel P₁ P₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε hα.le h0]]
    have hY_c : ContinuousOn (fun α => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0) (Metric.sphere 0 ρ) := by
      have heq : (fun α => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0)
          = fun α => (exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * M0b (ly * β₀) ε α 0
              * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε
                + α * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun _ => 1)) / ε ^ 2) * (ε + α)⁻¹ := by
        funext α; unfold G1Y
        have hY : Yker α 0 0 = fun _ => α * 1 := funext fun v => by rw [Yker_nu_zero]; ring
        rw [hY, Lfs_const_mul, add_zero]
        rw [show ε * (ε + α) * ε = ε ^ 2 * (ε + α) by ring, div_eq_mul_inv, mul_inv]; ring
      rw [heq]; unfold M0b; exact (by fun_prop : Continuous _).continuousOn.mul hinv
    have hA_c : ContinuousOn (fun α => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0) (Metric.sphere 0 ρ) := by
      refine ContinuousOn.congr (f := fun α =>
          (exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
              * ((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)) / ε) * (ε + α)⁻¹
            + exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
              * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε) ?_ ?_
      · exact (continuousOn_const.mul hinv).add continuousOn_const
      · intro α hα
        dsimp only
        have hα' : ‖α‖ = ρ := by simpa using hα
        rw [G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ (LR2.add_ne_zero_of_norm_le hε' hα'.le) 0]; simp
    have hneg : (fun α => -(G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0 + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0))
        = fun α => (-1 : ℂ) * (G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0 + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0) :=
      funext fun α => by ring
    rw [hneg, cc_const_mul, cc_add hρ 2 hY_c hA_c]; ring
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν β 0)))
      = -(cc ρ 1 (fun α => cc ρ 1 (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
          + cc ρ 1 (fun α => cc ρ 1 (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))) := by
    have hinner : ∀ α : ℂ, ‖α‖ = ρ →
        cc ρ 1 (fun ν => cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν β 0))
          = (-1 : ℂ) * (cc ρ 1 (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
            + cc ρ 1 (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)) := fun α hα => by
      have hεα := LR2.add_ne_zero_of_norm_le hε' hα.le
      rw [cc_congr hρ.le 1 fun ν hν => by
        rw [cc_beta_CoreKernel P₁ P₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε hα.le hν.le]]
      have hmax : max (ly * σ₁) (ly * σ₂) ≤ ly := by
        rw [← mul_max_of_nonneg σ₁ σ₂ hly.le]; exact mul_le_of_le_one_right hly.le hhi
      have hY_c : ContinuousOn (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0) (Metric.sphere 0 ρ) := by
        have heq : (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
            = fun ν => (exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * M0b (ly * β₀) ε α 0 / (ε * (ε + α))
                * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε + (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν))
              * (ε + ν)⁻¹ := by
          funext ν; unfold G1Y
          have hY : Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + 0) (Yker α ν 0)
              = (α - ν) * PhiNs P₁ P₂ ly σ₁ σ₂ ε ν := by
            rw [Lfs_congr_nonneg P₁ P₂ hmax (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * (v : ℂ)))
              (fun v hv => Yker_w_zero α ν hv), Lfs_const_mul, add_zero]; rfl
          rw [hY, add_zero, div_eq_mul_inv, mul_inv]; ring
        rw [heq]
        have hΦc : Continuous (PhiNs P₁ P₂ ly σ₁ σ₂ ε) :=
          continuous_iff_continuousAt.mpr fun z => (hasDerivAt_PhiNs P₁ P₂ ly σ₁ σ₂ ε z).continuousAt
        exact ((continuous_const.mul (continuous_const.add
          ((continuous_const.sub continuous_id).mul hΦc))).continuousOn).mul hinv
      have hA_c : ContinuousOn (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0) (Metric.sphere 0 ρ) := by
        have heq : (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
            = fun ν => exp (-ν * ((ly * β₀ : ℝ) : ℂ)) * G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 0 := by
          funext ν; rw [G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ hεα ν,
            G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ hεα 0]; simp
        rw [heq]; fun_prop
      have hneg : (fun ν => -(G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0 + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
          = fun ν => (-1 : ℂ) * (G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0 + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0) :=
        funext fun ν => by ring
      rw [hneg, cc_const_mul, cc_add hρ 1 hY_c hA_c]
    rw [cc_congr hρ.le 1 hinner, cc_const_mul]
    have hcY : ContinuousOn (fun α => cc ρ 1 (fun ν => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.congr (f := fun α => (exp (-ε * ((ly * α₀ : ℝ) : ℂ)) / ε)
          * (M0b (ly * β₀) ε α 0 * (((-((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)) / ε ^ 2
              - ((m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)) / ε)
            + α * (-((m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)) / ε ^ 2
              - ((ly : ℂ) * (m02 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) ^ 2 * (m12 P₁ P₂ σ₁ σ₂ : ℂ)) / ε))))
          * (ε + α)⁻¹) ?_ ?_
      · unfold M0b; exact (by fun_prop : Continuous _).continuousOn.mul hinv
      · intro α hα
        dsimp only
        have hα' : ‖α‖ = ρ := by simpa using hα
        rw [cc_G1Y_nu_inner P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε hα']; ring
    have hcA : ContinuousOn (fun α => cc ρ 1 (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.congr (f := fun α => (-((ly * β₀ : ℝ) : ℂ))
          * ((exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
                * ((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)) / ε) * (ε + α)⁻¹
              + exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
                * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε)) ?_ ?_
      · exact continuousOn_const.mul ((continuousOn_const.mul hinv).add continuousOn_const)
      · intro α hα
        dsimp only
        have hα' : ‖α‖ = ρ := by simpa using hα
        have heq : (fun ν => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α ν 0)
            = fun ν => ((exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
                  * ((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ)) / ε) * (ε + α)⁻¹
                + exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
                  * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) ε (fun v => exp (ε * (v : ℂ))) / ε)
                * exp ((-((ly * β₀ : ℝ) : ℂ)) * ν) := by
          funext ν
          rw [G1A_w_zero_eq P₁ P₂ hly α₀ β₀ σ₁ σ₂ (LR2.add_ne_zero_of_norm_le hε' hα'.le) ν]
          rw [show -ν * ((ly * β₀ : ℝ) : ℂ) = (-((ly * β₀ : ℝ) : ℂ)) * ν by ring]; ring
        rw [heq, cc_const_mul, cc_exp hρ 1]; simp; ring
    rw [cc_add hρ 1 hcY hcA]; ring
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 β w)))
      = -(cc ρ 1 (fun α => cc ρ 1 (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
          + cc ρ 1 (fun α => cc ρ 1 (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))) := by
    have hI_c : Continuous (fun p : ℂ × ℝ => ∫ u in (0 : ℝ)..p.2, exp ((ε + p.1) * (u : ℂ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℂ × ℝ) u => exp ((ε + p.1) * (u : ℂ))) (by fun_prop) continuous_snd
    set CA0 : ℂ → ℂ := fun w => exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
      * exp (w * (((ly * β₀ : ℝ) : ℂ) - ((ly * α₀ : ℝ) : ℂ)))
      * (L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)
        + Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w))
    set CA1 : ℂ → ℂ := fun w => exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * ((ly * β₀ : ℝ) : ℂ)
      * exp (w * (((ly * β₀ : ℝ) : ℂ) - ((ly * α₀ : ℝ) : ℂ)))
      * Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)
    have hP2d : Continuous (fun q : (ℂ × ℝ) × ℝ =>
        ((P₂.derivative.eval ((ly - ly * σ₂ - q.1.2 - q.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (P₂.derivative.continuous.comp
          ((((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd).div_const ly)))
    have hAA_c : Continuous (fun p : ℂ × ℝ => AAmPoly P₁ ly (ε + p.1) (ly - ly * σ₁ - p.2)) := by
      unfold AAmPoly
      exact (Complex.continuous_ofReal.comp
        ((P₁.derivative.continuous.comp ((continuous_const.sub continuous_snd).div_const ly)).div_const ly)).add
        ((continuous_const.add continuous_fst).mul
          (Complex.continuous_ofReal.comp
            (P₁.continuous.comp ((continuous_const.sub continuous_snd).div_const ly))))
    have hCA0_c : Continuous CA0 := by
      have hL0c : Continuous (fun w => L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w)) := by
        rw [show (fun w => L0s P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w))
            = fun w => (m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + (ε + w) * (m10 P₁ P₂ σ₁ σ₂ : ℂ)
          from funext fun w => L0s_eq P₁ P₂ hly σ₁ σ₂ (ε + w)]
        fun_prop
      have hI0 : Continuous (fun p : ℂ × ℝ => ∫ v in (0 : ℝ)..(ly - ly * σ₂ - p.2),
          ((P₂.derivative.eval ((ly - ly * σ₂ - p.2 - v) / ly) : ℝ) : ℂ) * DkerA0 ε p.1 v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (p : ℂ × ℝ) v => ((P₂.derivative.eval ((ly - ly * σ₂ - p.2 - v) / ly) : ℝ) : ℂ) * DkerA0 ε p.1 v)
          (hP2d.mul (by
            show Continuous (fun q : (ℂ × ℝ) × ℝ => ε * exp ((ε + q.1.1) * (q.2 : ℂ)) - q.1.1
              - q.1.1 * ε * ∫ u in (0 : ℝ)..q.2, exp ((ε + q.1.1) * (u : ℂ)))
            exact (((continuous_const.mul (by fun_prop)).sub (continuous_fst.comp continuous_fst)).sub
              (((continuous_fst.comp continuous_fst).mul continuous_const).mul
                (hI_c.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))))
          (continuous_const.sub continuous_snd)
      have hLf0c : Continuous (fun w => Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA0 ε w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun w t => AAmPoly P₁ ly (ε + w) (ly - ly * σ₁ - t) * (((1 / ly : ℝ) : ℂ)
            * ∫ v in (0 : ℝ)..(ly - ly * σ₂ - t),
                ((P₂.derivative.eval ((ly - ly * σ₂ - t - v) / ly) : ℝ) : ℂ) * DkerA0 ε w v))
          (hAA_c.mul (continuous_const.mul hI0)) 0 (ly - max (ly * σ₁) (ly * σ₂))
      exact (by fun_prop : Continuous fun w : ℂ => _).mul (hL0c.add hLf0c)
    have hCA1_c : Continuous CA1 := by
      have hI1 : Continuous (fun p : ℂ × ℝ => ∫ v in (0 : ℝ)..(ly - ly * σ₂ - p.2),
          ((P₂.derivative.eval ((ly - ly * σ₂ - p.2 - v) / ly) : ℝ) : ℂ) * DkerA1 ε p.1 v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (p : ℂ × ℝ) v => ((P₂.derivative.eval ((ly - ly * σ₂ - p.2 - v) / ly) : ℝ) : ℂ) * DkerA1 ε p.1 v)
          (hP2d.mul (by
            show Continuous (fun q : (ℂ × ℝ) × ℝ => 1 + ε * ∫ u in (0 : ℝ)..q.2, exp ((ε + q.1.1) * (u : ℂ)))
            exact continuous_const.add (continuous_const.mul
              (hI_c.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))))
          (continuous_const.sub continuous_snd)
      have hLf1c : Continuous (fun w => Lfs P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (DkerA1 ε w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun w t => AAmPoly P₁ ly (ε + w) (ly - ly * σ₁ - t) * (((1 / ly : ℝ) : ℂ)
            * ∫ v in (0 : ℝ)..(ly - ly * σ₂ - t),
                ((P₂.derivative.eval ((ly - ly * σ₂ - t - v) / ly) : ℝ) : ℂ) * DkerA1 ε w v))
          (hAA_c.mul (continuous_const.mul hI1)) 0 (ly - max (ly * σ₁) (ly * σ₂))
      exact (by fun_prop : Continuous fun w : ℂ => _).mul hLf1c
    have hG1A_eq : ∀ α w : ℂ, ‖α‖ = ρ →
        G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w = (ε * (ε + α))⁻¹ * (CA0 w + α * CA1 w) := fun α w _ => by
      unfold G1A
      have hD : DkerA ε α w = fun v => DkerA0 ε w v + α * DkerA1 ε w v :=
        funext (DkerA_affine ε α w)
      rw [hD, Lfs_add P₁ P₂ ly (ly * σ₁) (ly * σ₂) (ε + w) (continuous_DkerA0 ε w)
        ((continuous_DkerA1 ε w).const_mul α), Lfs_const_mul, sub_zero]
      have hexp : exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ)) * exp (w * ((ly * β₀ : ℝ) : ℂ))
          = exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * exp (w * (((ly * β₀ : ℝ) : ℂ) - ((ly * α₀ : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      dsimp only [CA0, CA1]
      rw [mul_right_comm (exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ))) ((ly * β₀ : ℝ) : ℂ)
        (exp (w * ((ly * β₀ : ℝ) : ℂ))), hexp, div_eq_mul_inv]
      ring
    have hinner : ∀ α : ℂ, ‖α‖ = ρ →
        cc ρ 1 (fun w => cc ρ 1 (fun β => CoreKernel P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 β w))
          = (-1 : ℂ) * (cc ρ 1 (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
            + cc ρ 1 (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)) := fun α hα => by
      rw [cc_congr hρ.le 1 fun w hw => by
        rw [cc_beta_CoreKernel P₁ P₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε hα.le h0]]
      have hY_c : ContinuousOn (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w) (Metric.sphere 0 ρ) := by
        have heq : (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
            = fun w => exp (-(ε + w) * ((ly * α₀ : ℝ) : ℂ)) * M0b (ly * β₀) ε α w
                * (((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + (ε + w) * (m10 P₁ P₂ σ₁ σ₂ : ℂ))
                  + (α - w) * ((m01 P₁ P₂ σ₁ σ₂ : ℂ) + (ε + w) * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))
                / (ε * (ε + α) * ε) := by
          funext w; unfold G1Y
          have hY : Yker α 0 w = fun _ => (α - w) * 1 := funext fun v => by rw [Yker_nu_zero]; ring
          rw [hY, Lfs_const_mul, L0s_eq P₁ P₂ hly, Lfs_one_eq P₁ P₂ hP₂ hly, add_zero]
        rw [heq]; unfold M0b; fun_prop
      have hA_c : ContinuousOn (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w) (Metric.sphere 0 ρ) := by
        rw [show (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
            = fun w => (ε * (ε + α))⁻¹ * (CA0 w + α * CA1 w) from funext fun w => hG1A_eq α w hα]
        exact (continuous_const.mul (hCA0_c.add (continuous_const.mul hCA1_c))).continuousOn
      have hneg : (fun w => -(G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
          = fun w => (-1 : ℂ) * (G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w + G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w) :=
        funext fun w => by ring
      rw [hneg, cc_const_mul, cc_add hρ 1 hY_c hA_c]
    rw [cc_congr hρ.le 1 hinner, cc_const_mul]
    have hcY : ContinuousOn (fun α => cc ρ 1 (fun w => G1Y P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.congr (f := fun α => (exp (-ε * ((ly * α₀ : ℝ) : ℂ)) / ε ^ 2)
          * (M0b (ly * β₀) ε α 0 * (((((ly * β₀ : ℝ) : ℂ) - ((ly * α₀ : ℝ) : ℂ))
              * ((m00 P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ) + ε * (m10 P₁ P₂ σ₁ σ₂ : ℂ))
              + (m10 P₁ P₂ σ₁ σ₂ : ℂ) - ((m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))
            + α * ((((ly * β₀ : ℝ) : ℂ) - ((ly * α₀ : ℝ) : ℂ))
              * ((m01 P₁ P₂ σ₁ σ₂ : ℂ) + ε * (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ))
              + (ly : ℂ) * (m11 P₁ P₂ σ₁ σ₂ : ℂ)))) * (ε + α)⁻¹) ?_ ?_
      · unfold M0b; exact (by fun_prop : Continuous _).continuousOn.mul hinv
      · intro α hα
        dsimp only
        have hα' : ‖α‖ = ρ := by simpa using hα
        rw [cc_G1Y_w_inner P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hε hα']; ring
    have hcA : ContinuousOn (fun α => cc ρ 1 (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.congr (f := fun α =>
          ε⁻¹ * (cc ρ 1 CA0 + α * cc ρ 1 CA1) * (ε + α)⁻¹) ?_ ?_
      · exact (by fun_prop : Continuous _).continuousOn.mul hinv
      · intro α hα
        dsimp only
        have hα' : ‖α‖ = ρ := by simpa using hα
        rw [show (fun w => G1A P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε α 0 w)
            = fun w => (ε * (ε + α))⁻¹ * (CA0 w + α * CA1 w) from funext fun w => hG1A_eq α w hα',
          cc_const_mul, cc_add hρ 1 hCA0_c.continuousOn (hCA1_c.const_mul α).continuousOn,
          cc_const_mul]
        rw [mul_inv]; ring
    rw [cc_add hρ 1 hcY hcA]; ring
  unfold DDc
  rw [e1, e2, e3,
    cc_G1Y_alpha_sq P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hε,
    cc_G1A_alpha_sq P₁ P₂ hly hρ α₀ β₀ σ₁ σ₂ hε,
    cc_G1Y_alpha_nu P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hhi hε,
    cc_G1A_alpha_nu P₁ P₂ hly hρ α₀ β₀ σ₁ σ₂ hε,
    cc_G1Y_alpha_w P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hε,
    cc_G1A_alpha_w P₁ P₂ hP₂ hly hρ α₀ β₀ σ₁ σ₂ hε]
  have hexp : exp (-ε * ((ly * α₀ : ℝ) : ℂ)) * exp (ε * ((ly * β₀ : ℝ) : ℂ))
      = exp (ε * ((ly * (β₀ - α₀) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold XiCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  rw [← hexp]
  push_cast
  field_simp
  ring
theorem cc_cc_intervalIntegral {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) (m n : ℕ)
    {G : ℝ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℝ × ℂ × ℂ => G x.1 x.2.1 x.2.2)
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun t => cc ρ m (fun x => cc ρ n (fun y => G t x y))) (Set.Icc a b) ∧
    cc ρ m (fun x => cc ρ n (fun y => ∫ t in a..b, G t x y))
      = ∫ t in a..b, cc ρ m (fun x => cc ρ n (fun y => G t x y)) := by
  have h1 : ContinuousOn (fun x : ℝ × ℂ => cc ρ n (fun y => G x.1 x.2 y))
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_cc hρ n (f := fun (x : ℝ × ℂ) y => G x.1 x.2 y)
      (hG.comp (by fun_prop : Continuous fun x : (ℝ × ℂ) × ℂ => (x.1.1, x.1.2, x.2)).continuousOn
        fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
  refine ⟨continuousOn_cc hρ m (f := fun t x => cc ρ n (fun y => G t x y)) h1, ?_⟩
  have e : cc ρ m (fun x => cc ρ n (fun y => ∫ t in a..b, G t x y))
      = cc ρ m (fun x => ∫ t in a..b, cc ρ n (fun y => G t x y)) :=
    cc_congr hρ.le m fun x hx =>
      BHB.MTP.SQ.cc_intervalIntegral hρ n hab (G := fun t y => G t x y)
        (hG.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, x, p.2)).continuousOn
          fun _ hp => ⟨hp.1, by simpa using hx, hp.2⟩)
  rw [e]
  exact BHB.MTP.SQ.cc_intervalIntegral hρ m hab (G := fun t x => cc ρ n (fun y => G t x y)) h1
theorem cc_cc_cc_intervalIntegral {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) (l m n : ℕ)
    {G : ℝ → ℂ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℝ × ℂ × ℂ × ℂ => G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun t => cc ρ l (fun x => cc ρ m (fun y => cc ρ n (fun z => G t x y z))))
      (Set.Icc a b) ∧
    cc ρ l (fun x => cc ρ m (fun y => cc ρ n (fun z => ∫ t in a..b, G t x y z)))
      = ∫ t in a..b, cc ρ l (fun x => cc ρ m (fun y => cc ρ n (fun z => G t x y z))) := by
  have h1 : ContinuousOn (fun x : ℝ × ℂ × ℂ => cc ρ n (fun z => G x.1 x.2.1 x.2.2 z))
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_cc hρ n (f := fun (x : ℝ × ℂ × ℂ) z => G x.1 x.2.1 x.2.2 z)
      (hG.comp (by fun_prop : Continuous fun x : (ℝ × ℂ × ℂ) × ℂ => (x.1.1, x.1.2.1, x.1.2.2, x.2)).continuousOn
        fun _ hx => ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2⟩)
  obtain ⟨h2, h3⟩ := cc_cc_intervalIntegral hρ hab l m (G := fun t x y => cc ρ n (fun z => G t x y z)) h1
  refine ⟨h2, ?_⟩
  have e : cc ρ l (fun x => cc ρ m (fun y => cc ρ n (fun z => ∫ t in a..b, G t x y z)))
      = cc ρ l (fun x => cc ρ m (fun y => ∫ t in a..b, cc ρ n (fun z => G t x y z))) :=
    cc_congr hρ.le l fun x hx => cc_congr hρ.le m fun y hy =>
      BHB.MTP.SQ.cc_intervalIntegral hρ n hab (G := fun t z => G t x y z)
        (hG.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, x, y, p.2)).continuousOn
          fun _ hp => ⟨hp.1, by simpa using hx, by simpa using hy, hp.2⟩)
  rw [e]
  exact h3
theorem DDc_intervalIntegral {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b)
    {K : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℝ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (Set.Icc a b ×ˢ polyD ρ)) :
    DDc ρ (fun α ν β w => ∫ t in a..b, K t α ν β w) = ∫ t in a..b, DDc ρ (K t) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hS : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) ρ → ‖z‖ ≤ ρ := fun hz =>
    (mem_sphere_zero_iff_norm.mp hz).le
  have g1 : ContinuousOn (fun x : ℝ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2 0)
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℝ × ℂ × ℂ => (x.1, x.2.1, (0 : ℂ), x.2.2, (0 : ℂ))).continuousOn
      fun _ hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2, h0⟩
  have g2 : ContinuousOn (fun x : ℝ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2 0)
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℝ × ℂ × ℂ × ℂ => (x.1, x.2.1, x.2.2.1, x.2.2.2, (0 : ℂ))).continuousOn
      fun _ hx => ⟨hx.1, hS hx.2.1, hS hx.2.2.1, hS hx.2.2.2, h0⟩
  have g3 : ContinuousOn (fun x : ℝ × ℂ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2.2 x.2.2.1)
      (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℝ × ℂ × ℂ × ℂ => (x.1, x.2.1, (0 : ℂ), x.2.2.2, x.2.2.1)).continuousOn
      fun _ hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2.2, hS hx.2.2.1⟩
  obtain ⟨a1, b1⟩ := cc_cc_intervalIntegral hρ hab 2 1 (G := fun t x y => K t x 0 y 0) g1
  obtain ⟨a2, b2⟩ := cc_cc_cc_intervalIntegral hρ hab 1 1 1 (G := fun t x y z => K t x y z 0) g2
  obtain ⟨a3, b3⟩ := cc_cc_cc_intervalIntegral hρ hab 1 1 1 (G := fun t x y z => K t x 0 z y) g3
  have h1i : IntervalIntegrable (fun t => 2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K t α 0 β 0))) volume a b :=
    (continuousOn_const.mul a1).intervalIntegrable_of_Icc hab
  have h2i : IntervalIntegrable (fun t => cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K t α ν β 0)))) volume a b :=
    a2.intervalIntegrable_of_Icc hab
  have h3i : IntervalIntegrable (fun t => cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => K t α 0 β w)))) volume a b :=
    a3.intervalIntegrable_of_Icc hab
  have e : (fun t => DDc ρ (K t)) = fun t => (-1 : ℂ) *
      (2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K t α 0 β 0))
        + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K t α ν β 0)))
        + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => K t α 0 β w)))) :=
    funext fun t => by unfold DDc; ring
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1i.add h2i) h3i,
    intervalIntegral.integral_add h1i h2i,
    intervalIntegral.integral_const_mul]
  unfold DDc
  rw [b1, b2, b3]
  ring
theorem DDc_sub {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    DDc ρ (fun α ν β w => F α ν β w - G α ν β w) = DDc ρ F - DDc ρ G := by
  have h1 : (fun α ν β w => F α ν β w - G α ν β w)
      = fun α ν β w => F α ν β w + (-1 : ℂ) * G α ν β w := by funext α ν β w; ring
  rw [h1, DDc_add hρ hF (hG.const_mul (-1)), DDc_const_mul]; ring
theorem DDc_zero {ρ : ℝ} : DDc ρ (fun _ _ _ _ => 0) = 0 := by
  have h := DDc_const_mul ρ (0 : ℂ) (fun _ _ _ _ => 0)
  simpa using h
theorem polyCont_list_sum {α : Type*} {ρ : ℝ} (l : List α)
    (F : α → ℂ → ℂ → ℂ → ℂ → ℂ) (hF : ∀ x ∈ l, PolyCont ρ (F x)) :
    PolyCont ρ (fun a ν β w => (l.map fun x => F x a ν β w).sum) := by
  induction l with
  | nil => exact continuousOn_const
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF x (by simp)).add (ih fun y hy => hF y (by simp [hy]))
theorem DDc_list_sum {α : Type*} {ρ : ℝ} (hρ : 0 < ρ) (l : List α)
    (F : α → ℂ → ℂ → ℂ → ℂ → ℂ) (hF : ∀ x ∈ l, PolyCont ρ (F x)) :
    DDc ρ (fun a ν β w => (l.map fun x => F x a ν β w).sum)
      = (l.map fun x => DDc ρ (F x)).sum := by
  induction l with
  | nil => simp [DDc_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [DDc_add hρ (hF x (by simp)) (polyCont_list_sum xs F fun y hy => hF y (by simp [hy])),
      ih fun y hy => hF y (by simp [hy])]
theorem continuousOn_Zl_polyD {ρ : ℝ} (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => Zl ε x.1 x.2.1 x.2.2.1) (polyD ρ) := by
  unfold Zl
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  obtain ⟨hα, hν, hβ, -⟩ := hx
  have hε0 : ε ≠ 0 := by intro h; rw [h, norm_zero] at hε; linarith
  have h1 : ε + x.1 ≠ 0 := LR2.add_ne_zero_of_norm_le (by linarith : ρ < ‖ε‖) hα
  have h2 : ε + x.2.1 + x.2.2.1 ≠ 0 := by
    rw [add_assoc]
    have hnb : ‖x.2.1 + x.2.2.1‖ < ‖ε‖ := (norm_add_le _ _).trans_lt (by linarith)
    intro h; have : ε = -(x.2.1 + x.2.2.1) := eq_neg_of_add_eq_zero_left h
    rw [this, norm_neg] at hnb; exact lt_irrefl _ hnb
  exact mul_ne_zero (mul_ne_zero hε0 h1) h2
private lemma co_add {α : Type*} [TopologicalSpace α] {f g : α → ℂ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x => f x + g x) s :=
  hf.add hg
private lemma co_sub {α : Type*} [TopologicalSpace α] {f g : α → ℂ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x => f x - g x) s :=
  hf.sub hg
theorem continuousOn_CoreKernel_joint (P₁ P₂ : Polynomial ℝ) (ly : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    ContinuousOn (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        CoreKernel P₁ P₂ ly p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.univ ×ˢ polyD ρ) := by
  have c_a0 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have c_b0 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have c_s1 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have c_s2 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have c_al : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have c_nu : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c_be : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have c_w : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have c_ac : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => ((ly * p.1.1.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (c_a0.const_mul ly)
  have c_bc : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => ((ly * p.1.1.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (c_b0.const_mul ly)
  have c_ew : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) => ε + p.2.2.2.2) :=
    continuous_const.add c_w
  have hZ : ContinuousOn (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
      Zl ε p.2.1 p.2.2.1 p.2.2.2.1) (Set.univ ×ˢ polyD ρ) :=
    (continuousOn_Zl_polyD hρ hε).comp continuous_snd.continuousOn fun _ hp => hp.2
  have hE : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
      exp (-(ε + p.2.2.2.2) * ((ly * p.1.1.1 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (c_ew.neg.mul c_ac)
  have hM : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
      1 - msh ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (ly * p.1.1.2)) := by
    have heq : (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        1 - msh ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (ly * p.1.1.2))
        = fun p => (exp ((p.2.2.2.2 - p.2.1) * ((ly * p.1.1.2 : ℝ) : ℂ))
            + exp (p.2.2.2.2 * ((ly * p.1.1.2 : ℝ) : ℂ))
            - exp ((ε + p.2.2.2.2) * ((ly * p.1.1.2 : ℝ) : ℂ)))
          + exp ((p.2.2.2.2 - p.2.2.1) * ((ly * p.1.1.2 : ℝ) : ℂ))
            * (exp (-p.2.2.2.1 * ((ly * p.1.1.2 : ℝ) : ℂ)) - 1) :=
      funext fun p => one_sub_msh_eq ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (ly * p.1.1.2)
    rw [heq]
    have e1 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        exp ((p.2.2.2.2 - p.2.1) * ((ly * p.1.1.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp ((c_w.sub c_al).mul c_bc)
    have e2 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        exp (p.2.2.2.2 * ((ly * p.1.1.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (c_w.mul c_bc)
    have e3 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        exp ((ε + p.2.2.2.2) * ((ly * p.1.1.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (c_ew.mul c_bc)
    have e4 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        exp ((p.2.2.2.2 - p.2.2.1) * ((ly * p.1.1.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp ((c_w.sub c_nu).mul c_bc)
    have e5 : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        exp (-p.2.2.2.1 * ((ly * p.1.1.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (c_be.neg.mul c_bc)
    exact ((e1.add e2).sub e3).add (e4.mul (e5.sub continuous_const))
  have hU : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
      U0Pair P₁ P₂ ly ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (ly * p.1.2.1) (ly * p.1.2.2)) := by
    have hmap : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℂ × ℂ × ℂ × ℂ) =>
        ((ε, p.2), (ly * p.1.2.1, ly * p.1.2.2))) :=
      ((continuous_const (y := ε)).prodMk continuous_snd).prodMk ((c_s1.const_mul ly).prodMk (c_s2.const_mul ly))
    have h := (continuous_U0Pair_joint P₁ P₂ ly).comp hmap
    exact h
  unfold CoreKernel
  exact ((hZ.mul hE.continuousOn).mul hM.continuousOn).mul hU.continuousOn
private lemma continuousOn_CoreKernel_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    (P₁ P₂ : Polynomial ℝ) (ly : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖)
    {a0 b0 s1 s2 : α → ℝ} {q : α → ℂ × ℂ × ℂ × ℂ}
    (ha0 : Continuous a0) (hb0 : Continuous b0) (hs1 : Continuous s1) (hs2 : Continuous s2)
    (hq : Continuous q) (hmem : ∀ x ∈ s, q x ∈ polyD ρ) :
    ContinuousOn (fun x => CoreKernel P₁ P₂ ly (a0 x) (b0 x) (s1 x) (s2 x) ε
      (q x).1 (q x).2.1 (q x).2.2.1 (q x).2.2.2) s := by
  have h := (continuousOn_CoreKernel_joint P₁ P₂ ly hρ hε).comp
    ((((ha0.prodMk hb0).prodMk (hs1.prodMk hs2)).prodMk hq).continuousOn (s := s))
    fun x hx => ⟨Set.mem_univ _, hmem x hx⟩
  exact h
theorem msh_zero (ε α ν β w : ℂ) : msh ε α ν β w 0 = 0 := by
  unfold msh; simp
theorem integral_rescale_one {ly : ℝ} (hly : 0 < ly) (F : ℝ → ℂ) :
    (∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * F (v / ly)) = ∫ u in (0 : ℝ)..1, F u := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun v => ((1 / ly : ℝ) : ℂ) * F (v / ly)) hly.ne'
  rw [mul_zero, mul_one] at h
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have h1 : (∫ u in (0 : ℝ)..1, ((1 / ly : ℝ) : ℂ) * F (ly * u / ly))
      = ((1 / ly : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, F u := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [mul_div_cancel_left₀ u hly0]
  rw [h1, Complex.real_smul, Complex.ofReal_inv] at h
  have h3 : (ly : ℂ) * (((ly : ℂ)⁻¹) * ∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * F (v / ly))
      = ∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * F (v / ly) := by field_simp
  rw [← h3, ← h]
  push_cast; field_simp
theorem integral_rescale_hi {ly hi : ℝ} (hly : 0 < ly) (F : ℝ → ℂ) :
    (∫ v in (0 : ℝ)..(ly * hi), ((1 / ly : ℝ) : ℂ) * F (v / ly)) = ∫ u in (0 : ℝ)..hi, F u := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := hi)
    (f := fun v => ((1 / ly : ℝ) : ℂ) * F (v / ly)) hly.ne'
  rw [mul_zero] at h
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have h1 : (∫ u in (0 : ℝ)..hi, ((1 / ly : ℝ) : ℂ) * F (ly * u / ly))
      = ((1 / ly : ℝ) : ℂ) * ∫ u in (0 : ℝ)..hi, F u := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [mul_div_cancel_left₀ u hly0]
  rw [h1, Complex.real_smul, Complex.ofReal_inv] at h
  have h3 : (ly : ℂ) * (((ly : ℂ)⁻¹) * ∫ v in (0 : ℝ)..(ly * hi), ((1 / ly : ℝ) : ℂ) * F (v / ly))
      = ∫ v in (0 : ℝ)..(ly * hi), ((1 / ly : ℝ) : ℂ) * F (v / ly) := by field_simp
  rw [← h3, ← h]
  push_cast; field_simp
theorem DDc_SSleadMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (hP₂ : P₂.eval 0 = 0)
    {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSleadMU t₁ P₂ ly ε α ν β w) = XiMU t₁ P₂ ly ε := by
  have heq : (fun α ν β w => Zl ε α ν β * SSleadMU t₁ P₂ ly ε α ν β w)
      = fun α ν β w => ∫ u in (0 : ℝ)..1, ((t₁.kh.eval u : ℝ) : ℂ)
          * (CoreKernel t₁.q P₂ ly u 0 u 0 ε α ν β w - CoreKernel t₁.q P₂ ly 0 0 u u ε α ν β w) := by
    funext α ν β w
    unfold SSleadMU
    rw [← intervalIntegral.integral_const_mul]
    have hr := integral_rescale_one hly (fun u => ((t₁.kh.eval u : ℝ) : ℂ)
      * (CoreKernel t₁.q P₂ ly u 0 u 0 ε α ν β w - CoreKernel t₁.q P₂ ly 0 0 u u ε α ν β w))
    rw [← hr]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold CoreKernel
    rw [mul_zero, msh_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_div_cancel₀ v hly.ne']
    ring
  have hK_c : ContinuousOn (fun p : ℝ × ℂ × ℂ × ℂ × ℂ =>
      ((t₁.kh.eval p.1 : ℝ) : ℂ)
        * (CoreKernel t₁.q P₂ ly p.1 0 p.1 0 ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          - CoreKernel t₁.q P₂ ly 0 0 p.1 p.1 ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
      (Set.Icc 0 1 ×ˢ polyD ρ) := by
    have h1 := continuousOn_CoreKernel_comp (s := Set.Icc 0 1 ×ˢ polyD ρ) t₁.q P₂ ly hρ hε
      continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ)))
      continuous_snd fun _ hp => hp.2
    have h2 := continuousOn_CoreKernel_comp (s := Set.Icc 0 1 ×ˢ polyD ρ) t₁.q P₂ ly hρ hε
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    exact (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp continuous_fst)).continuousOn.mul (h1.sub h2)
  rw [heq, DDc_intervalIntegral hρ zero_le_one hK_c]
  unfold XiMU
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hc1 : PolyCont ρ (CoreKernel t₁.q P₂ ly u 0 u 0 ε) :=
    continuousOn_CoreKernel_comp (s := polyD ρ) t₁.q P₂ ly hρ hε
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
  have hc2 : PolyCont ρ (CoreKernel t₁.q P₂ ly 0 0 u u ε) :=
    continuousOn_CoreKernel_comp (s := polyD ρ) t₁.q P₂ ly hρ hε
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
  rw [DDc_const_mul, DDc_sub hρ hc1 hc2,
    DDc_CoreKernel_eq_XiCore t₁.q P₂ hP₂ hly hρ u 0 u 0 (max_le hu.2 zero_le_one) hε,
    DDc_CoreKernel_eq_XiCore t₁.q P₂ hP₂ hly hρ 0 0 u u (max_le hu.2 hu.2) hε]
theorem DDc_SSleadUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm)
    {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSleadUM P₁ t₂ ly ε α ν β w) = XiUM P₁ t₂ ly ε := by
  have heq : (fun α ν β w => Zl ε α ν β * SSleadUM P₁ t₂ ly ε α ν β w)
      = fun α ν β w => ∫ u in (0 : ℝ)..1, ((t₂.kh.eval u : ℝ) : ℂ)
          * (CoreKernel P₁ t₂.q ly 0 u 0 u ε α ν β w - CoreKernel P₁ t₂.q ly 0 0 u u ε α ν β w) := by
    funext α ν β w
    unfold SSleadUM
    rw [← intervalIntegral.integral_const_mul]
    have hr := integral_rescale_one hly (fun u => ((t₂.kh.eval u : ℝ) : ℂ)
      * (CoreKernel P₁ t₂.q ly 0 u 0 u ε α ν β w - CoreKernel P₁ t₂.q ly 0 0 u u ε α ν β w))
    rw [← hr]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold CoreKernel
    rw [mul_zero, msh_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_div_cancel₀ v hly.ne']
    ring
  have hK_c : ContinuousOn (fun p : ℝ × ℂ × ℂ × ℂ × ℂ =>
      ((t₂.kh.eval p.1 : ℝ) : ℂ)
        * (CoreKernel P₁ t₂.q ly 0 p.1 0 p.1 ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          - CoreKernel P₁ t₂.q ly 0 0 p.1 p.1 ε p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
      (Set.Icc 0 1 ×ˢ polyD ρ) := by
    have h1 := continuousOn_CoreKernel_comp (s := Set.Icc 0 1 ×ˢ polyD ρ) P₁ t₂.q ly hρ hε
      (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst
      continuous_snd fun _ hp => hp.2
    have h2 := continuousOn_CoreKernel_comp (s := Set.Icc 0 1 ×ˢ polyD ρ) P₁ t₂.q ly hρ hε
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    exact (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp continuous_fst)).continuousOn.mul (h1.sub h2)
  rw [heq, DDc_intervalIntegral hρ zero_le_one hK_c]
  unfold XiUM
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hc1 : PolyCont ρ (CoreKernel P₁ t₂.q ly 0 u 0 u ε) :=
    continuousOn_CoreKernel_comp (s := polyD ρ) P₁ t₂.q ly hρ hε
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
  have hc2 : PolyCont ρ (CoreKernel P₁ t₂.q ly 0 0 u u ε) :=
    continuousOn_CoreKernel_comp (s := polyD ρ) P₁ t₂.q ly hρ hε
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
  rw [DDc_const_mul, DDc_sub hρ hc1 hc2,
    DDc_CoreKernel_eq_XiCore P₁ t₂.q t₂.q_zero hly hρ 0 u 0 u (max_le zero_le_one hu.2) hε,
    DDc_CoreKernel_eq_XiCore P₁ t₂.q t₂.q_zero hly hρ 0 0 u u (max_le hu.2 hu.2) hε]
theorem DDc_SSleadMM (t₁ t₂ : MarkTerm)
    {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w) = XiMM t₁ t₂ ly ε := by
  have hly0 : ly ≠ 0 := hly.ne'
  set F1 : ℝ → ℝ → ℂ → ℂ → ℂ → ℂ → ℂ := fun u u' α ν β w =>
    ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
      * CoreKernel t₁.q t₂.q ly u u' u u' ε α ν β w
  set F2 : ℝ → ℝ → ℂ → ℂ → ℂ → ℂ → ℂ := fun u u' α ν β w =>
    ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
      * (CoreKernel t₁.q t₂.q ly 0 0 (u + u') (u + u') ε α ν β w
        - CoreKernel t₁.q t₂.q ly u 0 (u + u') u' ε α ν β w
        - CoreKernel t₁.q t₂.q ly 0 u' u (u + u') ε α ν β w)
  set F3 : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ := fun u α ν β w =>
    ((u * t₁.kh.eval u * t₂.kh.eval u : ℝ) : ℂ) * CoreKernel t₁.q t₂.q ly 0 0 u u ε α ν β w
  have c_u : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) => p.1.1) :=
    continuous_fst.comp continuous_fst
  have c_u' : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) => p.1.2) :=
    continuous_snd.comp continuous_fst
  have c_uu' : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) => p.1.1 + p.1.2) :=
    c_u.add c_u'
  have hpre12 : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) =>
      ((t₁.kh.eval p.1.1 : ℝ) : ℂ) * ((t₂.kh.eval p.1.2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp c_u)).mul
      (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp c_u'))
  have hF1_c : ContinuousOn (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) =>
      F1 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (Set.univ ×ˢ polyD ρ) :=
    hpre12.continuousOn.mul (continuousOn_CoreKernel_comp (s := Set.univ ×ˢ polyD ρ) t₁.q t₂.q ly hρ hε
      c_u c_u' c_u c_u' continuous_snd fun _ hp => hp.2)
  have hF2_c : ContinuousOn (fun p : (ℝ × ℝ) × (ℂ × ℂ × ℂ × ℂ) =>
      F2 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (Set.univ ×ˢ polyD ρ) := by
    have hK1 := continuousOn_CoreKernel_comp (s := Set.univ ×ˢ polyD ρ) t₁.q t₂.q ly hρ hε
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) c_uu' c_uu'
      continuous_snd fun _ hp => hp.2
    have hK2 := continuousOn_CoreKernel_comp (s := Set.univ ×ˢ polyD ρ) t₁.q t₂.q ly hρ hε
      c_u (continuous_const (y := (0 : ℝ))) c_uu' c_u' continuous_snd fun _ hp => hp.2
    have hK3 := continuousOn_CoreKernel_comp (s := Set.univ ×ˢ polyD ρ) t₁.q t₂.q ly hρ hε
      (continuous_const (y := (0 : ℝ))) c_u' c_u c_uu' continuous_snd fun _ hp => hp.2
    exact hpre12.continuousOn.mul ((hK1.sub hK2).sub hK3)
  have hF3_c : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      F3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (Set.Icc 0 1 ×ˢ polyD ρ) := by
    have hK := continuousOn_CoreKernel_comp (s := Set.Icc 0 1 ×ˢ polyD ρ) t₁.q t₂.q ly hρ hε
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    have hpre : Continuous (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((p.1 * t₁.kh.eval p.1 * t₂.kh.eval p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_fst.mul (t₁.kh.continuous.comp continuous_fst)).mul (t₂.kh.continuous.comp continuous_fst))
    exact hpre.continuousOn.mul hK
  have hsplit : (fun α ν β w => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w)
      = fun α ν β w =>
          (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, F1 u u' α ν β w)
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), F2 u u' α ν β w)
        + (∫ u in (0 : ℝ)..1, F3 u α ν β w) := by
    funext α ν β w
    unfold SSleadMM
    rw [mul_add, mul_add]
    have h1 : Zl ε α ν β * (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * exp (-(ε + w) * (v : ℂ)) * (1 - msh ε α ν β w w')
            * U0Pair t₁.q t₂.q ly ε α ν β w v w')
        = ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, F1 u u' α ν β w := by
      rw [← intervalIntegral.integral_const_mul,
        ← integral_rescale_one hly (fun u => ∫ u' in (0 : ℝ)..1, F1 u u' α ν β w)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← intervalIntegral.integral_const_mul,
        ← integral_rescale_one hly (fun u' => F1 (v / ly) u' α ν β w),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w' _ => ?_
      dsimp only [F1]; unfold CoreKernel
      rw [mul_div_cancel₀ v hly0, mul_div_cancel₀ w' hly0]; push_cast; ring
    have h2 : Zl ε α ν β * (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
                - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
                - (1 - msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')))
        = ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), F2 u u' α ν β w := by
      rw [← intervalIntegral.integral_const_mul,
        ← integral_rescale_one hly (fun u => ∫ u' in (0 : ℝ)..(1 - u), F2 u u' α ν β w)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← intervalIntegral.integral_const_mul,
        show ly - v = ly * (1 - v / ly) by field_simp,
        ← integral_rescale_hi hly (fun u' => F2 (v / ly) u' α ν β w),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w' _ => ?_
      dsimp only [F2]; unfold CoreKernel
      rw [mul_zero, msh_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_div_cancel₀ v hly0, mul_div_cancel₀ w' hly0,
        show ly * (v / ly + w' / ly) = v + w' by field_simp]
      push_cast; ring
    have h3 : Zl ε α ν β * (∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
            * ((t₂.kh.eval (v / ly) : ℝ) : ℂ) * U0Pair t₁.q t₂.q ly ε α ν β w v v)
        = ∫ u in (0 : ℝ)..1, F3 u α ν β w := by
      rw [← intervalIntegral.integral_const_mul, ← integral_rescale_one hly (fun u => F3 u α ν β w)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      dsimp only [F3]; unfold CoreKernel
      rw [mul_zero, msh_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_div_cancel₀ v hly0]
      push_cast; ring
    rw [h1, h2, h3]
  have hI1_c : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      ∫ u' in (0 : ℝ)..1, F1 p.1 u' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (Set.Icc 0 1 ×ˢ polyD ρ) := by
    have hmap : Continuous (fun q : ℝ × (ℝ × ℂ × ℂ × ℂ × ℂ) => ((q.2.1, q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have hc := hF1_c.comp (hmap.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ polyD ρ)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (BHB.MTP.SQ.isCompact_polyD ρ))
      zero_le_one (G := fun u' p => F1 p.1 u' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hc
  have hI2_c : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      ∫ u' in (0 : ℝ)..(1 - p.1), F2 p.1 u' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (Set.Icc 0 1 ×ˢ polyD ρ) := by
    have hre : ∀ p : ℝ × (ℂ × ℂ × ℂ × ℂ),
        (∫ u' in (0 : ℝ)..(1 - p.1), F2 p.1 u' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        = ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, F2 p.1 ((1 - p.1) * s) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      intro p
      by_cases h1p : 1 - p.1 = 0
      · simp [h1p]
      · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun u' => F2 p.1 u' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) h1p
        rw [mul_zero, mul_one, Complex.real_smul] at h
        have h1pc : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p
        rw [h, Complex.ofReal_inv]; field_simp
    refine ContinuousOn.congr (f := fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, F2 p.1 ((1 - p.1) * s) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_
      (fun p _ => hre p)
    refine (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul ?_
    have hc_map : Continuous (fun q : ℝ × (ℝ × ℂ × ℂ × ℂ × ℂ) => ((q.2.1, (1 - q.2.1) * q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    have hc := hF2_c.comp (hc_map.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ polyD ρ)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (BHB.MTP.SQ.isCompact_polyD ρ))
      zero_le_one (G := fun s p => F2 p.1 ((1 - p.1) * s) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hc
  have hP1 : PolyCont ρ (fun α ν β w => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, F1 u u' α ν β w) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (BHB.MTP.SQ.isCompact_polyD ρ) zero_le_one hI1_c
  have hP2 : PolyCont ρ (fun α ν β w => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), F2 u u' α ν β w) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (BHB.MTP.SQ.isCompact_polyD ρ) zero_le_one hI2_c
  have hP3 : PolyCont ρ (fun α ν β w => ∫ u in (0 : ℝ)..1, F3 u α ν β w) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (BHB.MTP.SQ.isCompact_polyD ρ) zero_le_one hF3_c
  have hP12 : PolyCont ρ (fun α ν β w =>
      (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, F1 u u' α ν β w)
      + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), F2 u u' α ν β w)) := hP1.add hP2
  rw [hsplit, DDc_add hρ hP12 hP3, DDc_add hρ hP1 hP2,
    DDc_intervalIntegral hρ zero_le_one hI1_c,
    DDc_intervalIntegral hρ zero_le_one hI2_c,
    DDc_intervalIntegral hρ zero_le_one hF3_c]
  unfold XiMM
  congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1u : ContinuousOn (fun p : ℝ × ℂ × ℂ × ℂ × ℂ => F1 u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (Set.Icc 0 1 ×ˢ polyD ρ) := by
        have h := hF1_c.comp ((((continuous_const (y := u)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
          (s := Set.Icc 0 1 ×ˢ polyD ρ)) fun _ hp => ⟨Set.mem_univ _, hp.2⟩
        exact h
      rw [DDc_intervalIntegral hρ zero_le_one h1u]
      refine intervalIntegral.integral_congr fun u' hu' => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu'
      dsimp only [F1]
      rw [DDc_const_mul, DDc_CoreKernel_eq_XiCore t₁.q t₂.q t₂.q_zero hly hρ u u' u u' (max_le hu.2 hu'.2) hε]
    · refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h2u : ContinuousOn (fun p : ℝ × ℂ × ℂ × ℂ × ℂ => F2 u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (Set.Icc 0 (1 - u) ×ˢ polyD ρ) := by
        have h := hF2_c.comp ((((continuous_const (y := u)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
          (s := Set.Icc 0 (1 - u) ×ˢ polyD ρ)) fun _ hp => ⟨Set.mem_univ _, hp.2⟩
        exact h
      rw [DDc_intervalIntegral hρ (by linarith [hu.2]) h2u]
      refine intervalIntegral.integral_congr fun u' hu' => ?_
      rw [Set.uIcc_of_le (by linarith [hu.2])] at hu'
      have huu : u + u' ≤ 1 := by linarith [hu'.2]
      have hu'1 : u' ≤ 1 := by linarith [hu.1, hu'.2]
      have hcA : PolyCont ρ (CoreKernel t₁.q t₂.q ly 0 0 (u + u') (u + u') ε) :=
        continuousOn_CoreKernel_comp (s := polyD ρ) t₁.q t₂.q ly hρ hε
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
      have hcB : PolyCont ρ (CoreKernel t₁.q t₂.q ly u 0 (u + u') u' ε) :=
        continuousOn_CoreKernel_comp (s := polyD ρ) t₁.q t₂.q ly hρ hε
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
      have hcC : PolyCont ρ (CoreKernel t₁.q t₂.q ly 0 u' u (u + u') ε) :=
        continuousOn_CoreKernel_comp (s := polyD ρ) t₁.q t₂.q ly hρ hε
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hx => hx
      have hcAB : PolyCont ρ (fun α ν β w => CoreKernel t₁.q t₂.q ly 0 0 (u + u') (u + u') ε α ν β w
          - CoreKernel t₁.q t₂.q ly u 0 (u + u') u' ε α ν β w) := hcA.sub hcB
      dsimp only [F2]
      rw [DDc_const_mul, DDc_sub hρ hcAB hcC, DDc_sub hρ hcA hcB,
        DDc_CoreKernel_eq_XiCore t₁.q t₂.q t₂.q_zero hly hρ 0 0 (u + u') (u + u') (max_le huu huu) hε,
        DDc_CoreKernel_eq_XiCore t₁.q t₂.q t₂.q_zero hly hρ u 0 (u + u') u' (max_le huu hu'1) hε,
        DDc_CoreKernel_eq_XiCore t₁.q t₂.q t₂.q_zero hly hρ 0 u' u (u + u') (max_le hu.2 huu) hε]
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    dsimp only [F3]
    rw [DDc_const_mul, DDc_CoreKernel_eq_XiCore t₁.q t₂.q t₂.q_zero hly hρ 0 0 u u (max_le hu.2 hu.2) hε]
theorem DDc_Glead_marked (g : MarkedTap) {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSleadMarked g ly ε α ν β w) = XiMarked g ly ε := by
  have hZ := continuousOn_Zl_polyD hρ hε
  have hpc_U : PolyCont ρ (fun α ν β w => Zl ε α ν β * U0Pair g.f g.f ly ε α ν β w 0 0) :=
    hZ.mul (((continuous_U0Pair_joint g.f g.f ly).comp
      (show Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((ε, x.1, x.2.1, x.2.2.1, x.2.2.2), (0 : ℝ), (0 : ℝ))) by fun_prop)).continuousOn)
  have hpc_MU : ∀ t₁ : MarkTerm, PolyCont ρ (fun α ν β w => Zl ε α ν β * SSleadMU t₁ g.f ly ε α ν β w) := fun t₁ =>
    hZ.mul (((continuous_SSleadMU t₁ g.f ly).comp
      (show Continuous (fun x : ℂ × ℂ × ℂ × ℂ => (ε, x.1, x.2.1, x.2.2.1, x.2.2.2)) by fun_prop)).continuousOn)
  have hpc_UM : ∀ t₂ : MarkTerm, PolyCont ρ (fun α ν β w => Zl ε α ν β * SSleadUM g.f t₂ ly ε α ν β w) := fun t₂ =>
    hZ.mul (((continuous_SSleadUM g.f t₂ ly).comp
      (show Continuous (fun x : ℂ × ℂ × ℂ × ℂ => (ε, x.1, x.2.1, x.2.2.1, x.2.2.2)) by fun_prop)).continuousOn)
  have hpc_MM : ∀ t₁ t₂ : MarkTerm, PolyCont ρ (fun α ν β w => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w) := fun t₁ t₂ =>
    hZ.mul (((continuous_SSleadMM t₁ t₂ ly).comp
      (show Continuous (fun x : ℂ × ℂ × ℂ × ℂ => (ε, x.1, x.2.1, x.2.2.1, x.2.2.2)) by fun_prop)).continuousOn)
  have hmul_list : ∀ {α : Type} (l : List α) (c : ℂ) (f : α → ℂ),
      c * (l.map f).sum = (l.map fun x => c * f x).sum := by
    intro α l c f; induction l with
    | nil => simp
    | cons x xs ih => simp [mul_add, ih]
  have hsplit : (fun α ν β w => Zl ε α ν β * SSleadMarked g ly ε α ν β w)
      = fun α ν β w =>
          (Zl ε α ν β * U0Pair g.f g.f ly ε α ν β w 0 0)
        + (g.marks.map fun t₁ => Zl ε α ν β * SSleadMU t₁ g.f ly ε α ν β w).sum
        + (g.marks.map fun t₂ => Zl ε α ν β * SSleadUM g.f t₂ ly ε α ν β w).sum
        + (g.marks.map fun t₁ => (g.marks.map fun t₂ => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w).sum).sum := by
    funext α ν β w
    unfold SSleadMarked
    rw [mul_add, mul_add, mul_add, hmul_list, hmul_list, hmul_list]
    congr 1; apply congrArg List.sum; apply List.map_congr_left; intro t₁ _; exact hmul_list _ _ _
  have h1 := polyCont_list_sum g.marks (fun t₁ α ν β w => Zl ε α ν β * SSleadMU t₁ g.f ly ε α ν β w)
    fun t₁ _ => hpc_MU t₁
  have h2 := polyCont_list_sum g.marks (fun t₂ α ν β w => Zl ε α ν β * SSleadUM g.f t₂ ly ε α ν β w)
    fun t₂ _ => hpc_UM t₂
  have h3 := polyCont_list_sum g.marks
    (fun t₁ α ν β w => (g.marks.map fun t₂ => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w).sum)
    fun t₁ _ => polyCont_list_sum g.marks (fun t₂ α ν β w => Zl ε α ν β * SSleadMM t₁ t₂ ly ε α ν β w)
      fun t₂ _ => hpc_MM t₁ t₂
  rw [hsplit, DDc_add hρ ((hpc_U.add h1).add h2) h3, DDc_add hρ (hpc_U.add h1) h2, DDc_add hρ hpc_U h1,
    DDc_list_sum hρ g.marks _ fun t₁ _ => hpc_MU t₁,
    DDc_list_sum hρ g.marks _ fun t₂ _ => hpc_UM t₂,
    DDc_list_sum hρ g.marks _ fun t₁ _ => polyCont_list_sum g.marks _ fun t₂ _ => hpc_MM t₁ t₂]
  have hUU : DDc ρ (fun α ν β w => Zl ε α ν β * U0Pair g.f g.f ly ε α ν β w 0 0)
      = XiCore g.f g.f ly 0 0 0 0 ε := by
    have e : (fun α ν β w => Zl ε α ν β * U0Pair g.f g.f ly ε α ν β w 0 0)
        = CoreKernel g.f g.f ly 0 0 0 0 ε := by
      funext α ν β w; unfold CoreKernel
      rw [mul_zero, msh_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
    rw [e]
    exact DDc_CoreKernel_eq_XiCore g.f g.f g.f_zero hly hρ 0 0 0 0 (max_le zero_le_one zero_le_one) hε
  unfold XiMarked
  rw [hUU]
  congr 1
  · congr 1
    · congr 1
      apply congrArg List.sum; apply List.map_congr_left; intro t₁ _
      exact DDc_SSleadMU t₁ g.f g.f_zero hly hρ hε
    · apply congrArg List.sum; apply List.map_congr_left; intro t₂ _
      exact DDc_SSleadUM g.f t₂ hly hρ hε
  · apply congrArg List.sum; apply List.map_congr_left; intro t₁ _
    rw [DDc_list_sum hρ g.marks _ fun t₂ _ => hpc_MM t₁ t₂]
    apply congrArg List.sum; apply List.map_congr_left; intro t₂ _
    exact DDc_SSleadMM t₁ t₂ hly hρ hε
theorem sqInt_intervalIntegral {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b) {F : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Set.Icc a b ×ˢ sqBdy r)) :
    sqInt r (fun ε => ∫ t in a..b, F t ε) = ∫ t in a..b, sqInt r (F t) := by
  have hrr : -r ≤ r := by linarith
  have hswap : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ s ∈ Set.Icc (-r) r, γ s ∈ sqBdy r) →
      (∫ s in (-r)..r, ∫ t in a..b, F t (γ s)) = ∫ t in a..b, ∫ s in (-r)..r, F t (γ s) := by
    intro γ hγ hγm
    apply intervalIntegral_intervalIntegral_swap
    rw [Set.uIoc_of_le hrr, Set.uIoc_of_le hab]
    have hc : ContinuousOn (Function.uncurry fun s t => F t (γ s)) (Set.Icc (-r) r ×ˢ Set.Icc a b) :=
      hF.comp (continuous_snd.prodMk (hγ.comp continuous_fst)).continuousOn fun p hp => ⟨hp.2, hγm p.1 hp.1⟩
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_side : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ s ∈ Set.Icc (-r) r, γ s ∈ sqBdy r) →
      IntervalIntegrable (fun t => ∫ s in (-r)..r, F t (γ s)) volume a b := by
    intro γ hγ hγm
    have hc : ContinuousOn (fun t => ∫ s in (-r)..r, F t (γ s)) (Set.Icc a b) :=
      BHB.MTP.SQ.continuousOn_intervalIntegral isCompact_Icc hrr (G := fun s t => F t (γ s))
        (hF.comp (continuous_snd.prodMk (hγ.comp continuous_fst)).continuousOn fun p hp => ⟨hp.2, hγm p.1 hp.1⟩)
    exact hc.intervalIntegrable_of_Icc hab
  have hb : ∀ s ∈ Set.Icc (-r) r, (s : ℂ) + ((-r : ℝ) : ℂ) * I ∈ sqBdy r :=
    fun s hs => bottom_mem_sqBdy (abs_le.mpr hs)
  have ht : ∀ s ∈ Set.Icc (-r) r, (s : ℂ) + (r : ℂ) * I ∈ sqBdy r :=
    fun s hs => top_mem_sqBdy (abs_le.mpr hs)
  have hri : ∀ s ∈ Set.Icc (-r) r, (r : ℂ) + (s : ℂ) * I ∈ sqBdy r :=
    fun s hs => right_mem_sqBdy (abs_le.mpr hs)
  have hl : ∀ s ∈ Set.Icc (-r) r, ((-r : ℝ) : ℂ) + (s : ℂ) * I ∈ sqBdy r :=
    fun s hs => left_mem_sqBdy (abs_le.mpr hs)
  have i1 := hint_side (by fun_prop) hb
  have i2 := hint_side (by fun_prop) ht
  have i3 := (hint_side (by fun_prop) hri).const_mul I
  have i4 := (hint_side (by fun_prop) hl).const_mul I
  unfold sqInt
  rw [hswap (by fun_prop) hb, hswap (by fun_prop) ht, hswap (by fun_prop) hri, hswap (by fun_prop) hl,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 i2,
    ← intervalIntegral.integral_add (i1.sub i2) i3,
    ← intervalIntegral.integral_sub ((i1.sub i2).add i3) i4]
theorem continuousOn_list_sum_sqBdy {α : Type*} {r : ℝ} (l : List α) (f : α → ℂ → ℂ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) (sqBdy r)) :
    ContinuousOn (fun ε => (l.map fun x => f x ε).sum) (sqBdy r) := by
  induction l with
  | nil => exact continuousOn_const
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x (by simp)).add (ih fun y hy => hf y (by simp [hy]))
theorem sqInt_list_sum {α : Type*} {r : ℝ} (hr : 0 ≤ r) (l : List α) (f : α → ℂ → ℂ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) (sqBdy r)) :
    sqInt r (fun ε => (l.map fun x => f x ε).sum) = (l.map fun x => sqInt r (f x)).sum := by
  induction l with
  | nil => simp [BHB.MTP.SQ.sqInt_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sqInt_add hr (hf x (by simp)) (continuousOn_list_sum_sqBdy xs f fun y hy => hf y (by simp [hy])),
      ih fun y hy => hf y (by simp [hy])]
theorem sqInt_exp_XiCore (P₁ P₂ : Polynomial ℝ) {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0)
    (α₀ β₀ σ₁ σ₂ L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * XiCore P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε)
      = (lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L₀ ly : ℂ) := by
  set pA : ℂ := ((L₀ - ly * α₀ : ℝ) : ℂ)
  set pB : ℂ := ((L₀ + ly * (β₀ - α₀) : ℝ) : ℂ)
  have hcA := fun n : ℕ => BHB.MTP.SQ.continuousOn_exp_div_pow_sqBdy hr pA n
  have hcB := fun n : ℕ => BHB.MTP.SQ.continuousOn_exp_div_pow_sqBdy hr pB n
  set c5A : ℂ := (a5Core P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ)
  set c4A : ℂ := (a4Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ)
  set c3A : ℂ := (a3Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ)
  set c2A : ℂ := (a2Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) ^ 2
  set c5B : ℂ := (b5Core P₁ P₂ σ₁ σ₂ : ℂ) / (ly : ℂ)
  set c4B : ℂ := (b4Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ)
  set c3B : ℂ := (b3Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ)
  set c2B : ℂ := (b2Core P₁ P₂ α₀ β₀ σ₁ σ₂ : ℂ) * (ly : ℂ) ^ 2
  have heq : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * XiCore P₁ P₂ ly α₀ β₀ σ₁ σ₂ ε)
      = fun ε =>
          (c5A * (exp (pA * ε) / ε ^ (4 + 1)) + c4A * (exp (pA * ε) / ε ^ (3 + 1))
            + c3A * (exp (pA * ε) / ε ^ (2 + 1)) + c2A * (exp (pA * ε) / ε ^ (1 + 1)))
        + (c5B * (exp (pB * ε) / ε ^ (4 + 1)) + c4B * (exp (pB * ε) / ε ^ (3 + 1))
            + c3B * (exp (pB * ε) / ε ^ (2 + 1)) + c2B * (exp (pB * ε) / ε ^ (1 + 1))) := by
    funext ε
    unfold XiCore
    have hEA : exp (ε * (L₀ : ℂ)) * exp (-ε * ((ly * α₀ : ℝ) : ℂ)) = exp (pA * ε) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [pA]; push_cast; ring
    have hEB : exp (ε * (L₀ : ℂ)) * exp (ε * ((ly * (β₀ - α₀) : ℝ) : ℂ)) = exp (pB * ε) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [pB]; push_cast; ring
    dsimp only [c5A, c4A, c3A, c2A, c5B, c4B, c3B, c2B]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hEA, hEB]
    ring
  have h1A : ContinuousOn (fun ε => c5A * (exp (pA * ε) / ε ^ (4 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcA 5)
  have h2A : ContinuousOn (fun ε => c4A * (exp (pA * ε) / ε ^ (3 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcA 4)
  have h3A : ContinuousOn (fun ε => c3A * (exp (pA * ε) / ε ^ (2 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcA 3)
  have h4A : ContinuousOn (fun ε => c2A * (exp (pA * ε) / ε ^ (1 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcA 2)
  have h1B : ContinuousOn (fun ε => c5B * (exp (pB * ε) / ε ^ (4 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcB 5)
  have h2B : ContinuousOn (fun ε => c4B * (exp (pB * ε) / ε ^ (3 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcB 4)
  have h3B : ContinuousOn (fun ε => c3B * (exp (pB * ε) / ε ^ (2 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcB 3)
  have h4B : ContinuousOn (fun ε => c2B * (exp (pB * ε) / ε ^ (1 + 1))) (sqBdy r) :=
    continuousOn_const.mul (hcB 2)
  rw [heq,
    sqInt_add hr.le (co_add (co_add (co_add h1A h2A) h3A) h4A) (co_add (co_add (co_add h1B h2B) h3B) h4B),
    sqInt_add hr.le (co_add (co_add h1A h2A) h3A) h4A, sqInt_add hr.le (co_add h1A h2A) h3A, sqInt_add hr.le h1A h2A,
    sqInt_add hr.le (co_add (co_add h1B h2B) h3B) h4B, sqInt_add hr.le (co_add h1B h2B) h3B, sqInt_add hr.le h1B h2B,
    sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  unfold lpCore
  dsimp only [c5A, c4A, c3A, c2A, c5B, c4B, c3B, c2B, pA, pB]
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring
private lemma continuousOn_XiCore_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    (P₁ P₂ : Polynomial ℝ) {r : ℝ} (hr : 0 < r) (ly : ℝ)
    {a0 b0 s1 s2 : α → ℝ} {e : α → ℂ}
    (ha0 : Continuous a0) (hb0 : Continuous b0) (hs1 : Continuous s1) (hs2 : Continuous s2)
    (he : Continuous e) (hmem : ∀ x ∈ s, e x ∈ sqBdy r) :
    ContinuousOn (fun x => XiCore P₁ P₂ ly (a0 x) (b0 x) (s1 x) (s2 x) (e x)) s := by
  have h := (continuousOn_XiCore P₁ P₂ hr ly).comp
    ((((ha0.prodMk hb0).prodMk (hs1.prodMk hs2)).prodMk he).continuousOn (s := s))
    fun x hx => ⟨Set.mem_univ _, hmem x hx⟩
  exact h
theorem sqInt_exp_XiMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) {r : ℝ} (hr : 0 < r)
    {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * XiMU t₁ P₂ ly ε)
      = (lpMU t₁ P₂ L₀ ly : ℂ) := by
  have heq : (fun ε => exp (ε * (L₀ : ℂ)) * XiMU t₁ P₂ ly ε)
      = fun ε => ∫ u in (0 : ℝ)..1, ((t₁.kh.eval u : ℝ) : ℂ)
          * (exp (ε * (L₀ : ℂ)) * XiCore t₁.q P₂ ly u 0 u 0 ε
            - exp (ε * (L₀ : ℂ)) * XiCore t₁.q P₂ ly 0 0 u u ε) := by
    funext ε; unfold XiMU; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have hF_c : ContinuousOn (fun p : ℝ × ℂ => ((t₁.kh.eval p.1 : ℝ) : ℂ)
      * (exp (p.2 * (L₀ : ℂ)) * XiCore t₁.q P₂ ly p.1 0 p.1 0 p.2
        - exp (p.2 * (L₀ : ℂ)) * XiCore t₁.q P₂ ly 0 0 p.1 p.1 p.2)) (Set.Icc 0 1 ×ˢ sqBdy r) := by
    have h1 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q P₂ hr ly
      continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ)))
      continuous_snd fun _ hp => hp.2
    have h2 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q P₂ hr ly
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    have hE : ContinuousOn (fun p : ℝ × ℂ => exp (p.2 * (L₀ : ℂ))) (Set.Icc 0 1 ×ˢ sqBdy r) :=
      (Complex.continuous_exp.comp (continuous_snd.mul continuous_const)).continuousOn
    exact (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp continuous_fst)).continuousOn.mul
      ((hE.mul h1).sub (hE.mul h2))
  rw [heq, sqInt_intervalIntegral hr.le zero_le_one hF_c, ← intervalIntegral.integral_const_mul]
  unfold lpMU
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hE1 : ContinuousOn (fun ε : ℂ => exp (ε * (L₀ : ℂ))) (sqBdy r) :=
    (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  have hc1 : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore t₁.q P₂ ly u 0 u 0 ε) (sqBdy r) :=
    hE1.mul (continuousOn_XiCore_comp (s := sqBdy r) t₁.q P₂ hr ly
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
  have hc2 : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore t₁.q P₂ ly 0 0 u u ε) (sqBdy r) :=
    hE1.mul (continuousOn_XiCore_comp (s := sqBdy r) t₁.q P₂ hr ly
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
  rw [sqInt_const_mul, sqInt_sub hr.le hc1 hc2, mul_left_comm (2 * π * I)⁻¹, mul_sub,
    sqInt_exp_XiCore t₁.q P₂ hr hly, sqInt_exp_XiCore t₁.q P₂ hr hly]
  push_cast; ring
theorem sqInt_exp_XiUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) {r : ℝ} (hr : 0 < r)
    {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * XiUM P₁ t₂ ly ε)
      = (lpUM P₁ t₂ L₀ ly : ℂ) := by
  have heq : (fun ε => exp (ε * (L₀ : ℂ)) * XiUM P₁ t₂ ly ε)
      = fun ε => ∫ u in (0 : ℝ)..1, ((t₂.kh.eval u : ℝ) : ℂ)
          * (exp (ε * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 u 0 u ε
            - exp (ε * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 0 u u ε) := by
    funext ε; unfold XiUM; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have hF_c : ContinuousOn (fun p : ℝ × ℂ => ((t₂.kh.eval p.1 : ℝ) : ℂ)
      * (exp (p.2 * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 p.1 0 p.1 p.2
        - exp (p.2 * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 0 p.1 p.1 p.2)) (Set.Icc 0 1 ×ˢ sqBdy r) := by
    have h1 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) P₁ t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst
      continuous_snd fun _ hp => hp.2
    have h2 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) P₁ t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    have hE : ContinuousOn (fun p : ℝ × ℂ => exp (p.2 * (L₀ : ℂ))) (Set.Icc 0 1 ×ˢ sqBdy r) :=
      (Complex.continuous_exp.comp (continuous_snd.mul continuous_const)).continuousOn
    exact (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp continuous_fst)).continuousOn.mul
      ((hE.mul h1).sub (hE.mul h2))
  rw [heq, sqInt_intervalIntegral hr.le zero_le_one hF_c, ← intervalIntegral.integral_const_mul]
  unfold lpUM
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hE1 : ContinuousOn (fun ε : ℂ => exp (ε * (L₀ : ℂ))) (sqBdy r) :=
    (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  have hc1 : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 u 0 u ε) (sqBdy r) :=
    hE1.mul (continuousOn_XiCore_comp (s := sqBdy r) P₁ t₂.q hr ly
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
  have hc2 : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore P₁ t₂.q ly 0 0 u u ε) (sqBdy r) :=
    hE1.mul (continuousOn_XiCore_comp (s := sqBdy r) P₁ t₂.q hr ly
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
  rw [sqInt_const_mul, sqInt_sub hr.le hc1 hc2, mul_left_comm (2 * π * I)⁻¹, mul_sub,
    sqInt_exp_XiCore P₁ t₂.q hr hly, sqInt_exp_XiCore P₁ t₂.q hr hly]
  push_cast; ring
theorem sqInt_exp_XiMM (t₁ t₂ : MarkTerm) {r : ℝ} (hr : 0 < r)
    {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * XiMM t₁ t₂ ly ε)
      = (lpMM t₁ t₂ L₀ ly : ℂ) := by
  have hE : Continuous (fun ε : ℂ => exp (ε * (L₀ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  set G1 : ℝ → ℝ → ℂ → ℂ := fun u u' ε =>
    ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
      * (exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly u u' u u' ε)
  set G2 : ℝ → ℝ → ℂ → ℂ := fun u u' ε =>
    ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
      * (exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly 0 0 (u + u') (u + u') ε
        - exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly u 0 (u + u') u' ε
        - exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly 0 u' u (u + u') ε)
  set G3 : ℝ → ℂ → ℂ := fun u ε =>
    ((u * t₁.kh.eval u * t₂.kh.eval u : ℝ) : ℂ) * (exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly 0 0 u u ε)
  have c_u : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
  have c_u' : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
  have c_uu' : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.1 + p.1.2) := c_u.add c_u'
  have hpre12 : Continuous (fun p : (ℝ × ℝ) × ℂ =>
      ((t₁.kh.eval p.1.1 : ℝ) : ℂ) * ((t₂.kh.eval p.1.2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp c_u)).mul
      (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp c_u'))
  have hEc : ContinuousOn (fun p : (ℝ × ℝ) × ℂ => exp (p.2 * (L₀ : ℂ))) (Set.univ ×ˢ sqBdy r) :=
    (hE.comp continuous_snd).continuousOn
  have hG1_c : ContinuousOn (fun p : (ℝ × ℝ) × ℂ => G1 p.1.1 p.1.2 p.2) (Set.univ ×ˢ sqBdy r) :=
    hpre12.continuousOn.mul (hEc.mul (continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      c_u c_u' c_u c_u' continuous_snd fun _ hp => hp.2))
  have hG2_c : ContinuousOn (fun p : (ℝ × ℝ) × ℂ => G2 p.1.1 p.1.2 p.2) (Set.univ ×ˢ sqBdy r) := by
    have hK1 := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) c_uu' c_uu'
      continuous_snd fun _ hp => hp.2
    have hK2 := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      c_u (continuous_const (y := (0 : ℝ))) c_uu' c_u' continuous_snd fun _ hp => hp.2
    have hK3 := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) c_u' c_u c_uu' continuous_snd fun _ hp => hp.2
    exact hpre12.continuousOn.mul (((hEc.mul hK1).sub (hEc.mul hK2)).sub (hEc.mul hK3))
  have hG3_c : ContinuousOn (fun p : ℝ × ℂ => G3 p.1 p.2) (Set.Icc 0 1 ×ˢ sqBdy r) := by
    have hK := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
      continuous_snd fun _ hp => hp.2
    have hpre : Continuous (fun p : ℝ × ℂ => ((p.1 * t₁.kh.eval p.1 * t₂.kh.eval p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_fst.mul (t₁.kh.continuous.comp continuous_fst)).mul (t₂.kh.continuous.comp continuous_fst))
    exact hpre.continuousOn.mul ((hE.comp continuous_snd).continuousOn.mul hK)
  have hI1_c : ContinuousOn (fun p : ℝ × ℂ => ∫ u' in (0 : ℝ)..1, G1 p.1 u' p.2) (Set.Icc 0 1 ×ˢ sqBdy r) := by
    have hmap : Continuous (fun q : ℝ × (ℝ × ℂ) => ((q.2.1, q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have hc := hG1_c.comp (hmap.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ sqBdy r)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (isCompact_sqBdy r)) zero_le_one
      (G := fun u' p => G1 p.1 u' p.2) hc
  have hI2_c : ContinuousOn (fun p : ℝ × ℂ => ∫ u' in (0 : ℝ)..(1 - p.1), G2 p.1 u' p.2) (Set.Icc 0 1 ×ˢ sqBdy r) := by
    have hre : ∀ p : ℝ × ℂ, (∫ u' in (0 : ℝ)..(1 - p.1), G2 p.1 u' p.2)
        = ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, G2 p.1 ((1 - p.1) * s) p.2 := by
      intro p
      by_cases h1p : 1 - p.1 = 0
      · simp [h1p]
      · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun u' => G2 p.1 u' p.2) h1p
        rw [mul_zero, mul_one, Complex.real_smul] at h
        have h1pc : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p
        rw [h, Complex.ofReal_inv]; field_simp
    refine ContinuousOn.congr (f := fun p : ℝ × ℂ =>
        ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, G2 p.1 ((1 - p.1) * s) p.2) ?_ (fun p _ => hre p)
    refine (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul ?_
    have hc_map : Continuous (fun q : ℝ × (ℝ × ℂ) => ((q.2.1, (1 - q.2.1) * q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    have hc := hG2_c.comp (hc_map.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ sqBdy r)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (isCompact_sqBdy r)) zero_le_one
      (G := fun s p => G2 p.1 ((1 - p.1) * s) p.2) hc
  have hS1_c : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, G1 u u' ε) (sqBdy r) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one hI1_c
  have hS2_c : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), G2 u u' ε) (sqBdy r) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one hI2_c
  have hS3_c : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1, G3 u ε) (sqBdy r) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one hG3_c
  have heq : (fun ε => exp (ε * (L₀ : ℂ)) * XiMM t₁ t₂ ly ε)
      = fun ε => (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, G1 u u' ε)
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), G2 u u' ε)
        + (∫ u in (0 : ℝ)..1, G3 u ε) := by
    funext ε; unfold XiMM; rw [mul_add, mul_add]
    congr 1
    · congr 1
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u' _ => by dsimp only [G1]; ring
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u' _ => by dsimp only [G2]; ring
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by dsimp only [G3]; ring
  rw [heq, sqInt_add hr.le (co_add hS1_c hS2_c) hS3_c, sqInt_add hr.le hS1_c hS2_c, mul_add, mul_add,
    sqInt_intervalIntegral hr.le zero_le_one hI1_c,
    sqInt_intervalIntegral hr.le zero_le_one hI2_c,
    sqInt_intervalIntegral hr.le zero_le_one hG3_c]
  unfold lpMM; push_cast
  congr 1
  · congr 1
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have h1u : ContinuousOn (fun p : ℝ × ℂ => G1 u p.1 p.2) (Set.Icc 0 1 ×ˢ sqBdy r) := by
        have h := hG1_c.comp ((((continuous_const (y := u)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
          (s := Set.Icc 0 1 ×ˢ sqBdy r)) fun _ hp => ⟨Set.mem_univ _, hp.2⟩
        exact h
      rw [sqInt_intervalIntegral hr.le zero_le_one h1u, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u' _ => ?_
      dsimp only [G1]
      rw [sqInt_const_mul, mul_left_comm (2 * π * I)⁻¹, sqInt_exp_XiCore t₁.q t₂.q hr hly]
      push_cast; ring
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h2u : ContinuousOn (fun p : ℝ × ℂ => G2 u p.1 p.2) (Set.Icc 0 (1 - u) ×ˢ sqBdy r) := by
        have h := hG2_c.comp ((((continuous_const (y := u)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
          (s := Set.Icc 0 (1 - u) ×ˢ sqBdy r)) fun _ hp => ⟨Set.mem_univ _, hp.2⟩
        exact h
      rw [sqInt_intervalIntegral hr.le (by linarith [hu.2]) h2u, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u' _ => ?_
      have hca : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly 0 0 (u + u') (u + u') ε) (sqBdy r) :=
        hE.continuousOn.mul (continuousOn_XiCore_comp (s := sqBdy r) t₁.q t₂.q hr ly
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
      have hcb : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly u 0 (u + u') u' ε) (sqBdy r) :=
        hE.continuousOn.mul (continuousOn_XiCore_comp (s := sqBdy r) t₁.q t₂.q hr ly
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
      have hcc : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore t₁.q t₂.q ly 0 u' u (u + u') ε) (sqBdy r) :=
        hE.continuousOn.mul (continuousOn_XiCore_comp (s := sqBdy r) t₁.q t₂.q hr ly
          continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
      dsimp only [G2]
      rw [sqInt_const_mul, sqInt_sub hr.le (co_sub hca hcb) hcc, sqInt_sub hr.le hca hcb,
        mul_left_comm (2 * π * I)⁻¹, mul_sub (2 * π * I)⁻¹, mul_sub (2 * π * I)⁻¹,
        sqInt_exp_XiCore t₁.q t₂.q hr hly, sqInt_exp_XiCore t₁.q t₂.q hr hly,
        sqInt_exp_XiCore t₁.q t₂.q hr hly]
      push_cast; ring
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [G3]
    rw [sqInt_const_mul, mul_left_comm (2 * π * I)⁻¹, sqInt_exp_XiCore t₁.q t₂.q hr hly]
    push_cast; ring
theorem continuousOn_XiMU (t₁ : MarkTerm) (P₂ : Polynomial ℝ) {r : ℝ} (hr : 0 < r) (ly : ℝ) :
    ContinuousOn (XiMU t₁ P₂ ly) (sqBdy r) := by
  have h1 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q P₂ hr ly
    continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ)))
    continuous_snd fun _ hp => hp.2
  have h2 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q P₂ hr ly
    (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
    continuous_snd fun _ hp => hp.2
  exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one
    ((Complex.continuous_ofReal.comp (t₁.kh.continuous.comp continuous_fst)).continuousOn.mul (h1.sub h2))
theorem continuousOn_XiUM (P₁ : Polynomial ℝ) (t₂ : MarkTerm) {r : ℝ} (hr : 0 < r) (ly : ℝ) :
    ContinuousOn (XiUM P₁ t₂ ly) (sqBdy r) := by
  have h1 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) P₁ t₂.q hr ly
    (continuous_const (y := (0 : ℝ))) continuous_fst (continuous_const (y := (0 : ℝ))) continuous_fst
    continuous_snd fun _ hp => hp.2
  have h2 := continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) P₁ t₂.q hr ly
    (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
    continuous_snd fun _ hp => hp.2
  exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one
    ((Complex.continuous_ofReal.comp (t₂.kh.continuous.comp continuous_fst)).continuousOn.mul (h1.sub h2))
theorem continuousOn_XiMM (t₁ t₂ : MarkTerm) {r : ℝ} (hr : 0 < r) (ly : ℝ) :
    ContinuousOn (XiMM t₁ t₂ ly) (sqBdy r) := by
  have c_u : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
  have c_u' : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
  have c_uu' : Continuous (fun p : (ℝ × ℝ) × ℂ => p.1.1 + p.1.2) := c_u.add c_u'
  have hK1 := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
    c_u c_u' c_u c_u' continuous_snd fun _ hp => hp.2
  have hpre : Continuous (fun p : (ℝ × ℝ) × ℂ =>
      ((t₁.kh.eval p.1.1 : ℝ) : ℂ) * ((t₂.kh.eval p.1.2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp c_u)).mul
      (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp c_u'))
  have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
      ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ) * XiCore t₁.q t₂.q ly u u' u u' ε) (sqBdy r) := by
    have hmap : Continuous (fun q : ℝ × (ℝ × ℂ) => ((q.2.1, q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have hc := (hpre.continuousOn.mul hK1).comp (hmap.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ sqBdy r)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one
      (BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (isCompact_sqBdy r)) zero_le_one
        (G := fun u' p => ((t₁.kh.eval p.1 : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ) * XiCore t₁.q t₂.q ly p.1 u' p.1 u' p.2) hc)
  have h2_in : ContinuousOn (fun p : (ℝ × ℝ) × ℂ =>
      ((t₁.kh.eval p.1.1 : ℝ) : ℂ) * ((t₂.kh.eval p.1.2 : ℝ) : ℂ)
        * (XiCore t₁.q t₂.q ly 0 0 (p.1.1 + p.1.2) (p.1.1 + p.1.2) p.2
          - XiCore t₁.q t₂.q ly p.1.1 0 (p.1.1 + p.1.2) p.1.2 p.2
          - XiCore t₁.q t₂.q ly 0 p.1.2 p.1.1 (p.1.1 + p.1.2) p.2)) (Set.univ ×ˢ sqBdy r) := by
    have ha := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) c_uu' c_uu'
      continuous_snd fun _ hp => hp.2
    have hb := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      c_u (continuous_const (y := (0 : ℝ))) c_uu' c_u' continuous_snd fun _ hp => hp.2
    have hc := continuousOn_XiCore_comp (s := Set.univ ×ˢ sqBdy r) t₁.q t₂.q hr ly
      (continuous_const (y := (0 : ℝ))) c_u' c_u c_uu' continuous_snd fun _ hp => hp.2
    exact hpre.continuousOn.mul ((ha.sub hb).sub hc)
  have h2 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
      ((t₁.kh.eval u : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
        * (XiCore t₁.q t₂.q ly 0 0 (u + u') (u + u') ε
          - XiCore t₁.q t₂.q ly u 0 (u + u') u' ε
          - XiCore t₁.q t₂.q ly 0 u' u (u + u') ε)) (sqBdy r) := by
    refine BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one ?_
    have hre : ∀ p : ℝ × ℂ,
        (∫ u' in (0 : ℝ)..(1 - p.1),
          ((t₁.kh.eval p.1 : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
            * (XiCore t₁.q t₂.q ly 0 0 (p.1 + u') (p.1 + u') p.2
              - XiCore t₁.q t₂.q ly p.1 0 (p.1 + u') u' p.2
              - XiCore t₁.q t₂.q ly 0 u' p.1 (p.1 + u') p.2))
        = ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1,
            ((t₁.kh.eval p.1 : ℝ) : ℂ) * ((t₂.kh.eval ((1 - p.1) * s) : ℝ) : ℂ)
              * (XiCore t₁.q t₂.q ly 0 0 (p.1 + (1 - p.1) * s) (p.1 + (1 - p.1) * s) p.2
                - XiCore t₁.q t₂.q ly p.1 0 (p.1 + (1 - p.1) * s) ((1 - p.1) * s) p.2
                - XiCore t₁.q t₂.q ly 0 ((1 - p.1) * s) p.1 (p.1 + (1 - p.1) * s) p.2) := by
      intro p
      by_cases h1p : 1 - p.1 = 0
      · simp [h1p]
      · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun u' => ((t₁.kh.eval p.1 : ℝ) : ℂ) * ((t₂.kh.eval u' : ℝ) : ℂ)
            * (XiCore t₁.q t₂.q ly 0 0 (p.1 + u') (p.1 + u') p.2
              - XiCore t₁.q t₂.q ly p.1 0 (p.1 + u') u' p.2
              - XiCore t₁.q t₂.q ly 0 u' p.1 (p.1 + u') p.2)) h1p
        rw [mul_zero, mul_one, Complex.real_smul] at h
        have h1pc : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p
        rw [h, Complex.ofReal_inv]; field_simp
    refine ContinuousOn.congr (f := fun p : ℝ × ℂ => ((1 - p.1 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, _) ?_
      (fun p _ => hre p)
    have hc_map : Continuous (fun q : ℝ × (ℝ × ℂ) => ((q.2.1, (1 - q.2.1) * q.1), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    have hc := h2_in.comp (hc_map.continuousOn (s := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ sqBdy r)))
      fun _ hq => ⟨Set.mem_univ _, hq.2.2⟩
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul
      (BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_Icc.prod (isCompact_sqBdy r)) zero_le_one hc)
  have h3 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..1,
      ((u * t₁.kh.eval u * t₂.kh.eval u : ℝ) : ℂ) * XiCore t₁.q t₂.q ly 0 0 u u ε) (sqBdy r) :=
    BHB.MTP.SQ.continuousOn_intervalIntegral (isCompact_sqBdy r) zero_le_one
      ((Complex.continuous_ofReal.comp
        ((continuous_fst.mul (t₁.kh.continuous.comp continuous_fst)).mul
          (t₂.kh.continuous.comp continuous_fst))).continuousOn.mul
        (continuousOn_XiCore_comp (s := Set.Icc 0 1 ×ˢ sqBdy r) t₁.q t₂.q hr ly
          (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) continuous_fst continuous_fst
          continuous_snd fun _ hp => hp.2))
  exact (h1.add h2).add h3
theorem sqInt_exp_Xi_marked (g : MarkedTap) {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * XiMarked g ly ε)
      = (leadPolyMarked g L₀ ly : ℂ) := by
  have hE : ContinuousOn (fun ε : ℂ => exp (ε * (L₀ : ℂ))) (sqBdy r) :=
    (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  have hmul_list : ∀ {α : Type} (l : List α) (c : ℂ) (f : α → ℂ),
      c * (l.map f).sum = (l.map fun x => c * f x).sum := by
    intro α l c f; induction l with
    | nil => simp
    | cons x xs ih => simp [mul_add, ih]
  have hofReal_list : ∀ {α : Type} (l : List α) (f : α → ℝ),
      (((l.map f).sum : ℝ) : ℂ) = (l.map fun x => (f x : ℂ)).sum := by
    intro α l f; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  have hcont_list : ∀ {α : Type} (l : List α) (f : α → ℂ → ℂ),
      (∀ x ∈ l, ContinuousOn (f x) (sqBdy r)) → ContinuousOn (fun ε => (l.map fun x => f x ε).sum) (sqBdy r) := by
    intro α l f hf; induction l with
    | nil => exact continuousOn_const
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf x (by simp)).add (ih fun y hy => hf y (by simp [hy]))
  have hcU : ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiCore g.f g.f ly 0 0 0 0 ε) (sqBdy r) :=
    hE.mul (continuousOn_XiCore_comp (s := sqBdy r) g.f g.f hr ly
      continuous_const continuous_const continuous_const continuous_const continuous_id fun _ hε => hε)
  have hcMU : ∀ t₁ ∈ g.marks, ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiMU t₁ g.f ly ε) (sqBdy r) :=
    fun t₁ _ => hE.mul (continuousOn_XiMU t₁ g.f hr ly)
  have hcUM : ∀ t₂ ∈ g.marks, ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiUM g.f t₂ ly ε) (sqBdy r) :=
    fun t₂ _ => hE.mul (continuousOn_XiUM g.f t₂ hr ly)
  have hcMM : ∀ t₁ ∈ g.marks, ∀ t₂ ∈ g.marks,
      ContinuousOn (fun ε => exp (ε * (L₀ : ℂ)) * XiMM t₁ t₂ ly ε) (sqBdy r) :=
    fun t₁ _ t₂ _ => hE.mul (continuousOn_XiMM t₁ t₂ hr ly)
  have hsplit : (fun ε => exp (ε * (L₀ : ℂ)) * XiMarked g ly ε)
      = fun ε =>
          (exp (ε * (L₀ : ℂ)) * XiCore g.f g.f ly 0 0 0 0 ε)
        + (g.marks.map fun t₁ => exp (ε * (L₀ : ℂ)) * XiMU t₁ g.f ly ε).sum
        + (g.marks.map fun t₂ => exp (ε * (L₀ : ℂ)) * XiUM g.f t₂ ly ε).sum
        + (g.marks.map fun t₁ => (g.marks.map fun t₂ => exp (ε * (L₀ : ℂ)) * XiMM t₁ t₂ ly ε).sum).sum := by
    funext ε; unfold XiMarked
    rw [mul_add, mul_add, mul_add, hmul_list, hmul_list, hmul_list]
    congr 1; apply congrArg List.sum; apply List.map_congr_left; intro t₁ _; exact hmul_list _ _ _
  have c1 := hcont_list g.marks _ hcMU
  have c2 := hcont_list g.marks _ hcUM
  have c3 := hcont_list g.marks _ fun t₁ ht₁ => hcont_list g.marks _ fun t₂ ht₂ => hcMM t₁ ht₁ t₂ ht₂
  rw [hsplit, sqInt_add hr.le (co_add (co_add hcU c1) c2) c3, sqInt_add hr.le (co_add hcU c1) c2,
    sqInt_add hr.le hcU c1,
    mul_add, mul_add, mul_add,
    sqInt_exp_XiCore g.f g.f hr hly,
    sqInt_list_sum hr.le g.marks _ hcMU,
    sqInt_list_sum hr.le g.marks _ hcUM,
    sqInt_list_sum hr.le g.marks _ fun t₁ ht₁ => hcont_list g.marks _ fun t₂ ht₂ => hcMM t₁ ht₁ t₂ ht₂,
    hmul_list, hmul_list, hmul_list]
  unfold leadPolyMarked; push_cast
  rw [hofReal_list, hofReal_list, hofReal_list]
  congr 1
  · congr 1
    · congr 1
      apply congrArg List.sum; apply List.map_congr_left; intro t₁ _
      exact sqInt_exp_XiMU t₁ g.f hr hly L₀
    · apply congrArg List.sum; apply List.map_congr_left; intro t₂ _
      exact sqInt_exp_XiUM g.f t₂ hr hly L₀
  · apply congrArg List.sum; apply List.map_congr_left; intro t₁ ht₁
    rw [sqInt_list_sum hr.le g.marks _ fun t₂ ht₂ => hcMM t₁ ht₁ t₂ ht₂, hmul_list, hofReal_list]
    apply congrArg List.sum; apply List.map_congr_left; intro t₂ _
    exact sqInt_exp_XiMM t₁ t₂ hr hly L₀
theorem lpCore_diag (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L (θ * L) = lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ 1 θ * L ^ 3 := by
  unfold lpCore
  field_simp
theorem leadPolyMarked_diag (g : MarkedTap) {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    leadPolyMarked g L (θ * L) = -(cPMarked g θ) / 2 * L ^ 3 := by
  have hmul_list : ∀ {α : Type} (l : List α) (f : α → ℝ) (c : ℝ),
      (l.map fun x => f x * c).sum = (l.map f).sum * c := by
    intro α l f c; induction l with
    | nil => simp
    | cons x xs ih => simp [add_mul, ih]
  have hMU : ∀ t₁ : MarkTerm, lpMU t₁ g.f L (θ * L) = lpMU t₁ g.f 1 θ * L ^ 3 := fun t₁ => by
    unfold lpMU
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [lpCore_diag _ _ _ _ _ _ hθ hL, lpCore_diag _ _ _ _ _ _ hθ hL]; ring
  have hUM : ∀ t₂ : MarkTerm, lpUM g.f t₂ L (θ * L) = lpUM g.f t₂ 1 θ * L ^ 3 := fun t₂ => by
    unfold lpUM
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [lpCore_diag _ _ _ _ _ _ hθ hL, lpCore_diag _ _ _ _ _ _ hθ hL]; ring
  have hMM : ∀ t₁ t₂ : MarkTerm, lpMM t₁ t₂ L (θ * L) = lpMM t₁ t₂ 1 θ * L ^ 3 := fun t₁ t₂ => by
    unfold lpMM
    rw [add_mul, add_mul]
    congr 1
    · congr 1
      · rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u' _ => ?_
        rw [lpCore_diag _ _ _ _ _ _ hθ hL]; ring
      · rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u' _ => ?_
        rw [lpCore_diag _ _ _ _ _ _ hθ hL, lpCore_diag _ _ _ _ _ _ hθ hL,
          lpCore_diag _ _ _ _ _ _ hθ hL]; ring
    · rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [lpCore_diag _ _ _ _ _ _ hθ hL]; ring
  unfold cPMarked leadPolyMarked
  rw [lpCore_diag _ _ _ _ _ _ hθ hL]
  have e1 : (g.marks.map fun t₁ => lpMU t₁ g.f L (θ * L)).sum
      = (g.marks.map fun t₁ => lpMU t₁ g.f 1 θ).sum * L ^ 3 := by
    rw [← hmul_list]; congr 1; exact List.map_congr_left fun t₁ _ => hMU t₁
  have e2 : (g.marks.map fun t₂ => lpUM g.f t₂ L (θ * L)).sum
      = (g.marks.map fun t₂ => lpUM g.f t₂ 1 θ).sum * L ^ 3 := by
    rw [← hmul_list]; congr 1; exact List.map_congr_left fun t₂ _ => hUM t₂
  have e3 : (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ L (θ * L)).sum).sum
      = (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ).sum).sum * L ^ 3 := by
    rw [← hmul_list]; congr 1; refine List.map_congr_left fun t₁ _ => ?_
    rw [← hmul_list]; congr 1; exact List.map_congr_left fun t₂ _ => hMM t₁ t₂
  rw [e1, e2, e3]; ring
private lemma lp_shift_d4 {θ c A_b A L : ℝ} (hθ : 0 < θ) (hAb : 0 ≤ A_b)
    (hA : |A| ≤ A_b) (hL : 1 ≤ L) :
    |((A * L - c) ^ 4 - (A * L) ^ 4) / (24 * (θ * L))|
      ≤ ((4 * A_b ^ 3 * |c| + 6 * A_b ^ 2 * |c| ^ 2 + 4 * A_b * |c| ^ 3 + |c| ^ 4) / (24 * θ)) * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have heq : ((A * L - c) ^ 4 - (A * L) ^ 4) / (24 * (θ * L))
      = (-4 * A ^ 3 * c * L ^ 2 + 6 * A ^ 2 * c ^ 2 * L - 4 * A * c ^ 3 + c ^ 4 / L) / (24 * θ) := by
    field_simp; ring
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 24 * θ)]
  have h1 : |-4 * A ^ 3 * c * L ^ 2| ≤ 4 * A_b ^ 3 * |c| * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_pow, abs_of_pos (by positivity : 0 < L ^ 2)]
    gcongr
  have h2 : |6 * A ^ 2 * c ^ 2 * L| ≤ 6 * A_b ^ 2 * |c| ^ 2 * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_pow, abs_pow, abs_of_pos hL0]
    calc 6 * |A| ^ 2 * |c| ^ 2 * L ≤ 6 * A_b ^ 2 * |c| ^ 2 * L := by gcongr
      _ ≤ 6 * A_b ^ 2 * |c| ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : |-4 * A * c ^ 3| ≤ 4 * A_b * |c| ^ 3 * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
    calc 4 * |A| * |c| ^ 3 ≤ 4 * A_b * |c| ^ 3 := by gcongr
      _ ≤ 4 * A_b * |c| ^ 3 * L ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have h4 : |c ^ 4 / L| ≤ |c| ^ 4 * L ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos hL0]
    calc |c| ^ 4 / L ≤ |c| ^ 4 := div_le_self (by positivity) hL
      _ ≤ |c| ^ 4 * L ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have htri : |-4 * A ^ 3 * c * L ^ 2 + 6 * A ^ 2 * c ^ 2 * L - 4 * A * c ^ 3 + c ^ 4 / L|
      ≤ |-4 * A ^ 3 * c * L ^ 2| + |6 * A ^ 2 * c ^ 2 * L| + |-4 * A * c ^ 3| + |c ^ 4 / L| := by
    have hsub : -4 * A ^ 3 * c * L ^ 2 + 6 * A ^ 2 * c ^ 2 * L - 4 * A * c ^ 3 + c ^ 4 / L
        = ((-4 * A ^ 3 * c * L ^ 2 + 6 * A ^ 2 * c ^ 2 * L) + (-4 * A * c ^ 3)) + c ^ 4 / L := by ring
    rw [hsub]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ (4 * A_b ^ 3 * |c| * L ^ 2 + 6 * A_b ^ 2 * |c| ^ 2 * L ^ 2
            + 4 * A_b * |c| ^ 3 * L ^ 2 + |c| ^ 4 * L ^ 2) / (24 * θ) :=
          div_le_div_of_nonneg_right (htri.trans (by linarith)) (by positivity)
    _ = _ := by ring
private lemma lp_shift_d3 {c A_b A L : ℝ} (hAb : 0 ≤ A_b) (hA : |A| ≤ A_b) (hL : 1 ≤ L) :
    |((A * L - c) ^ 3 - (A * L) ^ 3) / 6|
      ≤ ((3 * A_b ^ 2 * |c| + 3 * A_b * |c| ^ 2 + |c| ^ 3) / 6) * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have heq : (A * L - c) ^ 3 - (A * L) ^ 3 = (-3 * A ^ 2 * c * L ^ 2 + 3 * A * c ^ 2 * L) + (-c ^ 3) := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h1 : |-3 * A ^ 2 * c * L ^ 2| ≤ 3 * A_b ^ 2 * |c| * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_pow, abs_of_pos (by positivity : 0 < L ^ 2)]; gcongr
  have h2 : |3 * A * c ^ 2 * L| ≤ 3 * A_b * |c| ^ 2 * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_of_pos hL0]
    calc 3 * |A| * |c| ^ 2 * L ≤ 3 * A_b * |c| ^ 2 * L := by gcongr
      _ ≤ 3 * A_b * |c| ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : |-c ^ 3| ≤ |c| ^ 3 * L ^ 2 := by
    rw [abs_neg, abs_pow]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  have htri : |(-3 * A ^ 2 * c * L ^ 2 + 3 * A * c ^ 2 * L) + (-c ^ 3)|
      ≤ |-3 * A ^ 2 * c * L ^ 2| + |3 * A * c ^ 2 * L| + |-c ^ 3| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc _ ≤ (3 * A_b ^ 2 * |c| * L ^ 2 + 3 * A_b * |c| ^ 2 * L ^ 2 + |c| ^ 3 * L ^ 2) / 6 :=
        div_le_div_of_nonneg_right (htri.trans (by linarith)) (by positivity)
    _ = _ := by ring
private lemma lp_shift_d2 {θ c A_b A L : ℝ} (hθ : 0 < θ)
    (hA : |A| ≤ A_b) (hL : 1 ≤ L) :
    |(θ * L) * ((A * L - c) ^ 2 - (A * L) ^ 2) / 2|
      ≤ (θ * (2 * A_b * |c| + |c| ^ 2) / 2) * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have heq : (θ * L) * ((A * L - c) ^ 2 - (A * L) ^ 2) / 2
      = θ * ((-2 * A * c) * L ^ 2 + c ^ 2 * L) / 2 := by ring
  rw [heq, abs_div, abs_mul, abs_of_pos hθ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |-2 * A * c * L ^ 2| ≤ 2 * A_b * |c| * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < L ^ 2)]; gcongr
  have h2 : |c ^ 2 * L| ≤ |c| ^ 2 * L ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  calc _ ≤ θ * (2 * A_b * |c| * L ^ 2 + |c| ^ 2 * L ^ 2) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hθ.le) (by positivity)
    _ = _ := by ring
private lemma lp_shift_d1 {θ c A L : ℝ} (hθ : 0 < θ) (hL : 1 ≤ L) :
    |(θ * L) ^ 2 * ((A * L - c) - A * L)| ≤ (θ ^ 2 * |c|) * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have heq : (θ * L) ^ 2 * ((A * L - c) - A * L) = -(θ ^ 2 * c) * L ^ 2 := by ring
  rw [heq, abs_mul, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hθ), abs_of_pos (sq_pos_of_pos hL0)]
private lemma lpCore_sub_alg (A5 A4 A3 A2 B5 B4 B3 B2 α₀ β₀ θ L c : ℝ) (hθ : θ ≠ 0) (hL : L ≠ 0) :
    (A5 / (θ * L) * (L - c - θ * L * α₀) ^ 4 / 24 + A4 * (L - c - θ * L * α₀) ^ 3 / 6
      + A3 * (θ * L) * (L - c - θ * L * α₀) ^ 2 / 2 + A2 * (θ * L) ^ 2 * (L - c - θ * L * α₀)
      + B5 / (θ * L) * (L - c + θ * L * (β₀ - α₀)) ^ 4 / 24 + B4 * (L - c + θ * L * (β₀ - α₀)) ^ 3 / 6
      + B3 * (θ * L) * (L - c + θ * L * (β₀ - α₀)) ^ 2 / 2 + B2 * (θ * L) ^ 2 * (L - c + θ * L * (β₀ - α₀)))
    - (A5 / (θ * L) * (L - θ * L * α₀) ^ 4 / 24 + A4 * (L - θ * L * α₀) ^ 3 / 6
      + A3 * (θ * L) * (L - θ * L * α₀) ^ 2 / 2 + A2 * (θ * L) ^ 2 * (L - θ * L * α₀)
      + B5 / (θ * L) * (L + θ * L * (β₀ - α₀)) ^ 4 / 24 + B4 * (L + θ * L * (β₀ - α₀)) ^ 3 / 6
      + B3 * (θ * L) * (L + θ * L * (β₀ - α₀)) ^ 2 / 2 + B2 * (θ * L) ^ 2 * (L + θ * L * (β₀ - α₀)))
    = (A5 * (((1 - θ * α₀) * L - c) ^ 4 - ((1 - θ * α₀) * L) ^ 4) / (24 * (θ * L))
        + A4 * (((1 - θ * α₀) * L - c) ^ 3 - ((1 - θ * α₀) * L) ^ 3) / 6
        + A3 * ((θ * L) * (((1 - θ * α₀) * L - c) ^ 2 - ((1 - θ * α₀) * L) ^ 2) / 2)
        + A2 * ((θ * L) ^ 2 * (((1 - θ * α₀) * L - c) - (1 - θ * α₀) * L)))
      + (B5 * (((1 + θ * (β₀ - α₀)) * L - c) ^ 4 - ((1 + θ * (β₀ - α₀)) * L) ^ 4) / (24 * (θ * L))
        + B4 * (((1 + θ * (β₀ - α₀)) * L - c) ^ 3 - ((1 + θ * (β₀ - α₀)) * L) ^ 3) / 6
        + B3 * ((θ * L) * (((1 + θ * (β₀ - α₀)) * L - c) ^ 2 - ((1 + θ * (β₀ - α₀)) * L) ^ 2) / 2)
        + B2 * ((θ * L) ^ 2 * (((1 + θ * (β₀ - α₀)) * L - c) - (1 + θ * (β₀ - α₀)) * L))) := by
  field_simp; ring
theorem lpCore_approx_bound (P₁ P₂ : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α₀ β₀ σ₁ σ₂ : ℝ,
      α₀ ∈ Set.Icc (0 : ℝ) 1 → β₀ ∈ Set.Icc (0 : ℝ) 1 →
      σ₁ ∈ Set.Icc (0 : ℝ) 1 → σ₂ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ L : ℝ, 1 ≤ L →
        |lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ (L - c) (θ * L) - lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ 1 θ * L ^ 3|
          ≤ K * L ^ 2 := by
  set S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hbnd : ∀ f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ, Continuous f → ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ S, |f q| ≤ M := by
    intro f hf
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun q hq =>
      (Real.norm_eq_abs (f q) ▸ hM q hq).trans (le_max_left M 0)⟩
  have ca0 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) := continuous_fst.comp continuous_fst
  have cb0 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) := continuous_snd.comp continuous_fst
  have c00 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m00 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m00 P₁ P₂).comp continuous_snd
  have c10 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m10 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m10 P₁ P₂).comp continuous_snd
  have c01 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m01 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m01 P₁ P₂).comp continuous_snd
  have c11 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m11 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m11 P₁ P₂).comp continuous_snd
  have c02 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m02 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m02 P₁ P₂).comp continuous_snd
  have c12 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m12 P₁ P₂ q.2.1 q.2.2) :=
    (continuous_m12 P₁ P₂).comp continuous_snd
  obtain ⟨Ma5, hMa5, b_a5⟩ := hbnd (fun q => a5Core P₁ P₂ q.2.1 q.2.2) (c00.const_mul 6)
  obtain ⟨Ma4, hMa4, b_a4⟩ := hbnd (fun q => a4Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    (((c10.const_mul 4).sub (c01.const_mul 2)).add (((ca0.const_mul 2).add (cb0.const_mul 3)).mul c00))
  obtain ⟨Ma3, hMa3, b_a3⟩ := hbnd (fun q => a3Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    ((((c02.const_mul (-2)).add (((ca0.const_mul 2).add cb0).mul c10)).add
      (((cb0.const_mul 3).sub (ca0.const_mul 2)).mul c01)).add (((ca0.const_mul 2).mul cb0).mul c00))
  obtain ⟨Ma2, hMa2, b_a2⟩ := hbnd (fun q => a2Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    (((c12.const_mul (-2)).add (((cb0.const_mul 3).sub (ca0.const_mul 2)).mul c11)).add
      (((ca0.const_mul 2).mul cb0).mul c10))
  obtain ⟨Mb5, hMb5, b_b5⟩ := hbnd (fun q => b5Core P₁ P₂ q.2.1 q.2.2) (c00.const_mul (-3))
  obtain ⟨Mb4, hMb4, b_b4⟩ := hbnd (fun q => b4Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    (((c10.const_mul (-2)).add c01).add ((cb0.sub ca0).mul c00))
  obtain ⟨Mb3, hMb3, b_b3⟩ := hbnd (fun q => b3Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    ((c02.add ((cb0.sub ca0).mul c10)).add ((ca0.sub cb0).mul c01))
  obtain ⟨Mb2, hMb2, b_b2⟩ := hbnd (fun q => b2Core P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2)
    (c12.add ((ca0.sub cb0).mul c11))
  set A_b : ℝ := 1 + θ
  have hAb0 : 0 ≤ A_b := by positivity
  set D4 : ℝ := (4 * A_b ^ 3 * |c| + 6 * A_b ^ 2 * |c| ^ 2 + 4 * A_b * |c| ^ 3 + |c| ^ 4) / (24 * θ)
  set D3 : ℝ := (3 * A_b ^ 2 * |c| + 3 * A_b * |c| ^ 2 + |c| ^ 3) / 6
  set D2 : ℝ := θ * (2 * A_b * |c| + |c| ^ 2) / 2
  set D1 : ℝ := θ ^ 2 * |c|
  set K : ℝ := (Ma5 + Mb5) * D4 + (Ma4 + Mb4) * D3 + (Ma3 + Mb3) * D2 + (Ma2 + Mb2) * D1
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun α₀ β₀ σ₁ σ₂ hα hβ hσ₁ hσ₂ L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hq : ((α₀, β₀), (σ₁, σ₂)) ∈ S := ⟨⟨hα, hβ⟩, ⟨hσ₁, hσ₂⟩⟩
  have hA1 : |1 - θ * α₀| ≤ A_b := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hθ, abs_of_nonneg hα.1]
    dsimp only [A_b]; nlinarith [hα.2]
  have hA2 : |1 + θ * (β₀ - α₀)| ≤ A_b := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hθ]
    have hba : |β₀ - α₀| ≤ 1 := abs_le.mpr ⟨by linarith [hα.2, hβ.1], by linarith [hα.1, hβ.2]⟩
    dsimp only [A_b]; nlinarith
  rw [← lpCore_diag P₁ P₂ α₀ β₀ σ₁ σ₂ hθ.ne' hL0.ne']
  have hde := lpCore_sub_alg (a5Core P₁ P₂ σ₁ σ₂) (a4Core P₁ P₂ α₀ β₀ σ₁ σ₂)
    (a3Core P₁ P₂ α₀ β₀ σ₁ σ₂) (a2Core P₁ P₂ α₀ β₀ σ₁ σ₂)
    (b5Core P₁ P₂ σ₁ σ₂) (b4Core P₁ P₂ α₀ β₀ σ₁ σ₂)
    (b3Core P₁ P₂ α₀ β₀ σ₁ σ₂) (b2Core P₁ P₂ α₀ β₀ σ₁ σ₂) α₀ β₀ θ L c hθ.ne' hL0.ne'
  change |(_ - _)| ≤ K * L ^ 2
  unfold lpCore
  rw [hde]
  have b1 : |a5Core P₁ P₂ σ₁ σ₂ * (((1 - θ * α₀) * L - c) ^ 4 - ((1 - θ * α₀) * L) ^ 4) / (24 * (θ * L))|
      ≤ Ma5 * (D4 * L ^ 2) := by
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul (b_a5 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d4 hθ hAb0 hA1 hL) (abs_nonneg _) hMa5
  have b2 : |a4Core P₁ P₂ α₀ β₀ σ₁ σ₂ * (((1 - θ * α₀) * L - c) ^ 3 - ((1 - θ * α₀) * L) ^ 3) / 6|
      ≤ Ma4 * (D3 * L ^ 2) := by
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul (b_a4 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d3 hAb0 hA1 hL) (abs_nonneg _) hMa4
  have b3 : |a3Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ((θ * L) * (((1 - θ * α₀) * L - c) ^ 2 - ((1 - θ * α₀) * L) ^ 2) / 2)|
      ≤ Ma3 * (D2 * L ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (b_a3 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d2 hθ hA1 hL) (abs_nonneg _) hMa3
  have b4 : |a2Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ((θ * L) ^ 2 * (((1 - θ * α₀) * L - c) - (1 - θ * α₀) * L))|
      ≤ Ma2 * (D1 * L ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (b_a2 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d1 hθ hL) (abs_nonneg _) hMa2
  have b5 : |b5Core P₁ P₂ σ₁ σ₂ * (((1 + θ * (β₀ - α₀)) * L - c) ^ 4 - ((1 + θ * (β₀ - α₀)) * L) ^ 4) / (24 * (θ * L))|
      ≤ Mb5 * (D4 * L ^ 2) := by
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul (b_b5 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d4 hθ hAb0 hA2 hL) (abs_nonneg _) hMb5
  have b6 : |b4Core P₁ P₂ α₀ β₀ σ₁ σ₂ * (((1 + θ * (β₀ - α₀)) * L - c) ^ 3 - ((1 + θ * (β₀ - α₀)) * L) ^ 3) / 6|
      ≤ Mb4 * (D3 * L ^ 2) := by
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul (b_b4 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d3 hAb0 hA2 hL) (abs_nonneg _) hMb4
  have b7 : |b3Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ((θ * L) * (((1 + θ * (β₀ - α₀)) * L - c) ^ 2 - ((1 + θ * (β₀ - α₀)) * L) ^ 2) / 2)|
      ≤ Mb3 * (D2 * L ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (b_b3 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d2 hθ hA2 hL) (abs_nonneg _) hMb3
  have b8 : |b2Core P₁ P₂ α₀ β₀ σ₁ σ₂ * ((θ * L) ^ 2 * (((1 + θ * (β₀ - α₀)) * L - c) - (1 + θ * (β₀ - α₀)) * L))|
      ≤ Mb2 * (D1 * L ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (b_b2 ((α₀, β₀), (σ₁, σ₂)) hq) (lp_shift_d1 hθ hL) (abs_nonneg _) hMb2
  have htri : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : ℝ,
      |(x1 + x2 + x3 + x4) + (y1 + y2 + y3 + y4)|
        ≤ (|x1| + |x2| + |x3| + |x4|) + (|y1| + |y2| + |y3| + |y4|) := fun _ _ _ _ _ _ _ _ =>
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)))
  calc _ ≤ (Ma5 * (D4 * L ^ 2) + Ma4 * (D3 * L ^ 2) + Ma3 * (D2 * L ^ 2) + Ma2 * (D1 * L ^ 2))
          + (Mb5 * (D4 * L ^ 2) + Mb4 * (D3 * L ^ 2) + Mb3 * (D2 * L ^ 2) + Mb2 * (D1 * L ^ 2)) := by
        refine (htri _ _ _ _ _ _ _ _).trans ?_
        linarith [b1, b2, b3, b4, b5, b6, b7, b8]
    _ = K * L ^ 2 := by dsimp only [K]; ring
private lemma lpMU_approx_bound (t₁ : MarkTerm) (P₂ : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      |lpMU t₁ P₂ (L - c) (θ * L) - lpMU t₁ P₂ 1 θ * L ^ 3| ≤ K * L ^ 2 := by
  obtain ⟨Kc, hKc, hc⟩ := lpCore_approx_bound t₁.q P₂ hθ c
  refine ⟨2 * t₁.K0 * Kc, mul_nonneg (mul_nonneg (by norm_num) t₁.K0_nonneg) hKc, fun L hL => ?_⟩
  unfold lpMU
  have c_map1 : Continuous (fun u : ℝ => ((u, (0 : ℝ)), (u, (0 : ℝ)))) :=
    (continuous_id.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_const)
  have c_map2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
    (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
  have k1a := (continuous_lpCore t₁.q P₂ (L - c) (θ * L)).comp c_map1
  have k1b := (continuous_lpCore t₁.q P₂ (L - c) (θ * L)).comp c_map2
  have k2a := (continuous_lpCore t₁.q P₂ 1 θ).comp c_map1
  have k2b := (continuous_lpCore t₁.q P₂ 1 θ).comp c_map2
  have h1 : Continuous (fun u : ℝ => t₁.kh.eval u
      * (lpCore t₁.q P₂ u 0 u 0 (L - c) (θ * L) - lpCore t₁.q P₂ 0 0 u u (L - c) (θ * L))) :=
    t₁.kh.continuous.mul (k1a.sub k1b)
  have h2 : Continuous (fun u : ℝ => (t₁.kh.eval u
      * (lpCore t₁.q P₂ u 0 u 0 1 θ - lpCore t₁.q P₂ 0 0 u u 1 θ)) * L ^ 3) :=
    (t₁.kh.continuous.mul (k2a.sub k2b)).mul continuous_const
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * t₁.K0 * Kc * L ^ 2)
    fun u hu => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [Real.norm_eq_abs, show t₁.kh.eval u * (lpCore t₁.q P₂ u 0 u 0 (L - c) (θ * L)
        - lpCore t₁.q P₂ 0 0 u u (L - c) (θ * L))
      - t₁.kh.eval u * (lpCore t₁.q P₂ u 0 u 0 1 θ - lpCore t₁.q P₂ 0 0 u u 1 θ) * L ^ 3
      = t₁.kh.eval u * ((lpCore t₁.q P₂ u 0 u 0 (L - c) (θ * L) - lpCore t₁.q P₂ u 0 u 0 1 θ * L ^ 3)
        - (lpCore t₁.q P₂ 0 0 u u (L - c) (θ * L) - lpCore t₁.q P₂ 0 0 u u 1 θ * L ^ 3)) by ring,
    abs_mul]
  calc _ ≤ t₁.K0 * (Kc * L ^ 2 + Kc * L ^ 2) :=
        mul_le_mul (t₁.kh_bound u huI)
          ((abs_sub _ _).trans (add_le_add (hc u 0 u 0 huI h0I huI h0I L hL)
            (hc 0 0 u u h0I h0I huI huI L hL)))
          (abs_nonneg _) t₁.K0_nonneg
    _ = 2 * t₁.K0 * Kc * L ^ 2 := by ring
private lemma lpUM_approx_bound (P₁ : Polynomial ℝ) (t₂ : MarkTerm) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      |lpUM P₁ t₂ (L - c) (θ * L) - lpUM P₁ t₂ 1 θ * L ^ 3| ≤ K * L ^ 2 := by
  obtain ⟨Kc, hKc, hc⟩ := lpCore_approx_bound P₁ t₂.q hθ c
  refine ⟨2 * t₂.K0 * Kc, mul_nonneg (mul_nonneg (by norm_num) t₂.K0_nonneg) hKc, fun L hL => ?_⟩
  unfold lpUM
  have c_map1 : Continuous (fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), u))) :=
    (continuous_const.prodMk continuous_id).prodMk (continuous_const.prodMk continuous_id)
  have c_map2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
    (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
  have k1a := (continuous_lpCore P₁ t₂.q (L - c) (θ * L)).comp c_map1
  have k1b := (continuous_lpCore P₁ t₂.q (L - c) (θ * L)).comp c_map2
  have k2a := (continuous_lpCore P₁ t₂.q 1 θ).comp c_map1
  have k2b := (continuous_lpCore P₁ t₂.q 1 θ).comp c_map2
  have h1 : Continuous (fun u : ℝ => t₂.kh.eval u
      * (lpCore P₁ t₂.q 0 u 0 u (L - c) (θ * L) - lpCore P₁ t₂.q 0 0 u u (L - c) (θ * L))) :=
    t₂.kh.continuous.mul (k1a.sub k1b)
  have h2 : Continuous (fun u : ℝ => (t₂.kh.eval u
      * (lpCore P₁ t₂.q 0 u 0 u 1 θ - lpCore P₁ t₂.q 0 0 u u 1 θ)) * L ^ 3) :=
    (t₂.kh.continuous.mul (k2a.sub k2b)).mul continuous_const
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * t₂.K0 * Kc * L ^ 2)
    fun u hu => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [Real.norm_eq_abs, show t₂.kh.eval u * (lpCore P₁ t₂.q 0 u 0 u (L - c) (θ * L)
        - lpCore P₁ t₂.q 0 0 u u (L - c) (θ * L))
      - t₂.kh.eval u * (lpCore P₁ t₂.q 0 u 0 u 1 θ - lpCore P₁ t₂.q 0 0 u u 1 θ) * L ^ 3
      = t₂.kh.eval u * ((lpCore P₁ t₂.q 0 u 0 u (L - c) (θ * L) - lpCore P₁ t₂.q 0 u 0 u 1 θ * L ^ 3)
        - (lpCore P₁ t₂.q 0 0 u u (L - c) (θ * L) - lpCore P₁ t₂.q 0 0 u u 1 θ * L ^ 3)) by ring,
    abs_mul]
  calc _ ≤ t₂.K0 * (Kc * L ^ 2 + Kc * L ^ 2) :=
        mul_le_mul (t₂.kh_bound u huI)
          ((abs_sub _ _).trans (add_le_add (hc 0 u 0 u h0I huI h0I huI L hL)
            (hc 0 0 u u h0I h0I huI huI L hL)))
          (abs_nonneg _) t₂.K0_nonneg
    _ = 2 * t₂.K0 * Kc * L ^ 2 := by ring
private lemma lpMM_T1_approx (t₁ t₂ : MarkTerm) {θ c Kc L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ α₀ β₀ σ₁ σ₂ : ℝ, α₀ ∈ Set.Icc (0 : ℝ) 1 → β₀ ∈ Set.Icc (0 : ℝ) 1 →
      σ₁ ∈ Set.Icc (0 : ℝ) 1 → σ₂ ∈ Set.Icc (0 : ℝ) 1 → ∀ L' : ℝ, 1 ≤ L' →
      |lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ (L' - c) (θ * L') - lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ 1 θ * L' ^ 3|
        ≤ Kc * L' ^ 2) :
    |(∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L))
      - (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ) * L ^ 3|
      ≤ t₁.K0 * t₂.K0 * Kc * L ^ 2 := by
  have hK1 := t₁.K0_nonneg; have hK2 := t₂.K0_nonneg
  have hpair : Continuous (fun p : ℝ × ℝ => ((p.1, p.2), (p.1, p.2))) :=
    (continuous_fst.prodMk continuous_snd).prodMk (continuous_fst.prodMk continuous_snd)
  have k1 := (continuous_lpCore t₁.q t₂.q (L - c) (θ * L)).comp hpair
  have k2 := (continuous_lpCore t₁.q t₂.q 1 θ).comp hpair
  have c1 : Continuous (fun p : ℝ × ℝ => t₁.kh.eval p.1 * t₂.kh.eval p.2
      * lpCore t₁.q t₂.q p.1 p.2 p.1 p.2 (L - c) (θ * L)) :=
    ((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul k1
  have c2 : Continuous (fun p : ℝ × ℝ => t₁.kh.eval p.1 * t₂.kh.eval p.2
      * lpCore t₁.q t₂.q p.1 p.2 p.1 p.2 1 θ * L ^ 3) :=
    (((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul k2).mul continuous_const
  have hG1 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..1,
      t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u u' =>
      t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)) c1 0 1
  have hG2 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..1,
      t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u u' =>
      t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3) c2 0 1
  have hpull : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ) * L ^ 3
      = ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3 := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ => (intervalIntegral.integral_mul_const _ _).symm
  rw [hpull, ← intervalIntegral.integral_sub (hG1.intervalIntegrable 0 1) (hG2.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := t₁.K0 * t₂.K0 * Kc * L ^ 2)
    fun u hu => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have i1 : IntervalIntegrable (fun u' => t₁.kh.eval u * t₂.kh.eval u'
      * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)) volume 0 1 :=
    (c1.comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun u' => t₁.kh.eval u * t₂.kh.eval u'
      * lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3) volume 0 1 :=
    (c2.comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub i1 i2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := t₁.K0 * t₂.K0 * Kc * L ^ 2)
    fun u' hu' => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu'
  have hu'I : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'.1.le, hu'.2⟩
  rw [Real.norm_eq_abs, show t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)
      - t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3
      = (t₁.kh.eval u * t₂.kh.eval u') * (lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)
        - lpCore t₁.q t₂.q u u' u u' 1 θ * L ^ 3) by ring, abs_mul, abs_mul]
  calc _ ≤ (t₁.K0 * t₂.K0) * (Kc * L ^ 2) :=
        mul_le_mul (mul_le_mul (t₁.kh_bound u huI) (t₂.kh_bound u' hu'I) (abs_nonneg _) hK1)
          (hc u u' u u' huI hu'I huI hu'I L hL) (abs_nonneg _) (mul_nonneg hK1 hK2)
    _ = t₁.K0 * t₂.K0 * Kc * L ^ 2 := by ring
private lemma lpMM_T2_approx (t₁ t₂ : MarkTerm) {θ c Kc L : ℝ} (hKc : 0 ≤ Kc) (hL : 1 ≤ L)
    (hc : ∀ α₀ β₀ σ₁ σ₂ : ℝ, α₀ ∈ Set.Icc (0 : ℝ) 1 → β₀ ∈ Set.Icc (0 : ℝ) 1 →
      σ₁ ∈ Set.Icc (0 : ℝ) 1 → σ₂ ∈ Set.Icc (0 : ℝ) 1 → ∀ L' : ℝ, 1 ≤ L' →
      |lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ (L' - c) (θ * L') - lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ 1 θ * L' ^ 3|
        ≤ Kc * L' ^ 2) :
    |(∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
            - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
            - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L)))
      - (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ)) * L ^ 3|
      ≤ 3 * t₁.K0 * t₂.K0 * Kc * L ^ 2 := by
  have hK1 := t₁.K0_nonneg; have hK2 := t₂.K0_nonneg
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have mA : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), (p.1 + p.2, p.1 + p.2))) :=
    (continuous_const.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk (continuous_fst.add continuous_snd))
  have mB : Continuous (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), (p.1 + p.2, p.2))) :=
    (continuous_fst.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk continuous_snd)
  have mC : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), p.2), (p.1, p.1 + p.2))) :=
    (continuous_const.prodMk continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  have k1a := (continuous_lpCore t₁.q t₂.q (L - c) (θ * L)).comp mA
  have k1b := (continuous_lpCore t₁.q t₂.q (L - c) (θ * L)).comp mB
  have k1c := (continuous_lpCore t₁.q t₂.q (L - c) (θ * L)).comp mC
  have k2a := (continuous_lpCore t₁.q t₂.q 1 θ).comp mA
  have k2b := (continuous_lpCore t₁.q t₂.q 1 θ).comp mB
  have k2c := (continuous_lpCore t₁.q t₂.q 1 θ).comp mC
  have c1 : Continuous (fun p : ℝ × ℝ => t₁.kh.eval p.1 * t₂.kh.eval p.2
      * (lpCore t₁.q t₂.q 0 0 (p.1 + p.2) (p.1 + p.2) (L - c) (θ * L)
        - lpCore t₁.q t₂.q p.1 0 (p.1 + p.2) p.2 (L - c) (θ * L)
        - lpCore t₁.q t₂.q 0 p.2 p.1 (p.1 + p.2) (L - c) (θ * L))) :=
    ((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul ((k1a.sub k1b).sub k1c)
  have c2 : Continuous (fun p : ℝ × ℝ => t₁.kh.eval p.1 * t₂.kh.eval p.2
      * (lpCore t₁.q t₂.q 0 0 (p.1 + p.2) (p.1 + p.2) 1 θ
        - lpCore t₁.q t₂.q p.1 0 (p.1 + p.2) p.2 1 θ
        - lpCore t₁.q t₂.q 0 p.2 p.1 (p.1 + p.2) 1 θ) * L ^ 3) :=
    (((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul
      ((k2a.sub k2b).sub k2c)).mul continuous_const
  have hG1 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u),
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
          - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
          - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun u u' =>
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
          - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
          - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L))) c1 (continuous_const.sub continuous_id)
  have hG2 : Continuous (fun u : ℝ => ∫ u' in (0 : ℝ)..(1 - u),
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
          - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
          - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ) * L ^ 3) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun u u' =>
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
          - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
          - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ) * L ^ 3) c2 (continuous_const.sub continuous_id)
  have hpull : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ)) * L ^ 3
      = ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ) * L ^ 3 := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ => (intervalIntegral.integral_mul_const _ _).symm
  rw [hpull, ← intervalIntegral.integral_sub (hG1.intervalIntegrable 0 1) (hG2.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * t₁.K0 * t₂.K0 * Kc * L ^ 2)
    fun u hu => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have i1 : IntervalIntegrable (fun u' => t₁.kh.eval u * t₂.kh.eval u'
      * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
        - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
        - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L))) volume 0 (1 - u) :=
    (c1.comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 (1 - u)
  have i2 : IntervalIntegrable (fun u' => t₁.kh.eval u * t₂.kh.eval u'
      * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
        - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
        - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ) * L ^ 3) volume 0 (1 - u) :=
    (c2.comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 (1 - u)
  rw [← intervalIntegral.integral_sub i1 i2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * t₁.K0 * t₂.K0 * Kc * L ^ 2)
    fun u' hu' => ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith [hu.2])] at hu'
    have hu'I : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'.1.le, by linarith [hu.1, hu'.2]⟩
    have huuI : u + u' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1, hu'.1], by linarith [hu'.2]⟩
    rw [Real.norm_eq_abs, show t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
            - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
            - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L))
        - t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ) * L ^ 3
        = (t₁.kh.eval u * t₂.kh.eval u')
          * ((lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
              - lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ * L ^ 3)
            - (lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
              - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ * L ^ 3)
            - (lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L)
              - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ * L ^ 3)) by ring, abs_mul, abs_mul]
    have htri : |(lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
            - lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ * L ^ 3)
          - (lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ * L ^ 3)
          - (lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L)
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ * L ^ 3)|
        ≤ Kc * L ^ 2 + Kc * L ^ 2 + Kc * L ^ 2 :=
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        (hc 0 0 (u + u') (u + u') h0I h0I huuI huuI L hL)
        (hc u 0 (u + u') u' huI h0I huuI hu'I L hL)))
        (hc 0 u' u (u + u') h0I hu'I huI huuI L hL))
    calc _ ≤ (t₁.K0 * t₂.K0) * (Kc * L ^ 2 + Kc * L ^ 2 + Kc * L ^ 2) :=
          mul_le_mul (mul_le_mul (t₁.kh_bound u huI) (t₂.kh_bound u' hu'I) (abs_nonneg _) hK1)
            htri (abs_nonneg _) (mul_nonneg hK1 hK2)
      _ = 3 * t₁.K0 * t₂.K0 * Kc * L ^ 2 := by ring
  · rw [sub_zero, abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_of_le_one_right (by positivity) (by linarith [hu.1])
private lemma lpMM_T3_approx (t₁ t₂ : MarkTerm) {θ c Kc L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ α₀ β₀ σ₁ σ₂ : ℝ, α₀ ∈ Set.Icc (0 : ℝ) 1 → β₀ ∈ Set.Icc (0 : ℝ) 1 →
      σ₁ ∈ Set.Icc (0 : ℝ) 1 → σ₂ ∈ Set.Icc (0 : ℝ) 1 → ∀ L' : ℝ, 1 ≤ L' →
      |lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ (L' - c) (θ * L') - lpCore t₁.q t₂.q α₀ β₀ σ₁ σ₂ 1 θ * L' ^ 3|
        ≤ Kc * L' ^ 2) :
    |(∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u (L - c) (θ * L))
      - (∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u 1 θ) * L ^ 3|
      ≤ t₁.K0 * t₂.K0 * Kc * L ^ 2 := by
  have hK1 := t₁.K0_nonneg; have hK2 := t₂.K0_nonneg
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmap : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
    (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
  have k1 := (continuous_lpCore t₁.q t₂.q (L - c) (θ * L)).comp hmap
  have k2 := (continuous_lpCore t₁.q t₂.q 1 θ).comp hmap
  have c1 : Continuous (fun u : ℝ =>
      (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u (L - c) (θ * L)) :=
    ((continuous_id.mul t₁.kh.continuous).mul t₂.kh.continuous).mul k1
  have c2 : Continuous (fun u : ℝ =>
      (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u 1 θ * L ^ 3) :=
    (((continuous_id.mul t₁.kh.continuous).mul t₂.kh.continuous).mul k2).mul continuous_const
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := t₁.K0 * t₂.K0 * Kc * L ^ 2)
    fun u hu => ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  rw [Real.norm_eq_abs, show (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u (L - c) (θ * L)
      - (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u 1 θ * L ^ 3
      = (u * t₁.kh.eval u * t₂.kh.eval u)
        * (lpCore t₁.q t₂.q 0 0 u u (L - c) (θ * L) - lpCore t₁.q t₂.q 0 0 u u 1 θ * L ^ 3) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg huI.1]
  have hu_k : u * |t₁.kh.eval u| * |t₂.kh.eval u| ≤ t₁.K0 * t₂.K0 := by
    calc u * |t₁.kh.eval u| * |t₂.kh.eval u|
        ≤ 1 * t₁.K0 * t₂.K0 := mul_le_mul (mul_le_mul huI.2 (t₁.kh_bound u huI) (abs_nonneg _) zero_le_one)
          (t₂.kh_bound u huI) (abs_nonneg _) (by positivity)
      _ = t₁.K0 * t₂.K0 := by ring
  calc _ ≤ (t₁.K0 * t₂.K0) * (Kc * L ^ 2) :=
        mul_le_mul hu_k (hc 0 0 u u h0I h0I huI huI L hL) (abs_nonneg _) (mul_nonneg hK1 hK2)
    _ = t₁.K0 * t₂.K0 * Kc * L ^ 2 := by ring
private lemma lpMM_approx_bound (t₁ t₂ : MarkTerm) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      |lpMM t₁ t₂ (L - c) (θ * L) - lpMM t₁ t₂ 1 θ * L ^ 3| ≤ K * L ^ 2 := by
  obtain ⟨Kc, hKc, hc⟩ := lpCore_approx_bound t₁.q t₂.q hθ c
  have hK1 := t₁.K0_nonneg; have hK2 := t₂.K0_nonneg
  refine ⟨5 * t₁.K0 * t₂.K0 * Kc, by positivity, fun L hL => ?_⟩
  have hT1 := lpMM_T1_approx t₁ t₂ hL hc
  have hT2 := lpMM_T2_approx t₁ t₂ hKc hL hc
  have hT3 := lpMM_T3_approx t₁ t₂ hL hc
  unfold lpMM
  set R1 := ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
    t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' (L - c) (θ * L)
  set R2 := ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
    t₁.kh.eval u * t₂.kh.eval u'
      * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') (L - c) (θ * L)
        - lpCore t₁.q t₂.q u 0 (u + u') u' (L - c) (θ * L)
        - lpCore t₁.q t₂.q 0 u' u (u + u') (L - c) (θ * L))
  set R3 := ∫ u in (0 : ℝ)..1,
    (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u (L - c) (θ * L)
  set Q1 := ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
    t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ
  set Q2 := ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
    t₁.kh.eval u * t₂.kh.eval u'
      * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
        - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
        - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ)
  set Q3 := ∫ u in (0 : ℝ)..1,
    (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u 1 θ
  rw [show (R1 + R2 + R3) - (Q1 + Q2 + Q3) * L ^ 3
      = (R1 - Q1 * L ^ 3) + (R2 - Q2 * L ^ 3) + (R3 - Q3 * L ^ 3) by ring]
  calc |(R1 - Q1 * L ^ 3) + (R2 - Q2 * L ^ 3) + (R3 - Q3 * L ^ 3)|
      ≤ |R1 - Q1 * L ^ 3| + |R2 - Q2 * L ^ 3| + |R3 - Q3 * L ^ 3| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ t₁.K0 * t₂.K0 * Kc * L ^ 2 + 3 * t₁.K0 * t₂.K0 * Kc * L ^ 2 + t₁.K0 * t₂.K0 * Kc * L ^ 2 := by
      linarith [hT1, hT2, hT3]
    _ = 5 * t₁.K0 * t₂.K0 * Kc * L ^ 2 := by ring
theorem leadPolyMarked_approx (g : MarkedTap) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      |leadPolyMarked g (L - c) (θ * L) - -(cPMarked g θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  have hlist : ∀ {α : Type} (l : List α) (F G : α → ℝ → ℝ),
      (∀ x ∈ l, ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → |F x L - G x L| ≤ K * L ^ 2) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
        |(l.map fun x => F x L).sum - (l.map fun x => G x L).sum| ≤ K * L ^ 2 := by
    intro α l F G h
    induction l with
    | nil => exact ⟨0, le_rfl, fun L _ => by simp⟩
    | cons x xs ih =>
      obtain ⟨K1, hK1, hx⟩ := h x (by simp)
      obtain ⟨K2, hK2, hxs⟩ := ih fun y hy => h y (by simp [hy])
      refine ⟨K1 + K2, add_nonneg hK1 hK2, fun L hL => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      set S1 := (xs.map fun y => F y L).sum
      set S2 := (xs.map fun y => G y L).sum
      rw [show (F x L + S1) - (G x L + S2) = (F x L - G x L) + (S1 - S2) by ring]
      calc _ ≤ |F x L - G x L| + |S1 - S2| := abs_add_le _ _
        _ ≤ K1 * L ^ 2 + K2 * L ^ 2 := add_le_add (hx L hL) (hxs L hL)
        _ = (K1 + K2) * L ^ 2 := by ring
  obtain ⟨K_uu, hKuu, hUU⟩ := lpCore_approx_bound g.f g.f hθ c
  obtain ⟨K_mu, hKmu, hMU_s⟩ := hlist g.marks (fun t₁ L => lpMU t₁ g.f (L - c) (θ * L))
    (fun t₁ L => lpMU t₁ g.f 1 θ * L ^ 3) fun t₁ _ => lpMU_approx_bound t₁ g.f hθ c
  obtain ⟨K_um, hKum, hUM_s⟩ := hlist g.marks (fun t₂ L => lpUM g.f t₂ (L - c) (θ * L))
    (fun t₂ L => lpUM g.f t₂ 1 θ * L ^ 3) fun t₂ _ => lpUM_approx_bound g.f t₂ hθ c
  obtain ⟨K_mm, hKmm, hMM_s⟩ := hlist g.marks
    (fun t₁ L => (g.marks.map fun t₂ => lpMM t₁ t₂ (L - c) (θ * L)).sum)
    (fun t₁ L => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ * L ^ 3).sum)
    fun t₁ _ => hlist g.marks (fun t₂ L => lpMM t₁ t₂ (L - c) (θ * L))
      (fun t₂ L => lpMM t₁ t₂ 1 θ * L ^ 3) fun t₂ _ => lpMM_approx_bound t₁ t₂ hθ c
  have hmul_list : ∀ {α : Type} (l : List α) (f : α → ℝ) (s : ℝ),
      (l.map fun x => f x * s).sum = (l.map f).sum * s := by
    intro α l f s; induction l with
    | nil => simp
    | cons x xs ih => simp [add_mul, ih]
  refine ⟨K_uu + K_mu + K_um + K_mm, by positivity, fun L hL => ?_⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := hUU 0 0 0 0 h0I h0I h0I h0I L hL
  have h2 := hMU_s L hL
  have h3 := hUM_s L hL
  have h4 := hMM_s L hL
  have hdiag : -(cPMarked g θ) / 2 * L ^ 3
      = lpCore g.f g.f 0 0 0 0 1 θ * L ^ 3
        + (g.marks.map fun t₁ => lpMU t₁ g.f 1 θ * L ^ 3).sum
        + (g.marks.map fun t₂ => lpUM g.f t₂ 1 θ * L ^ 3).sum
        + (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ * L ^ 3).sum).sum := by
    unfold cPMarked leadPolyMarked
    rw [hmul_list, hmul_list]
    have h4' : (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ * L ^ 3).sum).sum
        = (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ).sum).sum * L ^ 3 := by
      rw [← hmul_list]; congr 1; exact List.map_congr_left fun t₁ _ => hmul_list _ _ _
    rw [h4']; ring
  rw [hdiag]
  unfold leadPolyMarked
  set A1 := lpCore g.f g.f 0 0 0 0 (L - c) (θ * L)
  set A2 := (g.marks.map fun t₁ => lpMU t₁ g.f (L - c) (θ * L)).sum
  set A3 := (g.marks.map fun t₂ => lpUM g.f t₂ (L - c) (θ * L)).sum
  set A4 := (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ (L - c) (θ * L)).sum).sum
  set B1 := lpCore g.f g.f 0 0 0 0 1 θ * L ^ 3
  set B2 := (g.marks.map fun t₁ => lpMU t₁ g.f 1 θ * L ^ 3).sum
  set B3 := (g.marks.map fun t₂ => lpUM g.f t₂ 1 θ * L ^ 3).sum
  set B4 := (g.marks.map fun t₁ => (g.marks.map fun t₂ => lpMM t₁ t₂ 1 θ * L ^ 3).sum).sum
  rw [show (A1 + A2 + A3 + A4) - (B1 + B2 + B3 + B4)
      = (A1 - B1) + (A2 - B2) + (A3 - B3) + (A4 - B4) by ring]
  have htri : |(A1 - B1) + (A2 - B2) + (A3 - B3) + (A4 - B4)|
      ≤ |A1 - B1| + |A2 - B2| + |A3 - B3| + |A4 - B4| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ K_uu * L ^ 2 + K_mu * L ^ 2 + K_um * L ^ 2 + K_mm * L ^ 2 := by
        linarith [htri, h1, h2, h3, h4]
    _ = (K_uu + K_mu + K_um + K_mm) * L ^ 2 := by ring
end TPL
end Distinct67.MarkedGram
open Distinct67.MarkedGram
mk_def BHB.MTP.Xi := fun g ly ε => XiMarked g ly ε
mk_def BHB.MTP.leadPoly := fun g L₀ ly => leadPolyMarked g L₀ ly
mk_def BHB.cP := fun g θ => cPMarked g θ
mk_def BHB.c2 := fun g θ => c2Marked g θ
mk_theorem BHB.MTP.SS_approx :=
  fun g _ hM => SSMarked_asymp g hM
mk_theorem BHB.MTP.DDc_Glead :=
  fun g _ _ hly hρ _ hε => TPL.DDc_Glead_marked g hly hρ hε
mk_theorem BHB.MTP.sqInt_exp_Xi :=
  fun g _ hr _ hly L₀ => TPL.sqInt_exp_Xi_marked g hr hly L₀
mk_theorem BHB.MTP.leadPoly_diag :=
  fun g _ _ hθ hL => TPL.leadPolyMarked_diag g hθ hL
mk_theorem BHB.MTP.leadPoly_approx :=
  fun g _ hθ c => TPL.leadPolyMarked_approx g hθ c
mk_theorem BHB.cM_add_cP :=
  fun _ _ _ => rfl
#mk_transport BHB.MainP_asymp
#mk_transport BHB.m2_of_parts
end
end Src_MarkedMainTPLead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

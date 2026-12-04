import ArtinPrimitiveRoots.Spec.EnergyPart07

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
def energyAux_t2_actionCoordAt (g : SL(2,ℂ)) (q : ℂ × ℝ) : ℂ × ℝ :=
  let x := q.1
  let y := q.2
  let d := Complex.normSq (g 1 0 * x + g 1 1) + Complex.normSq (g 1 0) * y ^ 2
  (((g 0 0 * x + g 0 1) * star (g 1 0 * x + g 1 1) +
      g 0 0 * star (g 1 0) * (y : ℂ) ^ 2) / (d : ℂ), y / d)

def energyAux_t2_actionCoord (γ : SL(2,𝓞 F)) (p : Coord F) : Coord F :=
  fun w => energyAux_t2_actionCoordAt (toInf F (toSLF F γ) w) (p w)

theorem energyAux_t2_action_coords (γ : SL(2,𝓞 F)) (p : Coord F) (hp : p ∈ posSet F) :
    coordsX F (γ • ptX F p) = energyAux_t2_actionCoord γ p := by
  funext w
  have hy : 0 < (p w).2 := hp w
  change (horiz ((toInf F (toSLF F γ) w) • pt (p w).1 (p w).2),
      height ((toInf F (toSLF F γ) w) • pt (p w).1 (p w).2)) = _
  rw [energyAux_t2_horiz_action_pt F (toInf F (toSLF F γ) w) (p w).1 (p w).2 hy,
    (G1_h3_basics (F := F)).2.2.1 (toInf F (toSLF F γ) w) (p w).1 (p w).2 hy]
  rfl

theorem energyAux_t2_contDiff_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q => Complex.normSq (f q)) := by
  rw [show (fun q => Complex.normSq (f q)) =
      fun q => (Complex.reCLM (f q)) ^ 2 + (Complex.imCLM (f q)) ^ 2 by
    funext q
    rw [Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring]
  exact (Complex.reCLM.contDiff.comp hf).pow 2 |>.add
    ((Complex.imCLM.contDiff.comp hf).pow 2)

theorem energyAux_t2_actionCoordAt_contDiff (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,ℂ)) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => energyAux_t2_actionCoordAt g q) {q | 0 < q.2} := by
  have hden (q : ℂ × ℝ) (hq : 0 < q.2) :
      Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2 ≠ 0 :=
    (energyAux_t2_action_den_pos F g q.1 q.2 hq).ne'
  let a : ℂ × ℝ → ℂ := fun q => g 1 0 * q.1 + g 1 1
  let b : ℂ × ℝ → ℂ := fun q => g 0 0 * q.1 + g 0 1
  let d : ℂ × ℝ → ℝ := fun q => Complex.normSq (a q) + Complex.normSq (g 1 0) * q.2 ^ 2
  let n : ℂ × ℝ → ℂ := fun q => b q * star (a q) +
    g 0 0 * star (g 1 0) * (q.2 : ℂ) ^ 2
  have ha : ContDiff ℝ ∞ a := by fun_prop
  have hb : ContDiff ℝ ∞ b := by fun_prop
  have hstarA : ContDiff ℝ ∞ (fun q => star (a q)) := by
    change ContDiff ℝ ∞ (Complex.conjCLE ∘ a)
    exact Complex.conjCLE.contDiff.comp ha
  have hnormA : ContDiff ℝ ∞ (fun q => Complex.normSq (a q)) :=
    energyAux_t2_contDiff_normSq ha
  have hnormC : ContDiff ℝ ∞ (fun _ : ℂ × ℝ => Complex.normSq (g 1 0)) := contDiff_const
  have hq2 : ContDiff ℝ ∞ (fun q : ℂ × ℝ => q.2 ^ 2) := by fun_prop
  have hd : ContDiff ℝ ∞ d := by
    dsimp [d]
    exact hnormA.add (hnormC.mul hq2)
  have hq : ContDiff ℝ ∞ (fun q : ℂ × ℝ => q.2) := by fun_prop
  have hqC : ContDiff ℝ ∞ (fun q : ℂ × ℝ => (q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hq
  have hqC2 : ContDiff ℝ ∞ (fun q : ℂ × ℝ => (q.2 : ℂ) ^ 2) := hqC.pow 2
  have hconst : ContDiff ℝ ∞ (fun _ : ℂ × ℝ => g 0 0 * star (g 1 0)) := contDiff_const
  have hn : ContDiff ℝ ∞ n := by
    dsimp [n]
    exact (hb.mul hstarA).add (hconst.mul hqC2)
  have hdc : ContDiff ℝ ∞ (fun q => (d q : ℂ)) := Complex.ofRealCLM.contDiff.comp hd
  have hdcInv : ContDiffOn ℝ ∞ (fun q => ((d q : ℂ)⁻¹)) {q | 0 < q.2} :=
    ContDiffOn.inv hdc.contDiffOn (by
      intro q hq
      have hqden : d q ≠ 0 := by simpa [d, a] using hden q hq
      exact_mod_cast hqden)
  have hfirst : ContDiffOn ℝ ∞ (fun q => n q / (d q : ℂ)) {q | 0 < q.2} := by
    simpa only [div_eq_mul_inv] using hn.contDiffOn.mul hdcInv
  have hsecond : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => q.2 / d q) {q | 0 < q.2} := by
    exact ContDiffOn.div (s := {q : ℂ × ℝ | 0 < q.2})
      (f := fun q : ℂ × ℝ => q.2) (g := d) hq.contDiffOn hd.contDiffOn (by
        intro q hq
        simpa [d, a] using hden q hq)
  simpa [energyAux_t2_actionCoordAt, d, n, a, b] using hfirst.prodMk hsecond

theorem energyAux_t2_actionCoord_contDiff (γ : SL(2,𝓞 F)) :
    ContDiffOn ℝ ∞ (energyAux_t2_actionCoord γ) (posSet F) := by
  classical
  rw [contDiffOn_pi]
  intro w
  have hAt := energyAux_t2_actionCoordAt_contDiff F (toInf F (toSLF F γ) w)
  exact hAt.comp (by fun_prop) (by intro p hp; exact hp w)

theorem energyAux_t2_actionCoord_mem_pos (γ : SL(2,𝓞 F)) (p : Coord F)
    (hp : p ∈ posSet F) : energyAux_t2_actionCoord γ p ∈ posSet F := by
  intro w
  change 0 < (energyAux_t2_actionCoordAt (toInf F (toSLF F γ) w) (p w)).2
  simpa [energyAux_t2_actionCoordAt] using div_pos (hp w)
    (energyAux_t2_action_den_pos F (toInf F (toSLF F γ) w) (p w).1 (p w).2 (hp w))

theorem energyAux_t2_translate_smooth (Γ : Subgroup SL(2,𝓞 F)) (γ : Γ)
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ) :
    IsSmoothRealX F (fun z => ψ ((γ : SL(2,𝓞 F)) • z)) := by
  unfold IsSmoothRealX at hψ ⊢
  have hcomp := hψ.comp (energyAux_t2_actionCoord_contDiff (γ : SL(2,𝓞 F)))
    (fun p hp => energyAux_t2_actionCoord_mem_pos (γ : SL(2,𝓞 F)) p hp)
  rcases G1_h3_basics (F := F) with ⟨_, _, _, _, _, _, _, hptcoords, _, _, _, _⟩
  apply hcomp.congr
  intro p hp
  have hcoords := energyAux_t2_action_coords (γ : SL(2,𝓞 F)) p hp
  have hpt : ptX F (energyAux_t2_actionCoord (γ : SL(2,𝓞 F)) p) =
      (γ : SL(2,𝓞 F)) • ptX F p := by
    calc
      ptX F (energyAux_t2_actionCoord (γ : SL(2,𝓞 F)) p) =
          ptX F (coordsX F ((γ : SL(2,𝓞 F)) • ptX F p)) := by rw [← hcoords]
      _ = (γ : SL(2,𝓞 F)) • ptX F p := hptcoords _
  change ψ ((γ : SL(2,𝓞 F)) • ptX F p) =
    ψ (ptX F (energyAux_t2_actionCoord (γ : SL(2,𝓞 F)) p))
  rw [hpt]

theorem energyAux_t2_translate_locally_finite (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (ψ : X F → ℝ) (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ))) :
    ∀ z, ∃ U : Set (X F), IsOpen U ∧ z ∈ U ∧
      {γ : Γ | ∃ x ∈ U, ψ ((γ : SL(2,𝓞 F)) • x) ≠ 0}.Finite := by
  classical
  rcases hψcompact with ⟨K, hK, hSupport⟩
  let d : SiegelData F Γ := Classical.choice (energyAux_t1_siegelData_nonempty (F := F) Γ)
  have hproper := (R9_proper Γ d).1
  intro z
  rcases energyAux_t2_compact_neighborhood (F := F) z with ⟨U, V, hUopen, hzU, hV, hUV⟩
  have hSL : {g : SL(2,𝓞 F) | ∃ x ∈ V, g • x ∈ K}.Finite := hproper V K hV hK
  have hfinite : ({γ : Γ | ∃ x ∈ V, (γ : SL(2,𝓞 F)) • x ∈ K} : Set Γ).Finite := by
    let e : Γ ↪ SL(2,𝓞 F) := ⟨Subtype.val, Subtype.val_injective⟩
    simpa [e] using hSL.preimage_embedding e
  refine ⟨U, hUopen, hzU, hfinite.subset ?_⟩
  intro γ hγ
  rcases hγ with ⟨x, hxU, hψne⟩
  refine ⟨x, hUV hxU, hSupport ?_⟩
  change (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ) ≠ 0
  exact_mod_cast hψne


end ArtinPrimitiveRoots.A1.Spec

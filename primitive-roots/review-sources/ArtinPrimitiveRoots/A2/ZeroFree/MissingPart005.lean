import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart004

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

theorem zeroFreeAux_rows_far_z_shift (hEuler : EulerHypotheses R η) (ε : ℝ) (hε : 0 < ε)
    (Z : ℝ) (hZ : 2 ≤ Z) (rows : Finset U.U) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    vertical 2 (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) =
      vertical 350000 (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) := by
  let strip : Set ℂ := {z | 2 ≤ z.re ∧ z.re ≤ 350000}
  let G : ℂ → ℂ := fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z
  let trans : ℂ → ℂ := fun z => z - ξ.im * Complex.I
  let Fcont : ℂ → ℂ := fun z => G (trans z)
  obtain ⟨A0, C0, _, hA0, hC0, _, _, hcontrol⟩ :=
    zeroFreeAux_rows_far_kernel_control R sd W η U HA HC hEuler ε hε
  let Cshift : ℝ := C0 * Z ^ Estar 4 4 350000 *
    ∑ u ∈ rows, (U.q u) ^ ε
  have hGdiff : DifferentiableOn ℂ G strip := by
    change DifferentiableOn ℂ
      (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) strip
    apply DifferentiableOn.fun_sum
    intro u hu
    exact zeroFreeAux_rows_rowKernel_differentiableOn_z R sd W η U HA HC hEuler Z
      (by positivity) u ξ w hξ hw
  have hTransDiff : Differentiable ℂ trans := by fun_prop
  have hTransOn : DifferentiableOn ℂ trans strip := hTransDiff.differentiableOn
  have hMaps : MapsTo trans strip strip := by
    intro z hz
    constructor
    · have hreal : (trans z).re = z.re := by simp [trans]
      rw [hreal]
      exact hz.1
    · have hreal : (trans z).re = z.re := by simp [trans]
      rw [hreal]
      exact hz.2
  have hFdiff : DifferentiableOn ℂ Fcont strip := by
    have h := hGdiff.comp hTransOn hMaps
    simpa only [Fcont, Function.comp_def] using h
  have hFbound : ∀ x ∈ Set.Icc (2 : ℝ) 350000, ∀ y : ℝ,
      ‖Fcont ((x : ℂ) + y * Complex.I)‖ ≤ Cshift * Real.exp (-y ^ 2) := by
    intro x hx y
    have hxlo : 2 ≤ x := hx.1
    have hxhi : x ≤ 350000 := hx.2
    let z : ℂ := (x : ℂ) + (y - ξ.im) * Complex.I
    have htrans : trans ((x : ℂ) + y * Complex.I) = z := by
      dsimp [trans, z]
      apply Complex.ext
      · simp
      · simp
    have hzre : z.re = x := by simp [z]
    have hzim : z.im = y - ξ.im := by simp [z]
    have hZexp : Estar ξ.re w.re z.re ≤ Estar 4 4 350000 := by
      rw [hξ, hw, hzre]
      norm_num [Estar, a, b, h0]
      nlinarith [hxhi]
    have hZrpow : Z ^ Estar ξ.re w.re z.re ≤ Z ^ Estar 4 4 350000 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hZexp
    have hpolyZ : (1 + |z.im|) ^ (-A0) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [abs_nonneg z.im]) (by linarith [hA0])
    have hpolyW : (1 + |w.im|) ^ (-A0) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [abs_nonneg w.im]) (by linarith [hA0])
    have hgauss : Real.exp (-((ξ.im + z.im) ^ 2)) = Real.exp (-y ^ 2) := by
      rw [hzim]
      congr 1
      ring
    have hkernel' (u : U.U) (hu : u ∈ rows) :
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) := by
      have hqpow : (U.q u) ^ (-z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (U.q_ge_one u) (by linarith [hxlo])
      have hqpowNon : 0 ≤ (U.q u) ^ (-z.re) :=
        Real.rpow_nonneg (le_of_lt (U.q_pos u)) _
      have hkernel := hcontrol Z hZ u ξ w z hξ hw (by rw [hzre]; exact hxlo)
        (by rw [hzre]; exact hxhi)
      rw [hgauss] at hkernel
      have hqεpos : 0 < (U.q u) ^ ε := Real.rpow_pos_of_pos (U.q_pos u) ε
      have hZfarpos : 0 < Z ^ Estar 4 4 350000 :=
        Real.rpow_pos_of_pos (by linarith : 0 < Z) _
      have hA : 0 ≤ C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε *
          Real.exp (-y ^ 2) * (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
        positivity
      have hB : 0 ≤ C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε *
          Real.exp (-y ^ 2) * (1 + |w.im|) ^ (-A0) := by positivity
      have hC : 0 ≤ C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) := by
        positivity
      have hD : 0 ≤ C0 * (U.q u) ^ (-z.re) * (U.q u) ^ ε *
          Real.exp (-y ^ 2) * (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
        positivity
      calc
        _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
            (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := hkernel
        _ = (C0 * (U.q u) ^ (-z.re) * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) *
              Z ^ Estar ξ.re w.re z.re := by ring
        _ ≤ (C0 * (U.q u) ^ (-z.re) * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) *
              Z ^ Estar 4 4 350000 :=
                mul_le_mul_of_nonneg_left hZrpow hD
        _ = (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) * (U.q u) ^ (-z.re) := by ring
        _ ≤ (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) * 1 :=
                mul_le_mul_of_nonneg_left hqpow hA
        _ = (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) := by rw [mul_one]
        _ = (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |w.im|) ^ (-A0)) * (1 + |z.im|) ^ (-A0) := by ring
        _ ≤ (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |w.im|) ^ (-A0)) * 1 := mul_le_mul_of_nonneg_left hpolyZ hB
        _ = C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) *
              (1 + |w.im|) ^ (-A0) := by rw [mul_one]
        _ = (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2)) *
              (1 + |w.im|) ^ (-A0) := by ring
        _ ≤ (C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left hpolyW hC
        _ = C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) := by rw [mul_one]
    have hsumNorm := norm_sum_le rows
      (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hsumBound : ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
        ∑ u ∈ rows, C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2) :=
      Finset.sum_le_sum fun u hu => hkernel' u hu
    have hsumEq :
        (∑ u ∈ rows, C0 * Z ^ Estar 4 4 350000 * (U.q u) ^ ε * Real.exp (-y ^ 2)) =
          Cshift * Real.exp (-y ^ 2) := by
      dsimp [Cshift]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    change ‖G (trans ((x : ℂ) + y * Complex.I))‖ ≤ _
    rw [htrans]
    calc
      ‖G z‖ ≤ ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
        simpa [G] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
  have hcontour := OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound
    Fcont (a := 2) (b := 350000) (C := Cshift) (by norm_num) hFdiff hFbound
  have htranslate (σ : ℝ) :
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
    have hcomp : (∫ t : ℝ, G ((σ : ℂ) + (t - ξ.im) * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) (-ξ.im)).integral_comp
        (Homeomorph.addLeft (-ξ.im)).measurableEmbedding
        (fun t : ℝ => G ((σ : ℂ) + t * Complex.I))
      simpa [Function.comp_def, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have harg (t : ℝ) :
        ((σ : ℂ) + t * Complex.I) - ξ.im * Complex.I =
          (σ : ℂ) + (t - ξ.im) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
    calc
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
          ∫ t : ℝ, G ((σ : ℂ) + (t - ξ.im) * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        change G (((σ : ℂ) + t * Complex.I) - ξ.im * Complex.I) =
          G ((σ : ℂ) + (t - ξ.im) * Complex.I)
        rw [harg]
      _ = ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := hcomp
  have hshiftV : vertical 2 Fcont = vertical 350000 Fcont := by
    unfold vertical
    rw [hcontour]
  calc
    vertical 2 G = vertical 2 Fcont := by
      unfold vertical
      rw [← htranslate 2]
    _ = vertical 350000 Fcont := hshiftV
    _ = vertical 350000 G := by
      unfold vertical
      rw [htranslate 350000]

theorem zeroFreeAux_rows_vertical_congr (σ : ℝ) (f g : ℂ → ℂ)
    (h : ∀ t : ℝ, f (σ + t * Complex.I) = g (σ + t * Complex.I)) :
    vertical σ f = vertical σ g := by
  unfold vertical
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  exact h t


end ZeroFree

end ArtinPrimitiveRoots.A2

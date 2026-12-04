import ArtinPrimitiveRoots.A2.Reflection.MissingPart001

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

/-- The split Gauss characters consumed by the legacy `prop_reflection` route. The same angular
field supplies admissibility for `ReflectionCharacters`; corrected by `sol-gate-a2b` (04:51-65,
05:194-246). -/
structure GaussSplit (η : HeckeChar F) where
  Λ : HeckeChar F
  G : HeckeChar F
  eta_finite : IsOfFinOrder η
  eta_exterior : ∀ v, v ∉ S.Sf → η.UnramifiedAt v
  lambda_unitary : ∀ x, ‖((Λ x : ℂˣ) : ℂ)‖ = 1
  lambda_angular : HeckeChar.HasAngularType D Λ
  G_finite : IsOfFinOrder G
  vartheta_eq : ϑ = vartheta Λ G η
  gauss : ∀ v, v ∉ S.Sf → Λ.UnramifiedAt v ∧ G.UnramifiedAt v ∧
    ∀ p : Fˣ, S.IsGen (p : F) v.asIdeal → Bd.Allowed p →
      gamma D S A 1 v.asIdeal p * gamma D S A 2 v.asIdeal p =
        -(Λ.primeValue v * G.primeValue v)

/-- Package the exact Gauss-character hypotheses used by `reflectionSetup_exists` into the
split input consumed by `prop:probe-low` (04:51–65; 05:194–246). -/
def gaussSplit_of_data (η Λ G : HeckeChar F)
    (hη : IsOfFinOrder η) (heta : ∀ v, v ∉ S.Sf → η.UnramifiedAt v)
    (hΛunit : ∀ x, ‖((Λ x : ℂˣ) : ℂ)‖ = 1)
    (hΛangular : HeckeChar.HasAngularType D Λ) (hG : IsOfFinOrder G)
    (hGauss : ∀ v, v ∉ S.Sf → Λ.UnramifiedAt v ∧ G.UnramifiedAt v ∧
      ∀ p : Fˣ, S.IsGen (p : F) v.asIdeal → Bd.Allowed p →
        gamma D S A 1 v.asIdeal p * gamma D S A 2 v.asIdeal p =
          -(Λ.primeValue v * G.primeValue v)) :
    GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A)
      (ϑ := vartheta Λ G η) η := by
  exact ⟨Λ, G, hη, heta, hΛunit, hΛangular, hG, rfl, hGauss⟩

def primeGen (v : FinPlace F) : Fˣ :=
  if hv : v ∉ S.Sf then bc.gen (R.exterior.prime v hv) else 1

def rowClass (r : ReflectionRow S) : UnitSix S := unitSixClass S (R.chars.rowEps r)
def Lvalue (u : UnitSix S) (y : S.FSˣ) : ℂ := ((R.chars.L u).L y : ℂ)
def bCut (y : S.FSˣ) : ℂ := if cls y ∈ Bd.B then 1 else 0

def omegaAt (l : ℝ) : Set S.FS :=
  {y | ∃ x ∈ R.sheets.omega, y = (R.sheets.ellU l : S.FS) * x}

def omegaInt (l : ℝ) (f : S.FSˣ → ℂ) : ℂ :=
  ∫ y in omegaAt R l, onUnits f y ∂(R.sheets.sheet l)

def sheetIntegral (l : ℝ) (f : S.FSˣ → ℂ) : ℂ :=
  ∫ y, onUnits f y ∂(R.sheets.sheet l)

/-- def:rf-digit-sums, 04:99–132. Digits range over every residue, including zero. -/
abbrev Digits (r : ReflectionRow S) :=
  (v : {v : FinPlace F // v ∈ R.exterior.support r.ideal}) → 𝓞 F ⧸ v.1.asIdeal

def digitExponent (r : ReflectionRow S) (v : FinPlace F) : Fin 6 :=
  ⟨idealExp v r.ideal.1 % 6, Nat.mod_lt _ (by norm_num)⟩

def digitAlpha (r : ReflectionRow S) (d : Digits R r) : ℂ :=
  ∏ v : {v : FinPlace F // v ∈ R.exterior.support r.ideal},
    maskAlpha D A v.1 (primeGen R v.1) (digitExponent r v.1) (d v)

def digitPoint (r : ReflectionRow S) (y : S.FSˣ) (d : Digits R r) : R.C.G :=
  R.C.aS y * ((R.exterior.support r.ideal).attach.toList.map (fun v =>
    R.C.n v.1 (Multiplicative.ofAdd (algebraMap F _
      (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))))).prod

/-- `minus = true` uses the rational Weyl lift, before the digit point. -/
def digitSum (r : ReflectionRow S) (minus constant : Bool) (y : S.FSˣ) : ℂ :=
  ∑ᶠ d : Digits R r, digitAlpha R r d *
    (if constant then R.T.θN else R.T.θ) (R.chars.L (rowClass R r))
      ((if minus then R.C.rat weylGL else 1) * digitPoint R r y d)

def thetaAverage (r : ReflectionRow S) (l : ℝ) : ℂ :=
  omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R (rowClass R r) y)⁻¹ * digitSum R r false false y)

theorem reflectionAux_rf_gamma_residue_six (D : FieldData F) (γ : Gamma S)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    ∃ a : 𝓞 F ⧸ v.asIdeal, a ≠ 0 ∧
      residue v ((γ.1 : Fˣ) : F) = a ^ 6 := by
  classical
  letI := bridgeResidueField v
  obtain ⟨ε, hε⟩ : ∃ ε : S.US, (γ.1 : S.US) = ε ^ 6 := by
    have hmem : (γ.1 : S.US) ∈ (sixthPowerOnUS S).range := γ.2
    rcases MonoidHom.mem_range.mp hmem with ⟨ε, hε⟩
    change ε ^ 6 = γ.1 at hε
    exact ⟨ε, hε.symm⟩
  have hεval : HeightOneSpectrum.valuation F v ((ε : Fˣ) : F) = 1 :=
    Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) ε hv
  have hglobal : ((γ.1 : S.US) : Fˣ) = (ε : Fˣ) ^ 6 :=
    congrArg (fun z : S.US => (z : Fˣ)) hε
  have hglobalF : ((γ.1 : Fˣ) : F) = ((ε : Fˣ) : F) ^ 6 :=
    congrArg (fun z : Fˣ => (z : F)) hglobal
  have hresPow (n : ℕ) :
      residue v (((ε : Fˣ) : F) ^ n) = residue v ((ε : Fˣ) : F) ^ n := by
    induction n with
    | zero =>
        have h := (a2_bridge_SYMBOL D S).residue_algebraMap v (1 : 𝓞 F)
        simpa using h
    | succ n ih =>
        have hvaln : HeightOneSpectrum.valuation F v
            (((ε : Fˣ) : F) ^ n) ≤ 1 := by
          rw [map_pow, hεval]
          simp
        rw [pow_succ, (a2_bridge_SYMBOL D S).residue_mul v
          (((ε : Fˣ) : F) ^ n) ((ε : Fˣ) : F) hvaln hεval.le, ih, pow_succ]
  have hεres : residue v ((ε : Fˣ) : F) ≠ 0 := by
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v ((ε : Fˣ) : F)
      hεval.le).mpr hεval
  refine ⟨residue v ((ε : Fˣ) : F), hεres, ?_⟩
  calc
    residue v ((γ.1 : Fˣ) : F) =
        residue v (((ε : Fˣ) : F) ^ 6) := by rw [hglobalF]
    _ = residue v ((ε : Fˣ) : F) ^ 6 := hresPow 6

theorem reflectionAux_rf_gamma_chi_one (D : FieldData F) (γ : Gamma S)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    chi D v ((γ.1 : Fˣ) : F) = 1 := by
  classical
  letI := bridgeResidueField v
  obtain ⟨a, ha, hγres⟩ := reflectionAux_rf_gamma_residue_six D γ v hv
  let z : F := algebraMap (𝓞 F) F a.out
  have hzres : residue v z = a := by
    simpa [z] using (a2_bridge_SYMBOL D S).residue_algebraMap v a.out
  have hzpow : residue v (z ^ 6) = a ^ 6 := by
    dsimp [z]
    rw [← map_pow, (a2_bridge_SYMBOL D S).residue_algebraMap]
    simp
  have hresEq : residue v ((γ.1 : Fˣ) : F) = residue v (z ^ 6) := by
    rw [hγres, hzpow]
  have hvalOne : HeightOneSpectrum.valuation F v (1 : F) ≤ 1 := by simp
  have hresOne : residue v (1 : F) ≠ 0 := by
    apply ((a2_bridge_SYMBOL D S).residue_ne_zero v 1 hvalOne).2
    simp
  have hchiOneNe : chi D v 1 ≠ 0 := by
    intro hzero
    have hnorm := (a2_bridge_SYMBOL D S).chi_norm v 1 hresOne
    rw [hzero] at hnorm
    norm_num at hnorm
  have hchiMulOne := (a2_bridge_SYMBOL D S).chi_mul v hv (1 : F) 1
    hvalOne hvalOne
  have hchiOne : chi D v 1 = 1 := by
    have hcc : chi D v 1 = chi D v 1 * chi D v 1 := by simpa using hchiMulOne
    have hcancel : chi D v 1 * chi D v 1 = chi D v 1 * 1 := by
      calc
        chi D v 1 * chi D v 1 = chi D v 1 := hcc.symm
        _ = chi D v 1 * 1 := by simp
    exact mul_left_cancel₀ hchiOneNe hcancel
  have hchiPow (n : ℕ) : chi D v (z ^ n) = chi D v z ^ n := by
    induction n with
    | zero => simpa [hchiOne]
    | succ n ih =>
        have hzval : HeightOneSpectrum.valuation F v z ≤ 1 := by
          dsimp [z]
          exact v.valuation_le_one a.out
        have hznval : HeightOneSpectrum.valuation F v (z ^ n) ≤ 1 := by
          rw [← map_pow]
          exact v.valuation_le_one (a.out ^ n)
        rw [pow_succ, (a2_bridge_SYMBOL D S).chi_mul v hv (z ^ n) z hznval hzval,
          ih, pow_succ]
  have hzresNe : residue v z ≠ 0 := by simpa [hzres] using ha
  have hchiSix : chi D v z ^ 6 = 1 :=
    (a2_bridge_SYMBOL D S).chi_six v z hzresNe
  rw [(a2_bridge_SYMBOL D S).chi_congr v ((γ.1 : Fˣ) : F) (z ^ 6) hresEq,
    hchiPow 6, hchiSix]

theorem reflectionAux_rf_maskAlpha_gamma_residue_mul (D : FieldData F)
    (A : AddCharData F) (v : FinPlace F) (hv : v ∉ S.Sf) (p : Fˣ)
    (γ : Gamma S) (j : Fin 6) (x : 𝓞 F ⧸ v.asIdeal) :
    maskAlpha D A v p j (residue v ((γ.1 : Fˣ) : F) * x) =
      maskAlpha D A v p j x := by
  classical
  letI := bridgeResidueField v
  let g : F := (γ.1 : Fˣ)
  have hγval : HeightOneSpectrum.valuation F v g = 1 :=
    Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
      (γ.1 : S.US) hv
  have hγresNe : residue v g ≠ 0 := by
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v g hγval.le).mpr hγval
  have hzero : residue v g * x = 0 ↔ x = 0 := by
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hγresNe
    · rintro rfl
      simp
  by_cases hj : j = 0
  · simp [maskAlpha, hj, hzero, g]
  · by_cases hx : x = 0
    · have hy : residue v g * x = 0 := by simp [hx]
      simp [maskAlpha, hj, hx, hy, g]
    · have hy : residue v g * x ≠ 0 := by
        intro h
        exact hx ((mul_eq_zero.mp h).resolve_left hγresNe)
      let x' := residue v g * x
      have hvalx : HeightOneSpectrum.valuation F v
          (algebraMap (𝓞 F) F x.out) ≤ 1 := v.valuation_le_one x.out
      have hresx : residue v (algebraMap (𝓞 F) F x.out) = x := by
        simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v x.out
      have hresx' : residue v (algebraMap (𝓞 F) F x'.out) = x' := by
        simpa using (a2_bridge_SYMBOL D S).residue_algebraMap v x'.out
      have hresProduct : residue v (g * algebraMap (𝓞 F) F x.out) =
          residue v g * x := by
        rw [(a2_bridge_SYMBOL D S).residue_mul v g
          (algebraMap (𝓞 F) F x.out) hγval.le hvalx, hresx]
      have hresEq : residue v (algebraMap (𝓞 F) F x'.out) =
          residue v (g * algebraMap (𝓞 F) F x.out) := by
        rw [hresx', hresProduct]
      have hchi : chi D v (algebraMap (𝓞 F) F x'.out) =
          chi D v (algebraMap (𝓞 F) F x.out) := by
        calc
          chi D v (algebraMap (𝓞 F) F x'.out) =
              chi D v (g * algebraMap (𝓞 F) F x.out) :=
            (a2_bridge_SYMBOL D S).chi_congr v _ _ hresEq
          _ = chi D v g * chi D v (algebraMap (𝓞 F) F x.out) :=
            (a2_bridge_SYMBOL D S).chi_mul v hv g
              (algebraMap (𝓞 F) F x.out) hγval.le hvalx
          _ = chi D v (algebraMap (𝓞 F) F x.out) := by
            rw [reflectionAux_rf_gamma_chi_one D γ v hv]
            simp
      simp [maskAlpha, hj, hx, hy, x', g, hchi]


end Reflection

end ArtinPrimitiveRoots.A2

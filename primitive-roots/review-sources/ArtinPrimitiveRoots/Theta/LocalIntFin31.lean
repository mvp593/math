import ArtinPrimitiveRoots.Theta.LocalIntFin30

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 5000000

attribute [local instance] localResidueMaximal localResidueField

theorem localIntAux_localPiInv_mul_ball_mem_integer (x : v.adicCompletion F) (hx : x ∈ ball v 1) :
    (((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x ∈
      v.adicCompletionIntegers F := by
  have hπval : Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    have hunif : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
      dsimp [unif]
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    change Valued.v (algebraMap F (v.adicCompletion F) (unif v)) = WithZero.exp (-1 : ℤ)
    change Valued.v ((unif v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hunif
  have hπinv : Valued.v (((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hπval]
    simp
  change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  rw [map_mul, hπinv]
  calc
    WithZero.exp (1 : ℤ) * Valued.v x ≤
        WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := by gcongr
    _ = 1 := by rw [← WithZero.exp_add]; norm_num

theorem localIntAux_localPsi_mul_inv_uniformizer_eq_of_diff_ball (A : AddCharData F)
    (x y : v.adicCompletion F) (hxy : x - y ∈ ball v 1) :
    A.ψ v (-(((((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x))) =
      A.ψ v (-(((((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) * y))) := by
  let πi : v.adicCompletion F := (((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
  have hphase : A.ψ v (-(πi * (x - y))) = 1 := A.integral v _ (by
    simpa [πi] using localIntAux_localPiInv_mul_ball_mem_integer (v := v) (x - y) hxy)
  have harg : -(πi * x) = -(πi * y) + -(πi * (x - y)) := by ring
  rw [harg, (A.ψ v).map_add_eq_mul, hphase]
  simp [πi]

theorem localIntAux_completionResidueCenter_val_one (r : 𝓞 F ⧸ v.asIdeal) (hr : r ≠ 0) :
    Valued.v (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) = 1 := by
  let a : 𝓞 F := r.out
  have ha : a ∉ v.asIdeal := by
    intro hmem
    apply hr
    have hzero : Ideal.Quotient.mk v.asIdeal a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [a] using hzero
  have hmk : Ideal.Quotient.mk v.asIdeal a = r := by
    simpa [a] using Ideal.Quotient.mk_out r
  have hresne : residue v (a : F) ≠ 0 := by
    rw [localIntAux_localResidue_algebraMap (v := v) a, hmk]
    exact hr
  have hvalle : HeightOneSpectrum.valuation F v (a : F) ≤ 1 := by
    exact v.valuation_le_one a
  have hval := (localIntAux_localResidue_ne_zero_local (v := v) (a : F) hvalle).mp hresne
  change Valued.v ((r.out : 𝓞 F) : v.adicCompletion F) = 1
  rw [v.valuedAdicCompletion_eq_valuation']
  exact hval

theorem localIntAux_completionResidueFiber_val_one (r : 𝓞 F ⧸ v.asIdeal) (hr : r ≠ 0)
    (x : v.adicCompletion F) (hx : x ∈ localIntAux_completionResidueFiber (v := v) r) :
    Valued.v x = 1 := by
  have hx' := hx
  rw [localIntAux_completionResidueFiber_eq (v := v) r] at hx'
  rcases hx' with ⟨hxO, hxdiff⟩
  have hxOval : Valued.v x ≤ 1 := by
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hxO
  have hsmall : Valued.v (x - (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)) <
      Valued.v (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) := by
    have hball : Valued.v (x - (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)) ≤
        WithZero.exp (-1 : ℤ) := hxdiff
    have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    rw [localIntAux_completionResidueCenter_val_one (v := v) r hr]
    exact lt_of_le_of_lt hball hlt
  have heq := (Valued.v : Valuation (v.adicCompletion F)
    (WithZero (Multiplicative ℤ))).map_eq_of_sub_lt hsmall
  simpa [localIntAux_completionResidueCenter_val_one (v := v) r hr] using heq

noncomputable def localIntAux_localTerminalScalar (D : FieldData F) (A : AddCharData F)
    (l : ℕ) (x : v.adicCompletion F) : ℂ :=
  if hx : x ∈ localIntAux_localUnitShell v then
    localIntAux_localChiPowerField D (-2 * (l : ℤ)) x *
      A.ψ v (-((((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x))
  else 0

noncomputable def localIntAux_localShellScale (e l : ℕ) : (v.adicCompletion F)ˣ :=
  unifLoc v ^ ((e : ℤ) - (l : ℤ))

noncomputable def localIntAux_localShellScalar (D : FieldData F) (A : AddCharData F)
    (e l : ℕ) (x : v.adicCompletion F) : ℂ :=
  if hx : x ∈ localIntAux_localUnitShell v then
    localIntAux_localChiPowerField D (-2 * (l : ℤ)) x *
      A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) * x))
  else 0

noncomputable def localIntAux_localShellScalarOnUnit (D : FieldData F) (A : AddCharData F)
    (e l : ℕ) (x : localIntAux_localUnitShell v) : ℂ :=
  localIntAux_localUnitShell.charPower (D := D) (-2 * (l : ℤ)) x *
    A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) * (x : v.adicCompletion F)))

theorem localIntAux_localPsi_mul_eq_of_diff_integer (A : AddCharData F)
    (c x y : v.adicCompletion F) (hxy : c * (x - y) ∈ v.adicCompletionIntegers F) :
    A.ψ v (-(c * x)) = A.ψ v (-(c * y)) := by
  have hneg : -(c * (x - y)) ∈ v.adicCompletionIntegers F :=
    (v.adicCompletionIntegers F).neg_mem (c * (x - y)) hxy
  have hphase : A.ψ v (-(c * (x - y))) = 1 := A.integral v _ hneg
  have harg : -(c * x) = -(c * y) + -(c * (x - y)) := by ring
  rw [harg, (A.ψ v).map_add_eq_mul, hphase]
  simp

theorem localIntAux_localShellScale_valuation (e l : ℕ) :
    Valued.v (localIntAux_localShellScale (v := v) e l : v.adicCompletion F) =
      WithZero.exp ((l : ℤ) - (e : ℤ)) := by
  have hπval : Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    have hunif : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
      dsimp [unif]
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    change Valued.v (algebraMap F (v.adicCompletion F) (unif v)) = WithZero.exp (-1 : ℤ)
    change Valued.v ((unif v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hunif
  change Valued.v ((unifLoc v ^ ((e : ℤ) - (l : ℤ)) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπval, ← WithZero.exp_zsmul]
  congr 1
  push_cast
  ring

theorem localIntAux_localShellScalarOnUnit_locallyConstant (D : FieldData F) (A : AddCharData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (e l : ℕ) :
    IsLocallyConstant (localIntAux_localShellScalarOnUnit (v := v) D A e l) := by
  apply (IsLocallyConstant.iff_eventually_eq
    (localIntAux_localShellScalarOnUnit (v := v) D A e l)).2
  intro x
  let n : ℤ := max 1 ((l : ℤ) - (e : ℤ))
  let U : Set (localIntAux_localUnitShell v) :=
    {y | (y : v.adicCompletion F) - (x : v.adicCompletion F) ∈ ball v n}
  have hballopen : IsOpen (ball v n) := by
    change IsOpen {z : v.adicCompletion F | Valued.v z ≤ WithZero.exp (-n)}
    exact v.isOpen_setOf_valued_le (K := F) (by simp)
  have hUopen : IsOpen U := by
    change IsOpen ((fun y : localIntAux_localUnitShell v =>
      (y : v.adicCompletion F) - (x : v.adicCompletion F)) ⁻¹' ball v n)
    exact hballopen.preimage (continuous_subtype_val.sub continuous_const)
  have hxU : x ∈ U := by
    change (x : v.adicCompletion F) - x ∈ ball v n
    simp [ball]
  filter_upwards [hUopen.mem_nhds hxU] with y hy
  have hN1 : 1 ≤ n := by dsimp [n]; omega
  have hNl : (l : ℤ) - (e : ℤ) ≤ n := by dsimp [n]; omega
  have hxySmall : (x : v.adicCompletion F) - (y : v.adicCompletion F) ∈ ball v n := by
    have hy' : Valued.v ((y : v.adicCompletion F) - (x : v.adicCompletion F)) ≤
        WithZero.exp (-n) := hy
    change Valued.v ((x : v.adicCompletion F) - (y : v.adicCompletion F)) ≤
      WithZero.exp (-n)
    rw [(Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).map_sub_swap]
    exact hy'
  have hxyOne : (y : v.adicCompletion F) - (x : v.adicCompletion F) ∈ ball v 1 := by
    have hy' : Valued.v ((y : v.adicCompletion F) - (x : v.adicCompletion F)) ≤
        WithZero.exp (-n) := hy
    change Valued.v ((y : v.adicCompletion F) - (x : v.adicCompletion F)) ≤
      WithZero.exp (-1 : ℤ)
    exact le_trans hy' ((WithZero.exp_le_exp).mpr (by omega))
  have hχ := localIntAux_localUnitShell_charPower_congr D hv (-2 * (l : ℤ)) x y hxyOne
  have hphaseArg :
      (localIntAux_localShellScale (v := v) e l : v.adicCompletion F) *
          ((x : v.adicCompletion F) - (y : v.adicCompletion F)) ∈
        v.adicCompletionIntegers F := by
    have hval := localIntAux_localShellScale_valuation (v := v) e l
    change Valued.v ((y : v.adicCompletion F) - (x : v.adicCompletion F)) ≤
        WithZero.exp (-n) at hy
    have hsmall : Valued.v ((x : v.adicCompletion F) - (y : v.adicCompletion F)) ≤
        WithZero.exp (-n) := by
      rw [(Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).map_sub_swap]
      exact hy
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [map_mul, hval]
    calc
      WithZero.exp ((l : ℤ) - (e : ℤ)) *
          Valued.v ((x : v.adicCompletion F) - (y : v.adicCompletion F)) ≤
        WithZero.exp ((l : ℤ) - (e : ℤ)) * WithZero.exp (-n) := by gcongr
      _ = WithZero.exp ((l : ℤ) - (e : ℤ) + (-n)) := by rw [← WithZero.exp_add]
      _ ≤ 1 := by
        rw [← WithZero.exp_zero]
        exact (WithZero.exp_le_exp).mpr (by omega)
  have hphase := localIntAux_localPsi_mul_eq_of_diff_integer (v := v) A
    (localIntAux_localShellScale (v := v) e l : v.adicCompletion F)
    (x : v.adicCompletion F) (y : v.adicCompletion F) hphaseArg
  dsimp [localIntAux_localShellScalarOnUnit, localIntAux_localUnitShell.charPower]
  rw [hχ, hphase]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

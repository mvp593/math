import ArtinPrimitiveRoots.Theta.LocalIntFin27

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

noncomputable def localIntAux_localAddChar (A : AddCharData F) :
    AddChar (𝓞 F ⧸ v.asIdeal) ℂ := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  let ψfun : R → ℂ := fun x =>
    A.ψ v (algebraMap F (v.adicCompletion F) ((x.out : F) / unif v))
  have hzero : ψfun 0 = 1 := by
    have hmem : (0 : R).out ∈ v.asIdeal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp
    simpa [ψfun] using localIntAux_localPsi_phaseCongr (A := A) (v := v) (0 : R).out 0
      (by simpa using hmem) |>.trans (by simp)
  have hrepAdd (x y : R) : (x + y).out - (x.out + y.out) ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, Ideal.Quotient.mk_out]
    simp [map_add]
  have hψadd (x y : R) : ψfun (x + y) = ψfun x * ψfun y := by
    have harg : algebraMap F (v.adicCompletion F)
        (((x.out : F) + y.out) / unif v) =
      algebraMap F (v.adicCompletion F) ((x.out : F) / unif v) +
        algebraMap F (v.adicCompletion F) (y.out / unif v) := by
      have hF : ((x.out : F) + y.out) / unif v =
          (x.out : F) / unif v + y.out / unif v := by
        field_simp [unif_ne_zero v]
      rw [hF, map_add]
    calc
      ψfun (x + y) =
          A.ψ v (algebraMap F (v.adicCompletion F) (((x + y).out : F) / unif v)) := rfl
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
          (((x.out + y.out : 𝓞 F) : F) / unif v)) :=
        localIntAux_localPsi_phaseCongr (A := A) (v := v) (x + y).out (x.out + y.out) (hrepAdd x y)
      _ = A.ψ v (algebraMap F (v.adicCompletion F) ((x.out : F) / unif v) +
            algebraMap F (v.adicCompletion F) (y.out / unif v)) := by
        rw [show ((x.out + y.out : 𝓞 F) : F) = (x.out : F) + y.out by norm_cast, harg]
      _ = ψfun x * ψfun y := (A.ψ v).map_add_eq_mul _ _
  exact { toFun := ψfun, map_zero_eq_one' := hzero, map_add_eq_mul' := hψadd }

@[simp] private theorem localAddChar_apply (A : AddCharData F) (x : 𝓞 F ⧸ v.asIdeal) :
    localIntAux_localAddChar (v := v) A x =
      A.ψ v (algebraMap F (v.adicCompletion F) ((x.out : F) / unif v)) := rfl

theorem localIntAux_localAddChar_ne_one (A : AddCharData F)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) : localIntAux_localAddChar (v := v) A ≠ 1 := by
  obtain ⟨_, hnontriv⟩ := A.unramified v hd
  obtain ⟨a, hψa⟩ := hnontriv (unif v) (localIntAux_localUniformizer_valuation (v := v))
  intro h
  have hphase : localIntAux_localAddChar (v := v) A (Ideal.Quotient.mk v.asIdeal a) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((a : F) / unif v)) := by
    rw [localAddChar_apply]
    exact localIntAux_localPsi_phaseCongr (A := A) (v := v)
      (Ideal.Quotient.mk v.asIdeal a).out a (by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, Ideal.Quotient.mk_out]
        simp)
  have hone : localIntAux_localAddChar (v := v) A (Ideal.Quotient.mk v.asIdeal a) = 1 := by
    simpa [h] using (congrArg (fun ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ => ψ
      (Ideal.Quotient.mk v.asIdeal a)) h)
  exact hψa (hphase.symm.trans hone)

noncomputable def localIntAux_completionResidueClass
    (x : v.adicCompletionIntegers F) : 𝓞 F ⧸ v.asIdeal :=
  (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) x)

noncomputable def localIntAux_completionResidueCenter
    (r : 𝓞 F ⧸ v.asIdeal) : v.adicCompletionIntegers F :=
  algebraMap (𝓞 F) (v.adicCompletionIntegers F) r.out

noncomputable def localIntAux_completionResidueClassOf
    (x : v.adicCompletion F) : 𝓞 F ⧸ v.asIdeal :=
  if hx : x ∈ v.adicCompletionIntegers F then
    localIntAux_completionResidueClass (v := v) ⟨x, hx⟩ else 0

theorem localIntAux_completionResidueClassOf_eq (x : v.adicCompletion F)
    (hx : x ∈ v.adicCompletionIntegers F) :
    localIntAux_completionResidueClassOf (v := v) x =
      localIntAux_completionResidueClass (v := v) ⟨x, hx⟩ := by
  dsimp [localIntAux_completionResidueClassOf]
  rw [dif_pos hx]

def localIntAux_completionResidueFiber (r : 𝓞 F ⧸ v.asIdeal) :
    Set (v.adicCompletion F) :=
  {x | x ∈ v.adicCompletionIntegers F ∧ localIntAux_completionResidueClassOf (v := v) x = r}

theorem localIntAux_localCompletionMaximalIdeal_iff (x : v.adicCompletionIntegers F) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      Valued.v (x : v.adicCompletion F) < 1 := by
  change x ∈ IsLocalRing.maximalIdeal
      ((Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).valuationSubring) ↔ _
  exact Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))) (a := x)

theorem localIntAux_completionResidueClass_eq_iff (x y : v.adicCompletionIntegers F) :
    localIntAux_completionResidueClass (v := v) x = localIntAux_completionResidueClass (v := v) y ↔
      (x : v.adicCompletion F) - y ∈ ball v 1 := by
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  let M := IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)
  constructor
  · intro h
    have hquot : Ideal.Quotient.mk M x = Ideal.Quotient.mk M y := by
      have heq := congrArg e h
      simpa [localIntAux_completionResidueClass, e, M] using heq
    have hmem : (x - y : v.adicCompletionIntegers F) ∈ M :=
      Ideal.Quotient.eq.mp hquot
    have hlt := (localIntAux_localCompletionMaximalIdeal_iff (v := v) (x - y)).mp hmem
    exact (localIntAux_valued_lt_one_iff_ball_one (v := v) (x - y : v.adicCompletion F)).mp hlt
  · intro h
    have hlt : Valued.v ((x : v.adicCompletion F) - y) < 1 :=
      (localIntAux_valued_lt_one_iff_ball_one (v := v) ((x : v.adicCompletion F) - y)).mpr h
    have hmem : (x - y : v.adicCompletionIntegers F) ∈ M :=
      (localIntAux_localCompletionMaximalIdeal_iff (v := v) (x - y)).mpr hlt
    have hquot : Ideal.Quotient.mk M x = Ideal.Quotient.mk M y := Ideal.Quotient.eq.mpr hmem
    have heq := congrArg e.symm hquot
    simpa [localIntAux_completionResidueClass, e, M] using heq

theorem localIntAux_completionResidueClass_center (r : 𝓞 F ⧸ v.asIdeal) :
    localIntAux_completionResidueClass (v := v) (localIntAux_completionResidueCenter (v := v) r) = r := by
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  let M := IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)
  have hmap := v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := F) r.out
  change e.symm (Ideal.Quotient.mk M (algebraMap (𝓞 F) (v.adicCompletionIntegers F) r.out)) = r
  rw [← hmap]
  simp [e]

theorem localIntAux_completionResidueFiber_eq (r : 𝓞 F ⧸ v.asIdeal) :
    localIntAux_completionResidueFiber (v := v) r =
      {x | x ∈ v.adicCompletionIntegers F ∧
        (x : v.adicCompletion F) - localIntAux_completionResidueCenter (v := v) r ∈ ball v 1} := by
  ext x
  constructor
  · rintro ⟨hx, hclass⟩
    refine ⟨hx, ?_⟩
    let xO : v.adicCompletionIntegers F := ⟨x, hx⟩
    have hclass' : localIntAux_completionResidueClass (v := v) xO = r := by
      simpa [localIntAux_completionResidueClassOf, hx, xO] using hclass
    have hcent := localIntAux_completionResidueClass_center (v := v) r
    have hres := hclass'.trans hcent.symm
    simpa [xO] using
      (localIntAux_completionResidueClass_eq_iff (v := v) xO (localIntAux_completionResidueCenter (v := v) r)).mp hres
  · rintro ⟨hx, hball⟩
    let xO : v.adicCompletionIntegers F := ⟨x, hx⟩
    have hres :=
      (localIntAux_completionResidueClass_eq_iff (v := v) xO (localIntAux_completionResidueCenter (v := v) r)).mpr hball
    have hcent := localIntAux_completionResidueClass_center (v := v) r
    have hclassOf : localIntAux_completionResidueClassOf (v := v) x =
        localIntAux_completionResidueClass (v := v) xO := by
      simpa [xO] using localIntAux_completionResidueClassOf_eq (v := v) x hx
    refine ⟨hx, ?_⟩
    exact hclassOf.trans (hres.trans hcent)

theorem localIntAux_localPrimeBall_subset_integer :
    ball v 1 ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  intro x hx
  change x ∈ v.adicCompletionIntegers F
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx
  exact hx.trans (by simp)


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

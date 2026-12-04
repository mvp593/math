import ArtinPrimitiveRoots.A2.Poisson.MissingPart014

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
set_option maxHeartbeats 5000000 in
theorem poissonAux_po_residue_addPhase_sum (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (s : S.ExtIdeal) (c : S.R) :
    (∑ j : ResidueRing R0.exterior s,
      S.e A (S.diag ((c : F) * (j.out : F) / (R0.exterior.genR s : F)))) =
      if ∃ x : S.R, (c : F) = (R0.exterior.genR s : F) * (x : F) then
        (Ideal.absNorm s.1 : ℂ) else 0 := by
  classical
  let Q : Type := ResidueRing R0.exterior s
  let g : S.R := R0.exterior.genR s
  have hg0 : (g : F) ≠ 0 := by
    rw [R0.exterior.genR_val]
    exact Units.ne_zero (bc.gen s)
  let phase (j : Q) : ℂ := S.e A (S.diag ((c : F) * (j.out : F) / (g : F)))
  have hEadd (x y : F) :
      S.e A (S.diag (x + y)) = S.e A (S.diag x) * S.e A (S.diag y) := by
    calc
      S.e A (S.diag (x + y)) = S.e A (S.diag x + S.diag y) := by rw [map_add]
      _ = S.e A (S.diag x) * S.e A (S.diag y) := poissonAux_po_e_add S A _ _
  have hphaseAdd (j k : Q) : phase (j + k) = phase j * phase k := by
    dsimp [phase]
    let z : Q := j + k
    have hclass : Ideal.Quotient.mk (Ideal.span {g}) z.out =
        Ideal.Quotient.mk (Ideal.span {g}) (j.out + k.out) := by
      calc
        Ideal.Quotient.mk (Ideal.span {g}) z.out = z := Ideal.Quotient.mk_out z
        _ = j + k := rfl
        _ = Ideal.Quotient.mk (Ideal.span {g}) j.out +
              Ideal.Quotient.mk (Ideal.span {g}) k.out := by
                rw [Ideal.Quotient.mk_out j, Ideal.Quotient.mk_out k]
        _ = Ideal.Quotient.mk (Ideal.span {g}) (j.out + k.out) := by rw [map_add]
    have hmem : z.out - (j.out + k.out) ∈ Ideal.span {g} :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (by simpa [g] using hmem)
    have harg : (c : F) * (z.out : F) / (g : F) =
        ((c : F) * (j.out : F) / (g : F) +
          (c : F) * (k.out : F) / (g : F)) + (c : F) * (r : F) := by
      have hrep : (z.out : F) = (j.out : F) + (k.out : F) + (r : F) * (g : F) := by
        have hcast := congrArg (fun w : S.R => (w : F)) hr
        change (r : F) * (g : F) = (z.out : F) - ((j.out : F) + (k.out : F)) at hcast
        calc
          (z.out : F) = (j.out : F) + (k.out : F) +
              ((z.out : F) - ((j.out : F) + (k.out : F))) := by ring
          _ = (j.out : F) + (k.out : F) + (r : F) * (g : F) := by rw [← hcast]
      rw [hrep]
      field_simp [hg0]

    rw [harg]
    calc
      S.e A (S.diag (((c : F) * (j.out : F) / (g : F) +
          (c : F) * (k.out : F) / (g : F)) + (c : F) * (r : F))) =
        S.e A (S.diag ((c : F) * (j.out : F) / (g : F) +
          (c : F) * (k.out : F) / (g : F))) *
          S.e A (S.diag ((c : F) * (r : F))) := by
            exact hEadd _ _
      _ = (S.e A (S.diag ((c : F) * (j.out : F) / (g : F))) *
          S.e A (S.diag ((c : F) * (k.out : F) / (g : F)))) *
          S.e A (S.diag ((c : F) * (r : F))) := by
            rw [hEadd]
      _ = phase j * phase k := by
        have htriv : S.e A (S.diag ((c * r : S.R) : F)) = 1 := poissonAux_po_e_diagR_one S D A (c * r)
        rw [show S.e A (S.diag ((c : F) * (j.out : F) / (g : F))) = phase j by rfl,
          show S.e A (S.diag ((c : F) * (k.out : F) / (g : F))) = phase k by rfl]
        rw [show S.e A (S.diag ((c : F) * (r : F))) = 1 by simpa using htriv]
        ring
  have hphaseOne_of_condition
      (hc : ∃ x : S.R, (c : F) = (g : F) * (x : F)) (j : Q) : phase j = 1 := by
    obtain ⟨x, hx⟩ := hc
    dsimp [phase]
    have harg : (c : F) * (j.out : F) / (g : F) = (x : F) * (j.out : F) := by
      rw [hx]
      field_simp [hg0]
    rw [harg]
    simpa using poissonAux_po_e_diagR_one S D A (x * j.out)
  by_cases hc : ∃ x : S.R, (c : F) = (g : F) * (x : F)
  · rw [if_pos hc]
    calc
      (∑ j : Q, S.e A (S.diag ((c : F) * (j.out : F) / (g : F)))) =
          ∑ _j : Q, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hphaseOne_of_condition hc j
      _ = (Fintype.card Q : ℂ) := by simp
      _ = (Ideal.absNorm s.1 : ℂ) := by exact_mod_cast R0.exterior.residue_card s
  · rw [if_neg hc]
    have hnontrivial : ∃ j : Q, phase j ≠ 1 := by
      by_contra hnone
      push_neg at hnone
      have hrow (m : S.R) :
          S.e A (S.diag ((c : F) * (m : F) / (g : F))) = 1 := by
        let j : Q := Ideal.Quotient.mk (Ideal.span {g}) m
        have hclass : Ideal.Quotient.mk (Ideal.span {g}) m =
            Ideal.Quotient.mk (Ideal.span {g}) j.out := by
          simp [j]
        have hmem : m - j.out ∈ Ideal.span {g} :=
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
        have hrep : (m : F) = (j.out : F) + (r : F) * (g : F) := by
          have hcast := congrArg (fun w : S.R => (w : F)) hr
          change (r : F) * (g : F) = (m : F) - (j.out : F) at hcast
          calc
            (m : F) = (j.out : F) + ((m : F) - (j.out : F)) := by ring
            _ = (j.out : F) + (r : F) * (g : F) := by rw [← hcast]
        have harg : (c : F) * (m : F) / (g : F) =
            (c : F) * (j.out : F) / (g : F) + (c : F) * (r : F) := by
          rw [hrep]
          field_simp [hg0]

        rw [harg]
        calc
          S.e A (S.diag ((c : F) * (j.out : F) / (g : F) + (c : F) * (r : F))) =
              phase j * S.e A (S.diag ((c : F) * (r : F))) := by
                simpa [phase] using hEadd
                  ((c : F) * (j.out : F) / (g : F)) ((c : F) * (r : F))
          _ = 1 := by
            rw [hnone j]
            simpa using poissonAux_po_e_diagR_one S D A (c * r)
      have hAnn : S.diag ((c : F) / (g : F)) ∈ S.annihilator A S.diagR := by
        intro y hy
        obtain ⟨m, rfl⟩ := hy
        have hmul : S.diag (m : F) * S.diag ((c : F) / (g : F)) =
            S.diag ((c : F) * (m : F) / (g : F)) := by
          calc
            S.diag (m : F) * S.diag ((c : F) / (g : F)) =
                S.diag ((m : F) * ((c : F) / (g : F))) := (map_mul (S.diag) _ _).symm
            _ = S.diag ((c : F) * (m : F) / (g : F)) := by
              congr 1
              field_simp [hg0]
        rw [hmul]
        exact hrow m
      have hdiagMem : S.diag ((c : F) / (g : F)) ∈ S.diagR := by
        rw [S.diagR_eq_annihilator D A]
        exact hAnn
      obtain ⟨r, hr⟩ := hdiagMem
      have hdiagInj : Function.Injective (S.diag : F →+* S.FS) := by
        intro x y hxy
        apply v0.embedding.injective
        change (S.diag x).2 v0 = (S.diag y).2 v0
        exact congrArg (fun z : S.FS => z.2 v0) hxy
      have hratio : (r : F) = (c : F) / (g : F) := hdiagInj hr
      apply hc
      refine ⟨r, ?_⟩
      calc
        (c : F) = (c : F) / (g : F) * (g : F) := by field_simp [hg0]
        _ = (r : F) * (g : F) := by rw [hratio]
        _ = (g : F) * (r : F) := by ring
    obtain ⟨j₀, hj₀⟩ := hnontrivial
    let e : Q ≃ Q := Equiv.addRight (-j₀)
    have hsumReindex : (∑ j : Q, phase j) = ∑ j : Q, phase (j + j₀) := by
      exact Fintype.sum_bijective e e.bijective phase (fun j => phase (j + j₀)) (by
        intro j
        simp [e, add_assoc, add_comm, add_left_comm])
    have hsumFactor : (∑ j : Q, phase (j + j₀)) =
        (∑ j : Q, phase j) * phase j₀ := by
      calc
        _ = ∑ j : Q, phase j * phase j₀ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hphaseAdd]
        _ = _ := by rw [Finset.sum_mul]
    have hmul : (∑ j : Q, phase j) * (1 - phase j₀) = 0 := by
      calc
        _ = (∑ j : Q, phase j) - (∑ j : Q, phase j) * phase j₀ := by ring
        _ = 0 := by rw [← hsumFactor, hsumReindex]; ring
    have hne : 1 - phase j₀ ≠ 0 := by
      intro h
      apply hj₀
      exact (sub_eq_zero.mp h).symm
    have hzero : (∑ j : Q, phase j) = 0 := (mul_eq_zero.mp hmul).resolve_right hne
    simpa [phase] using hzero

set_option maxHeartbeats 10000000 in
theorem poissonAux_po_finite_poisson_identity
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (s I : S.ExtIdeal) (a : Fˣ)
    (ha : S.IsGen (a : F) I.1) (hallowed : Bd.Allowed a) (h : S.R) :
    (∑ᶠ m : ResidueRing R0.exterior (R0.exterior.mul s I),
      (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R0 s (-(m.out : F)) *
        chiIdealPow D I.1 (m.out : F) 1 *
          S.e A (S.diag ((h : F) * (m.out : F) /
            ((bc.gen s : F) * (a : F))))) =
      (qI s.1 ^ (1 / 2 : ℝ) : ℝ) * finiteFactor R0 s I a (h : F) := by
  classical
  let total := R0.exterior.mul s I
  let gI : S.R := R0.exterior.genR I
  let gS : S.R := R0.exterior.genR s
  let gT : S.R := R0.exterior.genR total
  obtain ⟨aR, haR, hSpanI, hSpanT, huExists⟩ :=
    poissonAux_po_residueProductDecomp R0 s I a ha hallowed
  obtain ⟨u, hu⟩ := huExists
  have haR0 : aR ≠ 0 := by
    intro hz
    apply a.ne_zero
    have hzF : (aR : F) = 0 := congrArg (fun x : S.R => (x : F)) hz
    simpa [haR] using hzF
  have haF0 : (aR : F) ≠ 0 := by simpa [haR] using a.ne_zero
  have hgS0 : (gS : F) ≠ 0 := by
    dsimp [gS]
    rw [R0.exterior.genR_val]
    exact (bc.gen s).ne_zero
  have hgSval : (gS : F) = ((bc.gen s : Fˣ) : F) := R0.exterior.genR_val s
  let uInvR : S.R := (u⁻¹ : S.Rˣ)
  have huF0 : (((u : S.Rˣ) : S.R) : F) ≠ 0 := by
    intro hz
    have huS0 : ((u : S.Rˣ) : S.R) ≠ 0 := Units.ne_zero u
    apply huS0
    apply Subtype.ext
    exact hz
  have huValF : (aR : F) * (gS : F) =
      (((u : S.Rˣ) : S.R) : F) * (gT : F) :=
    congrArg (fun x : S.R => (x : F)) hu
  have hgTval : (gT : F) = (uInvR : F) * (aR : F) * (gS : F) := by
    have hInvMul : (uInvR : F) * (((u : S.Rˣ) : S.R) : F) = 1 := by
      have hInvMulR : uInvR * ((u : S.Rˣ) : S.R) = 1 := by simp [uInvR]
      exact congrArg (fun z : S.R => (z : F)) hInvMulR
    calc
      (gT : F) = 1 * (gT : F) := by simp
      _ = (uInvR : F) * (((u : S.Rˣ) : S.R) : F) * (gT : F) := by
        rw [hInvMul]
      _ = (uInvR : F) * ((((u : S.Rˣ) : S.R) : F) * (gT : F)) := by ring
      _ = (uInvR : F) * ((aR : F) * (gS : F)) := by rw [← huValF]
      _ = (uInvR : F) * (aR : F) * (gS : F) := by ring
  let QI := ResidueRing R0.exterior I
  let QS := ResidueRing R0.exterior s
  let QT := ResidueRing R0.exterior total
  let QA := S.R ⧸ Ideal.span {aR}
  let eA : QI ≃ QA := Ideal.quotEquivOfEq hSpanI
  letI : Fintype QI := R0.exterior.residueFinite I
  letI : Fintype QS := R0.exterior.residueFinite s
  letI : Fintype QT := R0.exterior.residueFinite total
  letI : Fintype QA := Fintype.ofEquiv QI eA
  let eSplit := poissonAux_po_exteriorResidueProductEquiv R0 s I aR hSpanI hSpanT
  have hSplitInv (v : QA) (j : QS) :
      eSplit.symm (v, j) =
        Ideal.Quotient.mk (Ideal.span {gT}) (v.out + aR * j.out) :=
    poissonAux_po_exteriorResidueProductEquiv_symm_mk R0 s I aR haR0 hSpanI hSpanT v j
  have hprodLE : Ideal.span {aR * gS} ≤ Ideal.span {aR} := by
    apply Ideal.span_singleton_le_span_singleton.mpr
    exact ⟨gS, by ring⟩
  let cR (d : QS) : S.R := h - aR * d.out
  let cond (d : QS) : Prop :=
    ∃ x : S.R, (h : F) - (a : F) * (d.out : F) =
      ((bc.gen s : Fˣ) : F) * (x : F)
  let phaseNeg (m : QT) (d : QS) : ℂ :=
    S.e A (S.diag (-((m.out : F) * (d.out : F)) / (gS : F)))
  let phaseH (m : QT) : ℂ :=
    S.e A (S.diag ((h : F) * (m.out : F) / ((gS : F) * (aR : F))))
  let phaseV (d : QS) (v : QA) : ℂ :=
    S.e A (S.diag ((cR d : F) * (v.out : F) / ((gS : F) * (aR : F))))
  let phaseJ (d : QS) (j : QS) : ℂ :=
    S.e A (S.diag ((cR d : F) * (j.out : F) / (gS : F)))
  let term (m : QT) (d : QS) : ℂ :=
    chiIdealPow D s.1 (d.out : F) 1 * phaseNeg m d *
      chiIdealPow D I.1 (m.out : F) 1 * phaseH m
  let K (d : QS) (v : QA) : ℂ :=
    chiIdealPow D s.1 (d.out : F) 1 * chiIdealPow D I.1 (v.out : F) 1 * phaseV d v
  let qminus : ℝ := qI s.1 ^ (-(1 / 2 : ℝ))
  have hEadd (x y : F) :
      S.e A (S.diag (x + y)) = S.e A (S.diag x) * S.e A (S.diag y) := by
    calc
      S.e A (S.diag (x + y)) = S.e A (S.diag x + S.diag y) := by rw [map_add]
      _ = S.e A (S.diag x) * S.e A (S.diag y) := poissonAux_po_e_add S A _ _
  have hGauss (m : QT) :
      finiteGauss R0 s (-(m.out : F)) =
        ∑ d : QS, chiIdealPow D s.1 (d.out : F) 1 * phaseNeg m d := by
    letI := R0.exterior.residueFinite s
    unfold finiteGauss finiteGaussAt
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [phaseNeg]
    rw [← hgSval]
    congr 1
    congr 1
    ring
  have hargPair (m : QT) (d : QS) :
      (h : F) * (m.out : F) / ((gS : F) * (aR : F)) +
          (-((m.out : F) * (d.out : F)) / (gS : F)) =
        (cR d : F) * (m.out : F) / ((gS : F) * (aR : F)) := by
    have hc : (cR d : F) = (h : F) - (aR : F) * (d.out : F) := by
      simp [cR]
    rw [hc]
    field_simp [haF0, hgS0] <;> ring
  have hpairPhase (m : QT) (d : QS) :
      phaseNeg m d * phaseH m =
        S.e A (S.diag ((cR d : F) * (m.out : F) / ((gS : F) * (aR : F)))) := by
    dsimp [phaseNeg, phaseH]
    calc
      _ = S.e A (S.diag ((h : F) * (m.out : F) / ((gS : F) * (aR : F)))) *
          S.e A (S.diag (-((m.out : F) * (d.out : F)) / (gS : F))) := by ring
      _ = S.e A (S.diag ((h : F) * (m.out : F) / ((gS : F) * (aR : F)) +
          (-((m.out : F) * (d.out : F)) / (gS : F)))) := (hEadd _ _).symm
      _ = _ := by rw [hargPair]
  have hterm (v : QA) (j : QS) (d : QS) :
      term (eSplit.symm (v, j)) d =
        chiIdealPow D s.1 (d.out : F) 1 *
          chiIdealPow D I.1 (v.out : F) 1 * phaseV d v * phaseJ d j := by
    let m : QT := eSplit.symm (v, j)
    have hmclass : Ideal.Quotient.mk (Ideal.span {gT}) (v.out + aR * j.out) = m :=
      (hSplitInv v j).symm
    have hclass : Ideal.Quotient.mk (Ideal.span {gT}) m.out =
        Ideal.Quotient.mk (Ideal.span {gT}) (v.out + aR * j.out) :=
      (Ideal.Quotient.mk_out m).trans hmclass.symm
    have hmem : m.out - (v.out + aR * j.out) ∈ Ideal.span {gT} :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hclass
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hmOut : m.out = v.out + aR * j.out + r * gT := by
      calc
        m.out = (v.out + aR * j.out) + (m.out - (v.out + aR * j.out)) := by ring
        _ = (v.out + aR * j.out) + r * gT := by rw [← hr]
    have hmProd : m.out - (v.out + aR * j.out) ∈ Ideal.span {aR * gS} :=
      (congrArg (fun J : Ideal S.R => m.out - (v.out + aR * j.out) ∈ J) hSpanT).mp hmem
    have hDiffA : m.out - v.out ∈ Ideal.span {aR} := by
      rw [show m.out - v.out = (m.out - (v.out + aR * j.out)) + aR * j.out by ring]
      exact Ideal.add_mem _ (hprodLE hmProd)
        (Ideal.mem_span_singleton'.mpr ⟨j.out, by ring⟩)
    have hDiffI : m.out - v.out ∈ Ideal.span {gI} :=
      (congrArg (fun J : Ideal S.R => m.out - v.out ∈ J) hSpanI.symm).mp hDiffA
    have hchar : chiIdealPow D I.1 (m.out : F) 1 =
        chiIdealPow D I.1 (v.out : F) 1 :=
      poissonAux_po_chiIdealPow_eq_of_mod R0 I m.out v.out hDiffI
    have hmOutF : (m.out : F) = (v.out : F) + (aR : F) * (j.out : F) +
        (r : F) * (gT : F) := by
      have h := congrArg (fun z : S.R => (z : F)) hmOut
      simpa using h
    have harg : (cR d : F) * (m.out : F) / ((gS : F) * (aR : F)) =
        (cR d : F) * (v.out : F) / ((gS : F) * (aR : F)) +
          (cR d : F) * (j.out : F) / (gS : F) +
            (cR d : F) * (r : F) * (uInvR : F) := by
      rw [hmOutF, hgTval]
      field_simp [haF0, hgS0] <;> ring
    have hphase :
        S.e A (S.diag ((cR d : F) * (m.out : F) / ((gS : F) * (aR : F)))) =
          phaseV d v * phaseJ d j := by
      rw [harg]
      calc
        S.e A (S.diag ((cR d : F) * (v.out : F) / ((gS : F) * (aR : F)) +
            (cR d : F) * (j.out : F) / (gS : F) +
              (cR d : F) * (r : F) * (uInvR : F))) =
            S.e A (S.diag ((cR d : F) * (v.out : F) / ((gS : F) * (aR : F)) +
              (cR d : F) * (j.out : F) / (gS : F))) *
              S.e A (S.diag ((cR d : F) * (r : F) * (uInvR : F))) := by
                exact hEadd _ _
        _ = phaseV d v * phaseJ d j := by
          rw [hEadd]
          have hErr : (cR d : F) * (r : F) * (uInvR : F) =
              ((cR d * r * uInvR : S.R) : F) := by simp
          rw [hErr, poissonAux_po_e_diagR_one S D A (cR d * r * uInvR)]
          dsimp [phaseV, phaseJ]
          ring
    calc
      term (eSplit.symm (v, j)) d =
          chiIdealPow D s.1 (d.out : F) 1 *
            (phaseNeg m d * phaseH m) * chiIdealPow D I.1 (m.out : F) 1 := by
              dsimp [term]
              ring
      _ = chiIdealPow D s.1 (d.out : F) 1 *
            (S.e A (S.diag ((cR d : F) * (m.out : F) / ((gS : F) * (aR : F)))) *
              chiIdealPow D I.1 (v.out : F) 1) := by rw [hpairPhase, hchar]; ring
      _ = chiIdealPow D s.1 (d.out : F) 1 *
            chiIdealPow D I.1 (v.out : F) 1 * phaseV d v * phaseJ d j := by
              rw [hphase]
              ring
  have hSumJ (d : QS) (v : QA) :
      (∑ j : QS, term (eSplit.symm (v, j)) d) =
        K d v * ∑ j : QS, phaseJ d j := by
    calc
      _ = ∑ j : QS, K d v * phaseJ d j := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa [K] using hterm v j d
      _ = _ := by rw [← Finset.mul_sum (s := Finset.univ)]
  have hKsum (d : QS) :
      (∑ v : QA, K d v) = chiIdealPow D s.1 (d.out : F) 1 *
        ∑ v : QA, chiIdealPow D I.1 (v.out : F) 1 * phaseV d v := by
    dsimp [K]
    calc
      (∑ v : QA, chiIdealPow D s.1 (d.out : F) 1 *
          chiIdealPow D I.1 (v.out : F) 1 * phaseV d v) =
        ∑ v : QA, chiIdealPow D s.1 (d.out : F) 1 *
          (chiIdealPow D I.1 (v.out : F) 1 * phaseV d v) := by
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ = chiIdealPow D s.1 (d.out : F) 1 *
          ∑ v : QA, chiIdealPow D I.1 (v.out : F) 1 * phaseV d v := by
            rw [← Finset.mul_sum (s := Finset.univ)]
  have horth (d : QS) :
      (∑ j : QS, phaseJ d j) =
        if cond d then (Ideal.absNorm s.1 : ℂ) else 0 := by
    simpa [phaseJ, cond, cR, gS, haR, hgSval] using
      (poissonAux_po_residue_addPhase_sum R0 s (cR d))
  have hArgV (d : QS) (x : S.R) (hx :
      (cR d : F) = (gS : F) * (x : F)) (v : QA) :
      (cR d : F) * (v.out : F) / ((gS : F) * (aR : F)) =
        (x : F) * (v.out : F) / (a : F) := by
    rw [hx, haR]
    field_simp [hgS0] <;> ring
  have hGaussAt (d : QS) (x : S.R) (hx :
      (cR d : F) = (gS : F) * (x : F)) :
      finiteGaussAt R0 I a (x : F) =
        ∑ v : QA, chiIdealPow D I.1 (v.out : F) 1 * phaseV d v := by
    have hraw := poissonAux_po_finiteGaussAt_quotientEq R0 I a aR haR hSpanI x
    rw [finsum_eq_sum_of_fintype] at hraw
    calc
      finiteGaussAt R0 I a (x : F) =
          ∑ v : QA, chiIdealPow D I.1 (v.out : F) 1 *
            S.e A (S.diag ((x : F) * (v.out : F) / (a : F))) := hraw
      _ = ∑ v : QA, chiIdealPow D I.1 (v.out : F) 1 * phaseV d v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← hArgV d x hx v]
  have hInner (d : QS) :
      (∑ v : QA, ∑ j : QS, term (eSplit.symm (v, j)) d) =
        if cond d then
          (Ideal.absNorm s.1 : ℂ) * chiIdealPow D s.1 (d.out : F) 1 *
            finiteGaussAt R0 I a
              (((h : F) - (a : F) * (d.out : F)) /
                ((bc.gen s : Fˣ) : F))
        else 0 := by
    by_cases hc : cond d
    · obtain ⟨x, hx⟩ := hc
      have hcond : cond d := ⟨x, hx⟩
      have hx' : (cR d : F) = (gS : F) * (x : F) := by
        simpa [cond, cR, haR, hgSval] using hx
      have hgauss := hGaussAt d x hx'
      have hdiv : (((h : F) - (a : F) * (d.out : F)) /
            ((bc.gen s : Fˣ) : F)) = (x : F) := by
        rw [← hgSval]
        have hcVal : (h : F) - (a : F) * (d.out : F) = (cR d : F) := by
          simp [cR, haR]
        rw [hcVal, hx']
        field_simp [hgS0]
      rw [if_pos hcond]
      calc
        _ = ∑ v : QA, K d v * ∑ j : QS, phaseJ d j := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hSumJ d v
        _ = ∑ v : QA, K d v * (Ideal.absNorm s.1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [horth, if_pos hcond]
        _ = (∑ v : QA, K d v) * (Ideal.absNorm s.1 : ℂ) := by
          rw [← Finset.sum_mul (s := Finset.univ)]
        _ = (Ideal.absNorm s.1 : ℂ) * chiIdealPow D s.1 (d.out : F) 1 *
            finiteGaussAt R0 I a
              (((h : F) - (a : F) * (d.out : F)) /
                ((bc.gen s : Fˣ) : F)) := by
          rw [hKsum, hdiv, ← hgauss]
          ring
    · rw [if_neg hc]
      calc
        _ = ∑ v : QA, K d v * ∑ j : QS, phaseJ d j := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hSumJ d v
        _ = ∑ v : QA, K d v * 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [horth, if_neg hc]
        _ = 0 := by simp
  have hFactor : finiteFactor R0 s I a (h : F) =
      ∑ d : QS, if cond d then
        chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R0 I a
          (((h : F) - (a : F) * (d.out : F)) / ((bc.gen s : Fˣ) : F))
      else 0 := by
    unfold finiteFactor
    simp only [finsum_eq_sum_of_fintype]
    rfl
  have hSumD :
      (∑ d : QS, ∑ v : QA, ∑ j : QS, term (eSplit.symm (v, j)) d) =
        (Ideal.absNorm s.1 : ℂ) * finiteFactor R0 s I a (h : F) := by
    calc
      _ = ∑ d : QS, if cond d then
            (Ideal.absNorm s.1 : ℂ) * chiIdealPow D s.1 (d.out : F) 1 *
              finiteGaussAt R0 I a
                (((h : F) - (a : F) * (d.out : F)) /
                  ((bc.gen s : Fˣ) : F))
          else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hInner d
      _ = (Ideal.absNorm s.1 : ℂ) *
          ∑ d : QS, if cond d then
            chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R0 I a
              (((h : F) - (a : F) * (d.out : F)) /
                ((bc.gen s : Fˣ) : F))
          else 0 := by
        calc
          _ = ∑ d : QS, (Ideal.absNorm s.1 : ℂ) *
              (if cond d then
                chiIdealPow D s.1 (d.out : F) 1 * finiteGaussAt R0 I a
                  (((h : F) - (a : F) * (d.out : F)) /
                    ((bc.gen s : Fˣ) : F))
              else 0) := by
                apply Finset.sum_congr rfl
                intro d hd
                by_cases hc : cond d <;> simp [hc] <;> ring
          _ = _ := by rw [← Finset.mul_sum (s := Finset.univ)]
      _ = (Ideal.absNorm s.1 : ℂ) * finiteFactor R0 s I a (h : F) := by
        rw [hFactor]
  have hMain :
      (∑ᶠ m : QT, (qminus : ℂ) * finiteGauss R0 s (-(m.out : F)) *
        chiIdealPow D I.1 (m.out : F) 1 *
          S.e A (S.diag ((h : F) * (m.out : F) /
            ((bc.gen s : F) * (a : F))))) =
        (qminus : ℂ) * ∑ d : QS, ∑ v : QA, ∑ j : QS,
          term (eSplit.symm (v, j)) d := by
    have hExpand (m : QT) :
        (qminus : ℂ) * finiteGauss R0 s (-(m.out : F)) *
          chiIdealPow D I.1 (m.out : F) 1 *
            S.e A (S.diag ((h : F) * (m.out : F) /
              ((bc.gen s : F) * (a : F)))) =
          (qminus : ℂ) * ∑ d : QS, term m d := by
      calc
        _ = (qminus : ℂ) *
            ((∑ d : QS, chiIdealPow D s.1 (d.out : F) 1 * phaseNeg m d) *
              (chiIdealPow D I.1 (m.out : F) 1 * phaseH m)) := by
          rw [hGauss m, ← hgSval, ← haR]
          ring
        _ = (qminus : ℂ) * ∑ d : QS,
            (chiIdealPow D s.1 (d.out : F) 1 * phaseNeg m d) *
              (chiIdealPow D I.1 (m.out : F) 1 * phaseH m) := by
          rw [Finset.sum_mul (s := Finset.univ)]
        _ = (qminus : ℂ) * ∑ d : QS, term m d := by
          congr 2
          funext d
          dsimp [term]
          ring
    rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ m : QT, (qminus : ℂ) * ∑ d : QS, term m d := by
        apply Finset.sum_congr rfl
        intro m hm
        exact hExpand m
      _ = (qminus : ℂ) * ∑ m : QT, ∑ d : QS, term m d := by
        rw [← Finset.mul_sum (s := Finset.univ)]
      _ = (qminus : ℂ) * ∑ d : QS, ∑ m : QT, term m d := by
        rw [Finset.sum_comm]
      _ = (qminus : ℂ) * ∑ d : QS, ∑ v : QA, ∑ j : QS,
            term (eSplit.symm (v, j)) d := by
        congr 2
        funext d
        calc
          _ = ∑ p : QA × QS, term (eSplit.symm p) d :=
            Fintype.sum_bijective eSplit eSplit.bijective
              (fun m => term m d) (fun p => term (eSplit.symm p) d) (by
                intro p
                simp)
          _ = ∑ v : QA, ∑ j : QS, term (eSplit.symm (v, j)) d := by
            rw [Fintype.sum_prod_type]
  have hqpos : 0 < qI s.1 := by
    dsimp [qI]
    have hs0 : s.1 ≠ 0 := by simpa only [Ideal.zero_eq_bot] using s.2.1
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨s.1, mem_nonZeroDivisors_iff_ne_zero.mpr hs0⟩
  have hpow : qI s.1 ^ (-(1 / 2 : ℝ)) * qI s.1 =
      qI s.1 ^ (1 / 2 : ℝ) := by
    calc
      _ = qI s.1 ^ (-(1 / 2 : ℝ)) * qI s.1 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = qI s.1 ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hqpos]
      _ = _ := by congr 1 <;> norm_num
  have hnormCast : (Ideal.absNorm s.1 : ℂ) = (qI s.1 : ℂ) := by simp [qI]
  have hscalar : (qminus : ℂ) * (Ideal.absNorm s.1 : ℂ) =
      (qI s.1 ^ (1 / 2 : ℝ) : ℝ) := by
    dsimp [qminus]
    rw [hnormCast, ← Complex.ofReal_mul, hpow]
  calc
    _ = (qminus : ℂ) * ∑ d : QS, ∑ v : QA, ∑ j : QS,
          term (eSplit.symm (v, j)) d := hMain
    _ = (qminus : ℂ) * (Ideal.absNorm s.1 : ℂ) * finiteFactor R0 s I a (h : F) := by
      rw [hSumD]
      ring
    _ = (qI s.1 ^ (1 / 2 : ℝ) : ℝ) * finiteFactor R0 s I a (h : F) := by
      rw [hscalar]


end Poisson

end ArtinPrimitiveRoots.A2

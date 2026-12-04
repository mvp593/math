import ArtinPrimitiveRoots.A2.Reflection.MissingPart085
import ArtinPrimitiveRoots.A2.Reflection.MissingPart086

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

section FinalSourceClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 8000000 in
lemma reflectionAux_rf_retained_split_finite_decomp (υ : UnitSix S) (h d : S.ExtIdeal)
    (Z R0 : ℝ) (hR0 : 1 ≤ R0) [Fintype Bd.B]
    (Tset : Finset (FrozenIndex R h)) (Cset : Finset S.SqfExtIdeal)
    (Kset : Finset ℕ)
    (hT : ∀ t, t ∈ Tset ↔ qI t.a.1 ≤ R0 ∧ qI t.n.1 ≤ R0)
    (hC : ∀ c, c ∈ Cset ↔ qI c.1 ≤ R0)
    (hK : Kset = Finset.range (Nat.log 2 ⌊R0⌋₊ + 1)) :
    splitReflection R true υ h d Z R0 =
      ∑ t ∈ Tset, ∑ sd : Bd.B, ∑ sc : Bd.B, ∑ k ∈ Kset,
        if Squarefree d.1 ∧ IsCoprime d.1 h.1 then
          frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ) * retainedColumn R υ t sd sc d
            ((2 ^ k : ℕ) : ℝ) Z R0
        else 0 := by
  classical
  letI : Fintype S.V := R.sheets.classFinite
  letI : Fintype Bd.B := inferInstance
  let Bset : Finset Bd.B := Finset.univ
  let Source : Type := FrozenIndex R h × Bd.B × Bd.B × S.SqfExtIdeal
  let Pset : Finset Source := Tset.product (Bset.product (Bset.product Cset))
  let sourceTerm (p : Source) : ℂ :=
    if qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0 then
      reflectedTerm R υ h d Z (p.1, p.2.1, p.2.2.1, p.2.2.2)
    else 0
  have hsourceZero (p : Source) (hp : p ∉ Pset) : sourceTerm p = 0 := by
    by_cases hQ : qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0
    · have hbounds := reflectionAux_rf_retained_cutoff_components
        (qI p.1.a.1) (qI p.2.2.2.1) (qI p.1.n.1) R0
        (reflectionAux_rf_retained_qI_ge_one p.1.a.1 p.1.a.2.1)
        (reflectionAux_rf_retained_qI_ge_one p.2.2.2.1 (by simpa using p.2.2.2.2.1.1))
        (reflectionAux_rf_retained_qI_ge_one p.1.n.1 p.1.n.2.1) hQ
      have ht : p.1 ∈ Tset := (hT p.1).2 ⟨hbounds.1, hbounds.2.2⟩
      have hc : p.2.2.2 ∈ Cset := (hC p.2.2.2).2 hbounds.2.1
      have hmem : p ∈ Pset := by
        rcases p with ⟨t, sd, sc, c⟩
        have ht' : t ∈ Tset := by simpa using ht
        have hc' : c ∈ Cset := by simpa using hc
        change (t, (sd, (sc, c))) ∈ Tset.product (Bset.product (Bset.product Cset))
        exact Finset.mem_product.mpr
          ⟨ht', Finset.mem_product.mpr
            ⟨Finset.mem_univ sd, Finset.mem_product.mpr ⟨Finset.mem_univ sc, hc'⟩⟩⟩
      exact (hp hmem).elim
    · simp [sourceTerm, hQ]
  have hsourceSum :
      (∑' p : Source, sourceTerm p) = ∑ p ∈ Pset, sourceTerm p :=
    tsum_eq_sum hsourceZero
  have hsourceSumExpanded :
      (∑' p : Source,
        if (qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0) = true then
          reflectedTerm R υ h d Z (p.1, p.2.1, p.2.2.1, p.2.2.2) else 0) =
        ∑ p ∈ Pset, sourceTerm p := by
    simpa [sourceTerm] using hsourceSum
  have hinner (t : FrozenIndex R h) (sd sc : Bd.B) :
      (∑ c ∈ Cset,
        if qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 ≤ R0 then
          reflectedTerm R υ h d Z (t, sd, sc, c) else 0) =
      ∑ k ∈ Kset,
        if Squarefree d.1 ∧ IsCoprime d.1 h.1 then
          frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ) * retainedColumn R υ t sd sc d
            ((2 ^ k : ℕ) : ℝ) Z R0
        else 0 := by
    let qa := qI t.a.1
    let qn := qI t.n.1
    let omega := frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ)
    let rho := frozenRho R υ t sd d
    let coeff (c : S.SqfExtIdeal) : ℂ :=
      frozenLambda R υ t sc c * (qI c.1 ^ (-(1 / 2 : ℝ)) : ℝ) *
        chiIdealPow D d.1 (cgen R c) 3 *
        profilePhi R υ (kappaSix R t sd sc)
          (Z * qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 /
            (qI d.1 ^ 2 * qI t.f.1 ^ 2))
    have hterm (c : S.SqfExtIdeal) :
        reflectedTerm R υ h d Z (t, sd, sc, c) = omega * rho * coeff c := by
      simp [reflectedTerm, omega, rho, coeff]
      ring
    have hcoeffZero (c : S.SqfExtIdeal) (hc : c ∉ Cset) :
        (if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) = 0 := by
      by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
      · have hqc := (reflectionAux_rf_retained_cutoff_components qa (qI c.1) qn R0
          (by simpa [qa] using reflectionAux_rf_retained_qI_ge_one t.a.1 t.a.2.1)
          (reflectionAux_rf_retained_qI_ge_one c.1 (by simpa using c.2.1.1))
          (by simpa [qn] using reflectionAux_rf_retained_qI_ge_one t.n.1 t.n.2.1) hQ).2.1
        exact (hc ((hC c).2 hqc)).elim
      · simp [hQ]
    have hfiniteCoeff :
        (∑' c : S.SqfExtIdeal,
          if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) =
          ∑ c ∈ Cset,
            if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0 :=
      tsum_eq_sum hcoeffZero
    have hdyads := reflectionAux_rf_retained_c_dyad_decomp qa qn R0
      (by simpa [qa] using reflectionAux_rf_retained_qI_ge_one t.a.1 t.a.2.1)
      (by simpa [qn] using reflectionAux_rf_retained_qI_ge_one t.n.1 t.n.2.1)
      (by linarith) coeff
    calc
      _ = omega * rho *
          (∑ c ∈ Cset,
            if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) := by
        calc
          _ = ∑ c ∈ Cset, (omega * rho) *
                (if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) := by
              apply Finset.sum_congr rfl
              intro c hc
              by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
              · simp [qa, qn, hterm c, hQ]
              · simp [qa, qn, hterm c, hQ]
          _ = omega * rho *
                (∑ c ∈ Cset,
                  if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) := by
              rw [Finset.mul_sum]
      _ = omega * rho *
          (∑' c : S.SqfExtIdeal,
            if qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) := by
        exact congrArg (fun x : ℂ => omega * rho * x) hfiniteCoeff.symm
      _ = omega * rho *
          (∑ k ∈ Kset,
            ∑' c : S.SqfExtIdeal,
              if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                  qa * qI c.1 * qn ^ 3 ≤ R0 then coeff c else 0) := by
        rw [hK]
        exact congrArg (fun x : ℂ => omega * rho * x) hdyads
      _ = ∑ k ∈ Kset,
          if Squarefree d.1 ∧ IsCoprime d.1 h.1 then
            omega * retainedColumn R υ t sd sc d
              ((2 ^ k : ℕ) : ℝ) Z R0
          else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hdc : Squarefree d.1 ∧ IsCoprime d.1 h.1
        · simp [hdc, retainedColumn, omega, rho, coeff]
          ring
        · have hrhoZero : frozenRho R υ t sd d = 0 := by
            by_cases hsq : Squarefree d.1
            · have hcopH : ¬ IsCoprime d.1 h.1 := by
                intro hc
                exact hdc ⟨hsq, hc⟩
              by_cases hcop : IsCoprime d.1 (h.1 * t.n.1)
              · have hcop' : IsCoprime d.1 h.1 := (IsCoprime.mul_right_iff.mp hcop).1
                exact (hcopH hcop').elim
              · simp [frozenRho, hsq, hcop]
            · simp [frozenRho, hsq]
          simp [hdc, retainedColumn, rho, hrhoZero]
  by_cases hdc : Squarefree d.1 ∧ IsCoprime d.1 h.1
  · simp only [splitReflection, if_pos hdc]
    calc
      _ = ∑ p ∈ Pset, sourceTerm p := by
          simpa [sourceTerm] using hsourceSum
      _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset,
            ∑ c ∈ Cset,
              if qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 ≤ R0 then
                reflectedTerm R υ h d Z (t, sd, sc, c) else 0 := by
          calc
            (∑ p ∈ Pset, sourceTerm p) =
                ∑ t ∈ Tset, ∑ u ∈ Bset.product (Bset.product Cset),
                  sourceTerm (t, u) := by
                    simpa [Pset, Source] using
                      (Finset.sum_product Tset (Bset.product (Bset.product Cset))
                        (fun p => sourceTerm p))
            _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ u ∈ Bset.product Cset,
                  sourceTerm (t, sd, u.1, u.2) := by
                    apply Finset.sum_congr rfl
                    intro t ht
                    simpa using
                      (Finset.sum_product Bset (Bset.product Cset)
                        (fun p => sourceTerm (t, p)))
            _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset, ∑ c ∈ Cset,
                  sourceTerm (t, sd, sc, c) := by
                    apply Finset.sum_congr rfl
                    intro t ht
                    apply Finset.sum_congr rfl
                    intro sd hsd
                    simpa using
                      (Finset.sum_product Bset Cset
                        (fun p => sourceTerm (t, sd, p)))
            _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset, ∑ c ∈ Cset,
                  if qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 ≤ R0 then
                    reflectedTerm R υ h d Z (t, sd, sc, c) else 0 := by
                    apply Finset.sum_congr rfl
                    intro t ht
                    apply Finset.sum_congr rfl
                    intro sd hsd
                    apply Finset.sum_congr rfl
                    intro sc hsc
                    apply Finset.sum_congr rfl
                    intro c hc
                    by_cases hQ : qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 ≤ R0 <;>
                      simp [sourceTerm, hQ]
      _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset, ∑ k ∈ Kset,
            frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ) * retainedColumn R υ t sd sc d
              ((2 ^ k : ℕ) : ℝ) Z R0 := by
          apply Finset.sum_congr rfl
          intro t ht
          apply Finset.sum_congr rfl
          intro sd hsd
          apply Finset.sum_congr rfl
          intro sc hsc
          simpa [hdc] using hinner t sd sc
      _ = ∑ t ∈ Tset, ∑ sd : Bd.B, ∑ sc : Bd.B, ∑ k ∈ Kset,
            frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ) * retainedColumn R υ t sd sc d
              ((2 ^ k : ℕ) : ℝ) Z R0 := by
          simp [Bset]
  · simp [splitReflection, hdc]


end FinalSourceClauses

end ArtinPrimitiveRoots.A2

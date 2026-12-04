import ArtinPrimitiveRoots.A2.Reflection.MissingPart002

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

lemma reflectionAux_rf_count_spanSingleton_div (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

lemma reflectionAux_rf_count_spanSingleton_eq_neg_log_intValuation (v : FinPlace F)
    (r : 𝓞 F) (hr : r ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          (algebraMap (𝓞 F) F r)) = -WithZero.log (v.intValuation r) := by
  have hspan : (Ideal.span {r} : Ideal (𝓞 F)) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hr
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hspan,
    v.intValuation_if_neg hr, WithZero.log_exp]
  ring

lemma reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation (v : FinPlace F)
    (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z =
      v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    reflectionAux_rf_count_spanSingleton_div v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    reflectionAux_rf_count_spanSingleton_eq_neg_log_intValuation v n hn,
    reflectionAux_rf_count_spanSingleton_eq_neg_log_intValuation v (d : 𝓞 F) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : 𝓞 F) hd)]
  ring

local instance rfResidueMaximal (v : FinPlace F) : v.asIdeal.IsMaximal := v.isMaximal
local instance rfResidueField (v : FinPlace F) : Field (𝓞 F ⧸ v.asIdeal) :=
  Ideal.Quotient.field v.asIdeal

lemma reflectionAux_rf_residue_rep (v : FinPlace F) (x : F) (a b : 𝓞 F)
    (hb : b ∉ v.asIdeal)
    (hab : x * algebraMap (𝓞 F) F b = algebraMap (𝓞 F) F a) :
    residue v x = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b := by
  have hex : ∃ ab : 𝓞 F × 𝓞 F, ab.2 ∉ v.asIdeal ∧
      x * algebraMap (𝓞 F) F ab.2 = algebraMap (𝓞 F) F ab.1 := ⟨(a, b), hb, hab⟩
  have hcross : hex.choose.1 * b = a * hex.choose.2 := by
    apply (IsFractionRing.injective (𝓞 F) F)
    simp only [map_mul]
    rw [← hex.choose_spec.2, ← hab]
    ring
  have hqcross := congrArg (Ideal.Quotient.mk v.asIdeal) hcross
  have hqcross' : Ideal.Quotient.mk v.asIdeal hex.choose.1 *
      Ideal.Quotient.mk v.asIdeal b = Ideal.Quotient.mk v.asIdeal a *
        Ideal.Quotient.mk v.asIdeal hex.choose.2 := by
    simpa only [map_mul] using hqcross
  have hbq : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
  have hdq : Ideal.Quotient.mk v.asIdeal hex.choose.2 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hex.choose_spec.1
  unfold residue
  rw [dif_pos hex]
  calc
    Ideal.Quotient.mk v.asIdeal hex.choose.1 *
        (Ideal.Quotient.mk v.asIdeal hex.choose.2)⁻¹ =
    Ideal.Quotient.mk v.asIdeal hex.choose.1 / Ideal.Quotient.mk v.asIdeal hex.choose.2 := by
      rw [div_eq_mul_inv]
    _ = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b :=
      (div_eq_div_iff hdq hbq).2 hqcross'

theorem reflectionAux_rf_residue_div_prime_integral (v : FinPlace F)
    (hv : v ∉ S.Sf)
    (p : Fˣ) (hp : S.IsGen (p : F) v.asIdeal) (z : F)
    (hz : HeightOneSpectrum.valuation F v z ≤ 1) (x : 𝓞 F ⧸ v.asIdeal)
    (hx : residue v z = x) :
    HeightOneSpectrum.valuation F v ((z - (x.out : F)) / (p : F)) ≤ 1 := by
  letI := bridgeResidueField v
  obtain ⟨a, ⟨b, hb⟩, hzb⟩ := v.exists_primeCompl_mul_eq_of_integer z hz
  change b ∉ v.asIdeal at hb
  have hrep : residue v z = Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b :=
    reflectionAux_rf_residue_rep v z a b hb hzb
  have hbq : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hb
  have hquot : x * Ideal.Quotient.mk v.asIdeal b = Ideal.Quotient.mk v.asIdeal a := by
    rw [← hx, hrep]
    exact div_mul_cancel₀ _ hbq
  have hmem : a - x.out * b ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      Ideal.Quotient.mk v.asIdeal (a - x.out * b) =
          Ideal.Quotient.mk v.asIdeal a - x * Ideal.Quotient.mk v.asIdeal b := by simp
      _ = 0 := by rw [hquot]; simp
  have hnumVal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a - x.out * b)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hmemPow : a - x.out * b ∈ v.asIdeal ^ (1 : ℕ) := by simpa using hmem
    exact (v.intValuation_le_pow_iff_mem _ 1).2 hmemPow
  have hbF : algebraMap (𝓞 F) F b ≠ 0 := by
    intro h
    have hbzero : b = 0 := (IsFractionRing.injective (𝓞 F) F) (by simpa using h)
    exact hb (by rw [hbzero]; exact Ideal.zero_mem _)
  have hbVal : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F b) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F) (r := b)).2 hb
  have hdiffEq : z - (x.out : F) =
      algebraMap (𝓞 F) F (a - x.out * b) / algebraMap (𝓞 F) F b := by
    apply (eq_div_iff hbF).2
    calc
      (z - (x.out : F)) * algebraMap (𝓞 F) F b =
          z * algebraMap (𝓞 F) F b - (x.out : F) * algebraMap (𝓞 F) F b := by ring
      _ = algebraMap (𝓞 F) F a - (x.out : F) * algebraMap (𝓞 F) F b := by rw [hzb]
      _ = algebraMap (𝓞 F) F (a - x.out * b) := by simp [map_sub, map_mul]
  have hdiffVal : HeightOneSpectrum.valuation F v (z - (x.out : F)) ≤
      WithZero.exp (-1 : ℤ) := by
    rw [hdiffEq, map_div₀, hbVal, div_one]
    exact hnumVal
  have hpCount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) = 1 := by
    calc
      _ = FractionalIdeal.count F v (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
        hp.2.2 v hv
      _ = 1 := FractionalIdeal.count_self F v
  have hpLog : WithZero.log (HeightOneSpectrum.valuation F v (p : F)) = -1 := by
    have h := reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation v (p : F) (Units.ne_zero p)
    rw [hpCount] at h
    linarith
  have hpne : HeightOneSpectrum.valuation F v (p : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr (Units.ne_zero p)
  have hpVal : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ) := by
    calc
      _ = WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (p : F))) :=
        (WithZero.exp_log hpne).symm
      _ = WithZero.exp (-1 : ℤ) := by rw [hpLog]
  rw [map_div₀, hpVal]
  have hpos : 0 < WithZero.exp (-1 : ℤ) :=
    lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
  exact (div_le_one₀ hpos).2 hdiffVal

theorem reflectionAux_rf_list_interleave {α G : Type} [Monoid G] (l : List α)
    (f g : α → G) (hnodup : l.Nodup)
    (hcross : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (f a) (g b)) :
    (l.map f).prod * (l.map g).prod = (l.map (fun a => f a * g a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have haNot : a ∉ l := (List.nodup_cons.mp hnodup).1
      have hcrossTail : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Commute (f x) (g y) := by
        intro x hx y hy hxy
        exact hcross x (by simp [hx]) y (by simp [hy]) hxy
      have hcrossHead : ∀ x ∈ l, Commute (f x) (g a) := by
        intro x hx
        apply hcross x (by simp [hx]) a (by simp)
        intro h
        subst x
        exact haNot hx
      have hmoveAux : ∀ l' : List α,
          (∀ x ∈ l', Commute (f x) (g a)) →
          (l'.map f).prod * g a = g a * (l'.map f).prod := by
        intro l' h
        induction l' with
        | nil => simp
        | cons b l' ihMove =>
            have hba : Commute (f b) (g a) := h b (by simp)
            have htail : ∀ x ∈ l', Commute (f x) (g a) := by
              intro x hx
              exact h x (by simp [hx])
            have hmoveTail := ihMove htail
            simp only [List.map_cons, List.prod_cons]
            calc
              (f b * (l'.map f).prod) * g a =
                  f b * ((l'.map f).prod * g a) := by rw [mul_assoc]
              _ = f b * (g a * (l'.map f).prod) := by rw [hmoveTail]
              _ = (f b * g a) * (l'.map f).prod := by rw [← mul_assoc]
              _ = (g a * f b) * (l'.map f).prod := by rw [hba.eq]
              _ = g a * (f b * (l'.map f).prod) := by rw [mul_assoc]
      have hmove := hmoveAux l hcrossHead
      have hih := ih (List.nodup_cons.mp hnodup).2 hcrossTail
      simp only [List.map_cons, List.prod_cons]
      calc
        (f a * (l.map f).prod) * (g a * (l.map g).prod) =
            f a * ((l.map f).prod * (g a * (l.map g).prod)) := by rw [mul_assoc]
        _ = f a * (((l.map f).prod * g a) * (l.map g).prod) := by
          congr 1
          exact (mul_assoc _ _ _).symm
        _ = f a * ((g a * (l.map f).prod) * (l.map g).prod) := by
          congr 1
          rw [hmove]
        _ = f a * (g a * ((l.map f).prod * (l.map g).prod)) := by
          congr 1
          exact mul_assoc _ _ _
        _ = (f a * g a) * ((l.map f).prod * (l.map g).prod) := by
          exact (mul_assoc _ _ _).symm
        _ = (f a * g a) * (l.map (fun x => f x * g x)).prod := by rw [hih]


end Reflection

end ArtinPrimitiveRoots.A2

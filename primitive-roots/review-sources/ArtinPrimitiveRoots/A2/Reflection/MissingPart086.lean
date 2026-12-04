import ArtinPrimitiveRoots.A2.Reflection.MissingPart067
import ArtinPrimitiveRoots.A2.Reflection.MissingPart080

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

lemma reflectionAux_rf_retained_sqf_norm_cut_finite (X : ℝ) (hX : 0 ≤ X) :
    {c : S.SqfExtIdeal | qI c.1 ≤ X}.Finite := by
  classical
  let extOfSqf : S.SqfExtIdeal → S.ExtIdeal := fun c => ⟨c.1, c.2.1⟩
  have hinj : Function.Injective extOfSqf := by
    intro c c' he
    apply Subtype.ext
    have h := congrArg (fun I : S.ExtIdeal => I.1) he
    exact h
  have hcut := a2_bridge_COUNT_finite S X hX
  have hpre : {c : S.SqfExtIdeal | idealNorm (extOfSqf c).1 ≤ X}.Finite :=
    hcut.1.preimage (f := extOfSqf) (fun _ _ _ _ he => hinj he)
  simpa [extOfSqf, idealNorm, qI] using hpre

lemma reflectionAux_rf_retained_frozen_cut_finite (h : S.ExtIdeal) (hh : IsPowerful h.1)
    (X : ℝ) (hX : 0 ≤ X) :
    {t : FrozenIndex R h | qI t.a.1 ≤ X ∧ qI t.n.1 ≤ X}.Finite := by
  classical
  let F0 : Type := {f : S.ExtIdeal // Squarefree f.1 ∧
    ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}
  letI : Finite F0 := reflectionAux_rf_squarefree_support_finite R h hh
  letI : Fintype F0 := Fintype.ofFinite F0
  let Active : Type := {f : F0 // activeFactor R h f.1}
  letI : Fintype Active := Subtype.fintype (fun f : F0 => activeFactor R h f.1)
  let Aset : Finset S.ExtIdeal := bridgeNormFinset S X
  let Nset : Finset S.ExtIdeal := bridgeNormFinset S X
  let hcut := a2_bridge_COUNT_finite S X hX
  let Aidx : Type := {a : S.ExtIdeal // a ∈ Aset}
  let Nidx : Type := {n : S.ExtIdeal // n ∈ Nset}
  letI : Fintype Aidx := Aset.finite_toSet.fintype
  letI : Fintype Nidx := Nset.finite_toSet.fintype
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  let Tcut : Type := {t : FrozenIndex R h // qI t.a.1 ≤ X ∧ qI t.n.1 ≤ X}
  let toIndex (t : Tcut) : Active × UnitSix S × Aidx × Nidx :=
    (⟨⟨t.1.f, ⟨t.1.active.1, t.1.active.2.1⟩⟩, t.1.active⟩,
      t.1.u,
      ⟨t.1.a, (hcut.2 t.1.a).2 (by simpa [qI, idealNorm] using t.2.1)⟩,
      ⟨t.1.n, (hcut.2 t.1.n).2 (by simpa [qI, idealNorm] using t.2.2)⟩)
  apply Finite.of_injective toIndex
  intro x y hxy
  rcases x with ⟨tx, hx⟩
  rcases y with ⟨ty, hy⟩
  apply Subtype.ext
  have hf : tx.f = ty.f := by
    have h := congrArg Prod.fst hxy
    exact congrArg (fun z : Active => z.1.1) h
  have hu : tx.u = ty.u := by
    exact congrArg Prod.fst (congrArg Prod.snd hxy)
  have ha : tx.a = ty.a := by
    have h := congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd hxy))
    exact congrArg Subtype.val h
  have hn : tx.n = ty.n := by
    have h := congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hxy))
    exact congrArg Subtype.val h
  cases tx with
  | mk fx ax nx ux factx numx copx =>
    cases ty with
    | mk fy ay ny uy facty numy copy =>
      have hfx : fx = fy := by simpa using hf
      subst fy
      have hax : ax = ay := by simpa using ha
      subst ay
      have hnx : nx = ny := by simpa using hn
      subst ny
      have hux : ux = uy := by simpa using hu
      subst uy
      rfl

lemma reflectionAux_rf_retained_c_dyad_decomp (qa qn R0 : ℝ)
    (hqa : 1 ≤ qa) (hqn : 1 ≤ qn) (hR0 : 0 ≤ R0)
    (g : S.SqfExtIdeal → ℂ) :
    (∑' c : S.SqfExtIdeal,
      if qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0) =
      ∑ k ∈ Finset.range (Nat.log 2 ⌊R0⌋₊ + 1),
        ∑' c : S.SqfExtIdeal,
          if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧ qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
              qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0 := by
  classical
  have hCfinite := reflectionAux_rf_retained_sqf_norm_cut_finite (S := S) R0 hR0
  let Cset : Finset S.SqfExtIdeal := hCfinite.toFinset
  have hCmem (c : S.SqfExtIdeal) : c ∈ Cset ↔ qI c.1 ≤ R0 := by
    exact Set.Finite.mem_toFinset hCfinite
  let dyad (c : S.SqfExtIdeal) : ℕ := Nat.log 2 (Ideal.absNorm c.1)
  let N : ℕ := Nat.log 2 ⌊R0⌋₊
  let G (c : S.SqfExtIdeal) : ℂ :=
    if qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0
  have hzero (c : S.SqfExtIdeal) (hc : c ∉ Cset) : G c = 0 := by
    by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
    · have hqc : qI c.1 ≤ R0 :=
        (reflectionAux_rf_retained_cutoff_components qa (qI c.1) qn R0 hqa
          (reflectionAux_rf_retained_qI_ge_one c.1 (by simpa using c.2.1.1)) hqn hQ).2.1
      exact (hc ((hCmem c).2 hqc)).elim
    · simp [G, hQ]
  have hmaps : (Cset : Set S.SqfExtIdeal).MapsTo dyad (Finset.range (N + 1)) := by
    intro c hc
    simp only [Finset.mem_coe, Finset.mem_range]
    have hq : qI c.1 ≤ R0 := (hCmem c).1 hc
    have hn : Ideal.absNorm c.1 ≤ ⌊R0⌋₊ := by
      apply (Nat.le_floor_iff hR0).2
      simpa [qI] using hq
    dsimp [N, dyad]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hn)
  have hdecomp :
      (∑ c ∈ Cset, G c) =
        ∑ k ∈ Finset.range (N + 1), ∑ c ∈ Cset with dyad c = k, G c := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hdyadShell (c : S.SqfExtIdeal) (k : ℕ) :
      (dyad c = k) ↔
        ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧ qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hI : c.1 ≠ ⊥ := by
      simpa [Ideal.zero_eq_bot] using c.2.1.1
    have hn : Ideal.absNorm c.1 ≠ 0 := by
      exact Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨c.1, mem_nonZeroDivisors_iff_ne_zero.mpr
          (by simpa [Ideal.zero_eq_bot] using hI)⟩)
    constructor
    · intro hk
      have hb := reflectionAux_rf_sqf_norm_dyad_bounds (S := S) c
      dsimp [dyad] at hk
      rw [hk] at hb
      constructor
      · simpa [qI] using hb.1
      · calc
          qI c.1 < ((2 ^ (k + 1) : ℕ) : ℝ) := by simpa [qI] using hb.2
          _ = 2 * ((2 ^ k : ℕ) : ℝ) := by
            norm_cast
            rw [pow_succ]
            ring
    · intro hs
      have hs1 : ((2 ^ k : ℕ) : ℝ) ≤ (Ideal.absNorm c.1 : ℝ) := by
        simpa [qI] using hs.1
      have hs2 : (Ideal.absNorm c.1 : ℝ) <
          ((2 ^ k * 2 : ℕ) : ℝ) := by
        simpa [qI, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hs.2
      have hsNat : 2 ^ k ≤ Ideal.absNorm c.1 ∧
          Ideal.absNorm c.1 < 2 ^ (k + 1) := by
        constructor
        · exact_mod_cast hs1
        · simpa [Nat.pow_succ, mul_comm] using (show
            Ideal.absNorm c.1 < 2 ^ k * 2 by exact_mod_cast hs2)
      simpa [dyad] using
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, hn⟩)).2 hsNat
  calc
    (∑' c : S.SqfExtIdeal, G c) = ∑ c ∈ Cset, G c := tsum_eq_sum hzero
    _ = ∑ k ∈ Finset.range (N + 1), ∑ c ∈ Cset with dyad c = k, G c := hdecomp
    _ = ∑ k ∈ Finset.range (N + 1),
          ∑' c : S.SqfExtIdeal,
            if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧ qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hzeroShell (c : S.SqfExtIdeal)
          (hc : c ∉ Cset) :
          (if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
              qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
              qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0) = 0 := by
        by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
        · have hqc : qI c.1 ≤ R0 :=
            (reflectionAux_rf_retained_cutoff_components qa (qI c.1) qn R0 hqa
              (reflectionAux_rf_retained_qI_ge_one c.1 (by simpa using c.2.1.1)) hqn hQ).2.1
          exact (hc ((hCmem c).2 hqc)).elim
        · simp [hQ]
      have hfiber :=
        (tsum_eq_sum hzeroShell :
          (∑' c : S.SqfExtIdeal,
            if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0) =
          ∑ c ∈ Cset,
            if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0)
      rw [Finset.sum_filter]
      calc
        (∑ c ∈ Cset, if dyad c = k then G c else 0) =
            ∑ c ∈ Cset,
              if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                  qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0 := by
          apply Finset.sum_congr rfl
          intro c hc
          by_cases hdyad : dyad c = k
          · have hs := (hdyadShell c k).1 hdyad
            by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
            · have hcond : ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                    qa * qI c.1 * qn ^ 3 ≤ R0 := ⟨hs.1, hs.2, hQ⟩
              rw [if_pos hdyad, if_pos hcond]
              simp [G, hQ]
            · have hnotcond : ¬ (((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                    qa * qI c.1 * qn ^ 3 ≤ R0) := by
                intro h
                exact hQ h.2.2
              rw [if_pos hdyad, if_neg hnotcond]
              simp [G, hQ]
          · have hs : ¬ (((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ)) := by
              intro hs
              exact hdyad ((hdyadShell c k).2 hs)
            by_cases hQ : qa * qI c.1 * qn ^ 3 ≤ R0
            · have hnotcond : ¬ (((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                    qa * qI c.1 * qn ^ 3 ≤ R0) := by
                intro h
                exact hs ⟨h.1, h.2.1⟩
              rw [if_neg hdyad, if_neg hnotcond]
            · rw [if_neg hdyad]
              simp [G, hQ]
        _ = ∑' c : S.SqfExtIdeal,
              if ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
                  qI c.1 < 2 * ((2 ^ k : ℕ) : ℝ) ∧
                  qa * qI c.1 * qn ^ 3 ≤ R0 then g c else 0 := hfiber.symm


end FinalSourceClauses

end ArtinPrimitiveRoots.A2

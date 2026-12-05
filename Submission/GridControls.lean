import Submission.UnitDistanceStatement
import Submission.Survival

namespace GridRefinement
open UnitDistanceGrid

/-- The universal, pointwise gauges of the residual. Velocities are scaled
by a common factor and then receive a position-dependent correction.
The log derivatives receive a position-dependent scalar correction. -/
theorem pointwise_gauge_classification {F : Type*} [Field F] [CharZero F]
    (V : F × F → F × F) (S : F × F → F) :
    (∀ p r : F × F, ∀ R : F,
      2 * dot (p-r) (V p-V r) = R * (S p-S r)) ↔
    ∃ t : F × F, ∃ ω β : F, (∀ p, V p = t + ω • J p) ∧ (∀ p, S p = β) := by
  constructor
  · intro h
    have hd (p r : F × F) : dot (p-r) (V p-V r) = 0 := by
      have h0 := h p r 0
      simp only [zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hs (p : F × F) : S p = S 0 := by
      have h1 := h p 0 1
      rw [hd, mul_zero, one_mul] at h1
      exact sub_eq_zero.mp h1.symm
    let e : F × F := (1,0)
    let f : F × F := (0,1)
    have he := hd e 0
    have hf := hd f 0
    have hef := hd e f
    simp [e, f, dot] at he hf hef
    refine ⟨V 0, (V e).2 - (V 0).2, S 0, ?_, hs⟩
    intro p
    have hp := hd p 0
    have hpe := hd p e
    have hpf := hd p f
    simp [e, f, dot] at hp hpe hpf
    have he' : (V e).1 = (V 0).1 := by simpa [e] using sub_eq_zero.mp he
    have hf' : (V f).2 = (V 0).2 := by simpa [f] using sub_eq_zero.mp hf
    have hcross : (V f).1 = (V 0).1 - ((V e).2 - (V 0).2) := by
      dsimp [e,f] at he' hf' ⊢
      linear_combination -hef + he' + hf'
    apply Prod.ext
    · change (V p).1 = (V 0).1 + ((V e).2-(V 0).2) * (-p.2)
      dsimp [e,f] at he' hf' hcross ⊢
      rw [he'] at hpe
      linear_combination hp - hpe
    · change (V p).2 = (V 0).2 + ((V e).2-(V 0).2) * p.1
      dsimp [e,f] at he' hf' hcross ⊢
      rw [hf', hcross] at hpf
      linear_combination hp - hpf
  · rintro ⟨t, ω, β, hv, hs⟩ p r R
    rw [hv p, hv r, hs p, hs r]
    simp [dot, J]
    ring

/-- A pointwise map at fixed positions that multiplies every residual by
`c` must scale both kinds of data by `c` and add precisely a translation,
an infinitesimal rotation, and a constant log shift. -/
theorem pointwise_residual_symmetry {F : Type*} [Field F] [CharZero F]
    (c : F) (V : (F × F) → (F × F) → (F × F)) (S : (F × F) → F → F) :
    (∀ (p r u v : F × F) (a b R : F),
      2 * dot (p-r) (V p u-V r v) - R * (S p a-S r b) =
        c * (2 * dot (p-r) (u-v) - R * (a-b))) ↔
    ∃ (t : F × F) (ω β : F),
      (∀ p u, V p u = c • u + (t + ω • J p)) ∧
      (∀ p a, S p a = c * a + β) := by
  constructor
  · intro h
    have hzero (p r : F × F) (R : F) :
        2 * dot (p-r) (V p 0-V r 0) = R * (S p 0-S r 0) := by
      have he := h p r 0 0 0 0 R
      simp [dot] at he
      exact sub_eq_zero.mp (by simpa [dot] using he)
    obtain ⟨t, ω, β, hv, hs⟩ :=
      (pointwise_gauge_classification (fun p => V p 0) (fun p => S p 0)).mp hzero
    have huv (p r u : F × F) :
        dot (p-r) (V p u-V p 0) = c * dot (p-r) u := by
      have he := h p r u 0 0 0 0
      have hz := hzero p r 0
      simp [dot] at he hz ⊢
      linear_combination he/2 - hz
    refine ⟨t, ω, β, ?_, ?_⟩
    · intro p u
      rw [← hv]
      have hx := huv p (p-(1,0)) u
      have hy := huv p (p-(0,1)) u
      rw [sub_sub_cancel] at hx hy
      simp [dot] at hx hy
      apply Prod.ext
      · change (V p u).1 = c * u.1 + (V p 0).1
        exact eq_add_of_sub_eq hx
      · change (V p u).2 = c * u.2 + (V p 0).2
        exact eq_add_of_sub_eq hy
    · intro p a
      have he := h p p 0 0 a 0 1
      simp [dot] at he
      rw [hs p] at he
      linear_combination -he
  · rintro ⟨t, ω, β, hv, hs⟩ p r u v a b R
    simp only [hv, hs]
    simp [dot, J]
    ring

section AnchorData

variable {F : Type*} [Field F]

/-- The seven free coordinates on the normalized four-anchor slice. -/
def normalizedVelocity (v : F × F) (x : Fin 7 → F) : Fin 4 → F × F :=
  ![0, v, (x 0,x 1), (x 2,x 3)]

def normalizedLog (x : Fin 7 → F) : Fin 4 → F :=
  ![0, x 4, x 5, x 6]

/-- Fields containing a gauge representative and the anchor positions also
contain each free coordinate of the normalized slice. -/
theorem normalized_data_recovered (K : Subfield F) (x : Fin 7 → F)
    (r : Fin 4 → F × F) (hr : ∀ j, (r j).1 ∈ K ∧ (r j).2 ∈ K)
    (c ω β : F) (t : F × F) (hc : c ≠ 0) :
    let v := r 1 - r 0
    let W := fun j => UnitDistanceGrid.gauge c ω t (r j) (normalizedVelocity v x j)
    dot v v ≠ 0 →
    (∀ j, (W j).1 ∈ K ∧ (W j).2 ∈ K ∧ c * (normalizedLog x j - β) ∈ K) →
    ∀ i, x i ∈ K := by
  intro v W hv hdata
  let U := normalizedVelocity v x
  have hwx (j : Fin 4) :
      (W j).1 = c * ((U j).1 - t.1 + ω * (r j).2) := by
    simp [W, U, UnitDistanceGrid.gauge, J]
  have hwy (j : Fin 4) :
      (W j).2 = c * ((U j).2 - t.2 - ω * (r j).1) := by
    simp [W, U, UnitDistanceGrid.gauge, J]
  have hx (j : Fin 4) : (W j).1 - (W 0).1 =
      c * (U j).1 + c * ω * ((r j).2 - (r 0).2) := by
    rw [hwx, hwx]
    simp [U, normalizedVelocity]
    ring
  have hy (j : Fin 4) : (W j).2 - (W 0).2 =
      c * (U j).2 - c * ω * ((r j).1 - (r 0).1) := by
    rw [hwy, hwy]
    simp [U, normalizedVelocity]
    ring
  have ha := hx 1
  have hb := hy 1
  change (W 1).1 - (W 0).1 = c * v.1 + c * ω * v.2 at ha
  change (W 1).2 - (W 0).2 = c * v.2 - c * ω * v.1 at hb
  have hvx : v.1 ∈ K := K.sub_mem (hr 1).1 (hr 0).1
  have hvy : v.2 ∈ K := K.sub_mem (hr 1).2 (hr 0).2
  have hnorm : dot v v ∈ K := K.add_mem (K.mul_mem hvx hvx) (K.mul_mem hvy hvy)
  have hdx := K.sub_mem (hdata 1).1 (hdata 0).1
  have hdy := K.sub_mem (hdata 1).2.1 (hdata 0).2.1
  have hcK : c ∈ K := by
    have he : ((W 1).1-(W 0).1)*v.1 + ((W 1).2-(W 0).2)*v.2 = c * dot v v := by
      rw [ha, hb]
      unfold dot
      ring
    have h := he ▸ K.add_mem (K.mul_mem hdx hvx) (K.mul_mem hdy hvy)
    have hm := K.div_mem h hnorm
    rwa [mul_div_cancel_right₀ _ hv] at hm
  have hωK : c * ω ∈ K := by
    have he : ((W 1).1-(W 0).1)*v.2 - ((W 1).2-(W 0).2)*v.1 = c * ω * dot v v := by
      rw [ha, hb]
      unfold dot
      ring
    have h := he ▸ K.sub_mem (K.mul_mem hdx hvy) (K.mul_mem hdy hvx)
    have hm := K.div_mem h hnorm
    rwa [mul_div_cancel_right₀ _ hv] at hm
  have hUx (j : Fin 4) : (U j).1 ∈ K := by
    have h := K.sub_mem (K.sub_mem (hdata j).1 (hdata 0).1)
      (K.mul_mem hωK (K.sub_mem (hr j).2 (hr 0).2))
    rw [hx, add_sub_cancel_right] at h
    have hm := K.div_mem h hcK
    rwa [mul_comm c, mul_div_cancel_right₀ _ hc] at hm
  have hUy (j : Fin 4) : (U j).2 ∈ K := by
    have h := K.add_mem (K.sub_mem (hdata j).2.1 (hdata 0).2.1)
      (K.mul_mem hωK (K.sub_mem (hr j).1 (hr 0).1))
    rw [hy, sub_add_cancel] at h
    have hm := K.div_mem h hcK
    rwa [mul_comm c, mul_div_cancel_right₀ _ hc] at hm
  have hT (j : Fin 4) : normalizedLog x j ∈ K := by
    have h := K.sub_mem (hdata j).2.2 (hdata 0).2.2
    have he : c * (normalizedLog x j - β) - c * (normalizedLog x 0 - β) =
        c * normalizedLog x j := by simp [normalizedLog]; ring
    rw [he] at h
    have hm := K.div_mem h hcK
    rwa [mul_comm c, mul_div_cancel_right₀ _ hc] at hm
  intro i
  fin_cases i
  · exact hUx 2
  · exact hUy 2
  · exact hUx 3
  · exact hUy 3
  · exact hT 1
  · exact hT 2
  · exact hT 3

/-- Seven algebraically independent slice coordinates cannot all be encoded
by fewer than seven generators, even allowing algebraic extensions. -/
theorem seven_generators_necessary {q : ℕ} (B : Subfield F) (x : Fin 7 → F)
    (hx : AlgebraicIndependent B x) (g : Fin q → F)
    (h : ∀ i, x i ∈ algebraicClosure (Generated B g) F) : 7 ≤ q := by
  by_contra! hq
  let v : Fin 7 × Fin 1 → F := fun j => x j.1
  have hv : AlgebraicIndependent B v :=
    hx.comp Prod.fst (fun a b he => Prod.ext he (Subsingleton.elim a.2 b.2))
  obtain ⟨i, hi⟩ := OAI.UnitDistanceSurvival.survives_algebraic_closure v hv g
    (by simpa only [Fintype.card_fin] using hq)
  exact hi.transcendental 0 (show IsAlgebraic (algebraicClosure (Generated B g) F) (x i) from
    isAlgebraic_algebraMap (⟨x i, h i⟩ : algebraicClosure (Generated B g) F))

end AnchorData
end GridRefinement

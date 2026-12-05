import Record.OneNinthJointChoice

namespace OAI.QuantitativeVanDerWaerden

open Filter

/-- The one-ninth outer coloring and shared ambient flip assignment combine
into a Boolean coloring that avoids every progression in the designated
source-dilation affine family. This is a restricted block statement: it does
not assert avoidance for all nonzero cyclic progressions. -/
theorem eventually_oneNinth_affineProgressions_avoided :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ C : CyclicGroup s.q s.D → Bool,
        ∀ ad ∈ CyclicColoring.affineProgressions s.q s.D
          (oneNinthSourceDilation k) k,
          ¬ ∀ j : Fin k, C (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2) = C ad.1 := by
  filter_upwards [eventually_oneNinth_joint_ambient_choice,
    Filter.eventually_ge_atTop (64 : ℕ)] with k hchoice hk64
  intro s
  obtain ⟨o, ξ, hξavoid, hhigh, hrichAvoid, _hdichotomy⟩ := hchoice s
  have hU : 0 < oneNinthSourceUniformCount s := by
    dsimp [oneNinthSourceUniformCount]
    have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
    exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k)
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (dilation (shortRunCodeScale k) k) x
  let C : CyclicGroup s.q s.D → Bool := fun x =>
    Bool.xor
      (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU x))
      (ξ (globalKeyOf rawKey x))
  refine ⟨C, fun ad had hmono => ?_⟩
  let target : Bool := C ad.1
  have hevent : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k =>
        (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)),
          globalKeyOf rawKey (ad.1 + i.val • ad.2))) target := by
    rw [SparsePerturbation.mem_targetEvent]
    intro i
    change Bool.xor
      (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)))
      (ξ (globalKeyOf rawKey (ad.1 + i.val • ad.2))) = target
    have hi := hmono i
    change Bool.xor
      (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)))
      (ξ (globalKeyOf rawKey (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2))) =
        C ad.1 at hi
    simpa [C, target, nsmul_eq_mul] using hi
  exact (oneNinth_joint_choice_excludes_mono s hk64 o had ξ hξavoid hhigh
    hrichAvoid target hevent).elim

/-- The same chosen coloring excludes every non-rich nonzero progression,
not just progressions known affine in advance: the outer dichotomy forces
any non-rich progression into the affine family. The rich case remains open
for the separate rank-dependent signature estimate. -/
theorem eventually_oneNinth_nonrichProgressions_avoided :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s,
      ∃ C : CyclicGroup s.q s.D → Bool,
        (∀ ad ∈ SparsePerturbation.nonzeroProgressions (s.q ^ s.D),
          (¬ ∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
            o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
              (oneNinthSourceUniformCount s) (by
                have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
                exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k))
              ad.1 ad.2 j) = b).card) →
          ¬ ∀ j : Fin k, C (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2) = C ad.1) := by
  filter_upwards [eventually_oneNinth_joint_ambient_choice,
    Filter.eventually_ge_atTop (64 : ℕ)] with k hchoice hk64
  intro s
  obtain ⟨o, ξ, hξavoid, hhigh, hrichAvoid, _hNoRepeatFalse, _hNoRepeatTrue,
    hdichotomy⟩ := hchoice s
  have hU : 0 < oneNinthSourceUniformCount s := by
    dsimp [oneNinthSourceUniformCount]
    have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
    exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k)
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D (dilation (shortRunCodeScale k) k) x
  let C : CyclicGroup s.q s.D → Bool := fun x =>
    Bool.xor
      (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU x))
      (ξ (globalKeyOf rawKey x))
  refine ⟨o, C, ?_⟩
  intro (ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D) had hnonrich hmono
  have hnotrich : ¬ (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) (by
          have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
          exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k))
        ad.1 ad.2 j) = b).card) := hnonrich
  obtain hrich | ⟨A, B, hAB⟩ := hdichotomy ad.1 ad.2
  · exact (hnotrich (by simpa [oneNinthFullLabelWord] using hrich)).elim
  · have hadAffine : ad ∈ CyclicColoring.affineProgressions s.q s.D
        (oneNinthSourceDilation k) k := by
      rw [CyclicColoring.mem_affineProgressions]
      exact ⟨(SparsePerturbation.mem_nonzeroProgressions ad).mp had, A, B, hAB⟩
    let target : Bool := C ad.1
    have hevent : ξ ∈ SparsePerturbation.targetEvent
        (fun i : Fin k =>
          (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
            (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)),
            globalKeyOf rawKey (ad.1 + i.val • ad.2))) target := by
      rw [SparsePerturbation.mem_targetEvent]
      intro i
      change Bool.xor
        (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)))
        (ξ (globalKeyOf rawKey (ad.1 + i.val • ad.2))) = target
      have hi := hmono i
      change Bool.xor
        (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s) hU
          (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)))
        (ξ (globalKeyOf rawKey (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2))) =
          C ad.1 at hi
      simpa [C, target, nsmul_eq_mul] using hi
    exact (oneNinth_joint_choice_excludes_mono s hk64 o hadAffine ξ
      hξavoid hhigh hrichAvoid target hevent).elim

end OAI.QuantitativeVanDerWaerden

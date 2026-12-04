import OAI.Probability.MatroidProphet.Gluing
import OAI.Probability.MatroidProphet.SeedLaw

/-! Parameterization of the trusted model and the lossless OpenAI simulation.
No fixed-vector guarantee at the record constant is assumed as an axiom. -/

namespace OAI.MatroidProphet
open MeasureTheory ProbabilityTheory

def OneSampleAtAnySeed.{u} (c : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), IsProbabilityMeasure ν ∧
    ∃ (A : OnlineRule n bits), Feasible M A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (S V : Ω → Weights n) (R : Ω → Seed bits),
        Measurable S → Measurable V → Measurable R →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ S ω e) →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ V ω e) →
        iIndepFun (pairedCoordinates S V) μ →
        (∀ e, Measure.map (fun ω => S ω e) μ = Measure.map (fun ω => V ω e) μ) →
        IndepFun (fun ω => (S ω, V ω)) R μ →
        Measure.map R μ = ν →
        Integrable (fun ω => optimum M (V ω)) μ →
        ∀ (π : Ω → ArrivalOrder n), Measurable π →
          Integrable (fun ω => reward A (R ω) (S ω) (V ω) (π ω)) μ ∧
          c * (∫ ω, optimum M (V ω) ∂μ) ≤
            ∫ ω, reward A (R ω) (S ω) (V ω) (π ω) ∂μ

/-- The exact leaderboard output uses the prescribed number of independent fair seed bits. -/
def OneSampleAt.{u} (c : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 47 * n + 27 ∧
      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧
    ∃ (A : OnlineRule n bits), Feasible M A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (S V : Ω → Weights n) (R : Ω → Seed bits),
        Measurable S → Measurable V → Measurable R →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ S ω e) →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ V ω e) →
        iIndepFun (pairedCoordinates S V) μ →
        (∀ e, Measure.map (fun ω => S ω e) μ = Measure.map (fun ω => V ω e) μ) →
        IndepFun (fun ω => (S ω, V ω)) R μ →
        Measure.map R μ = ν →
        Integrable (fun ω => optimum M (V ω)) μ →
        ∀ (π : Ω → ArrivalOrder n), Measurable π →
          Integrable (fun ω => reward A (R ω) (S ω) (V ω) (π ω)) μ ∧
          c * (∫ ω, optimum M (V ω) ∂μ) ≤
            ∫ ω, reward A (R ω) (S ω) (V ω) (π ω) ∂μ

/-- Comparator compatibility at the original coefficient, without fixing a seed law. -/
theorem oneSampleAtAnySeed_upstream.{u} :
    OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u} := rfl

/-- Forgetting the exact serialization constraints recovers the trusted general-seed interface. -/
theorem oneSampleAt_forget_seed_spec.{u} {c : ℝ} (h : OneSampleAt.{u} c) :
    OneSampleAtAnySeed.{u} c := by
  intro n M hM
  obtain ⟨bits, ν, _hbits, _hfair, hν, A, hA, hbound⟩ := h n M hM
  exact ⟨bits, ν, hν, A, hA, hbound⟩

/-- The universal fixed-vector inequality for the exact record seed. Its seed law is the
product law of independent fair bits (not an arbitrary probability measure), and the permutation
minimum is inside the seed expectation. -/
def FixedVectorAt (c : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 47 * n + 27 ∧
      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧
    ∃ (A : HiddenRule n bits),
      (∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        ∀ (r : Seed bits) (π : ArrivalOrder n) (t : ℕ),
          M.Indep (hiddenAcceptedThrough A r w π t : Set (Fin n))) ∧
      ∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        c * optimum M w ≤ ∫ r, hiddenWorstReward A w r ∂ν

/-- The OpenAI reduction works unchanged at any coefficient. -/
theorem oneSampleAt_of_fixedVectorAt.{u} {c : ℝ} (hh : FixedVectorAt c) : OneSampleAt.{u} c := by
  intro n M hM
  obtain ⟨bits, ν, hbits, hνfair, hν, A, hA, hbound⟩ := hh n M hM
  letI := hν
  refine ⟨bits, ν, hbits, hνfair, hν, sampleSimulation A,
    sampleSimulation_feasible M A hA, ?_⟩
  intro Ω mΩ μ hμ S V R hS hV hR hSN hVN hi hlaw hseed hRlaw hopt π hπ
  exact oneSample_of_hidden M A ν c hA hbound μ S V R hS hV hR hSN hVN hi hlaw hseed hRlaw hopt π hπ

end OAI.MatroidProphet

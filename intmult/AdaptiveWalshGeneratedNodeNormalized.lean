/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSharedPencil

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot KernelPass Matrix
open OAI.LinearAlgebra.FiniteFourier

/-- The independent label and shift rows of the generated rectangle film. -/
abbrev WalshGeneratedRows (k h : ℕ) := WalshFilmLabel k → WalshGeneratedBank k h

/-- Apply an outer pass separately at each generated label and shift. -/
noncomputable def walshGeneratedOuter {k h : ℕ} (p : Plan (WalshGeneratedAxes k) 1 1)
    (x : WalshGeneratedRows k h) : WalshGeneratedRows k h :=
  fun w b => oneRow (p.eval h) *ᵥ x w b

/-- The repaired core is the ordered query product, in the ordinary coordinates of
one row. The sign product arises from the generated solve, not from a template. -/
theorem walshGeneratedRepairedCore_kernel {k h : ℕ} (x : WalshGeneratedBank k h)
    (b : Fin (walshShiftCount k)) :
    walshGeneratedRepairedCore x b =
      (Plan.walshMatrix (WalshGeneratedAxes k) h *
        diagonal (fun a => ∏ j : Fin (walshQueryCount k),
          (-1 : ℚ) ^ (walshGeneratedNodeSign a j).val) *
        Plan.walshMatrix (WalshGeneratedAxes k) h) *ᵥ x b := by
  let F := Plan.walshMatrix (WalshGeneratedAxes k) h
  let D := diagonal (fun a : Addr (WalshGeneratedAxes k) h => ∏ j : Fin (walshQueryCount k),
    (-1 : ℚ) ^ (walshGeneratedNodeSign (k := k) a j).val)
  have freq : F *ᵥ walshGeneratedRepairedCore x b = D *ᵥ (F *ᵥ x b) := by
    funext a
    rw [Matrix.mulVec_diagonal]
    exact walshGeneratedRepairedCore_frequency x b a
  calc
    _ = F *ᵥ (F *ᵥ walshGeneratedRepairedCore x b) := by
      rw [Matrix.mulVec_mulVec, Plan.walshMatrix_mul_self, Matrix.one_mulVec]
    _ = _ := by rw [freq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

private abbrev u (k : ℕ) := 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k

set_option maxHeartbeats 3000000 in
/-- Actual zero-child endpoint plans normalize the generated repair on every
independent label/shift row and every paired-column width. -/
theorem walshGeneratedOuter_normalizes (k : ℕ) :
    ∃ front back : Plan (WalshGeneratedAxes k) 1 1,
      front.calls = 0 ∧ back.calls = 0 ∧
      Implements front (BinaryQuery.chirp (walshQueryCount k) (u k)) ∧
      Implements back (pushAddress (BinaryQuery.swapHalves (walshQueryCount k) (u k)) *
        BinaryQuery.chirp (walshQueryCount k) (u k)) ∧
      ∀ (h : ℕ) (x : WalshGeneratedRows k h),
        walshGeneratedOuter back (fun w => walshGeneratedRepairedCore (walshGeneratedOuter front x w)) =
          fun w => walshCheckSample (x w) := by
  obtain ⟨front, back, fc, bc, hf, hb⟩ := BinaryQuery.outer_passes (walshQueryCount k) (u k)
  refine ⟨front, back, fc, bc, hf, hb, ?_⟩
  intro h x
  let F := Plan.walshMatrix (WalshGeneratedAxes k) h
  let D := diagonal (fun a : Addr (WalshGeneratedAxes k) h => ∏ j : Fin (walshQueryCount k),
    (-1 : ℚ) ^ (walshGeneratedNodeSign (k := k) a j).val)
  let M := F * D * F
  have middle : M.map (algebraMap ℚ ℂ) =
      lift h (List.ofFn (BinaryQuery.query (m := walshQueryCount k) (u := u k))).prod := by
    simpa only [M, F, D, walshGeneratedNodeSign, Finset.sum_apply] using
      BinaryQuery.product_kernel (walshQueryCount k) (u k) h
  have odd : walshQueryCount k ≡ 1 [MOD 2] := walshQueryCount_mod_two k
  have mapped : (oneRow (back.eval h) * M * oneRow (front.eval h)).map (algebraMap ℚ ℂ) =
      F.map (algebraMap ℚ ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, hb h, hf h, middle, ← lift_mul, ← lift_mul,
      ← BinaryQuery.recover odd, BinaryQuery.lift_walsh]
  have outer : oneRow (back.eval h) * M * oneRow (front.eval h) = F := by
    ext a b
    exact (algebraMap ℚ ℂ).injective (congrFun (congrFun mapped a) b)
  funext w b
  simp only [walshGeneratedOuter, walshGeneratedRepairedCore_kernel, Matrix.mulVec_mulVec]
  change (oneRow (back.eval h) * (M * oneRow (front.eval h))) *ᵥ x w b = _
  rw [← mul_assoc, outer]
  rfl

/-- The saved-source schedule with the shared rectangle-film predictor at
all predictor sites, including the weighted moment input to both inverse legs. -/
noncomputable def walshGeneratedFilmRepairedCore {k h : ℕ} (x : WalshGeneratedRows k h) :
    WalshGeneratedRows k h :=
  let px := walshFilmPredictor x
  let p3x := walshFilmPredictor (walshFilmPredictor px)
  let leg := fun s w => walshGeneratedInverseLegWithImage s (x w) (px w)
  let pLeg := walshFilmPredictor (leg false)
  fun w b a => px w b a + (-(2 : ℚ)⁻¹ * (p3x w b a + (-1 : ℚ) * px w b a) +
    ((-1 : ℚ) * pLeg w b a + leg true w b a))

theorem walshGeneratedFilmRepairedCore_eq {k h : ℕ} (x : WalshGeneratedRows k h)
    (w : WalshFilmLabel k) :
    walshGeneratedFilmRepairedCore x w = walshGeneratedRepairedCore (x w) := by
  funext b a
  simp only [walshGeneratedFilmRepairedCore, walshFilmPredictor_eq]
  rfl

/-- Normalized node identity for the actual generated label/shift rows with
shared predictor film. Physical packet padding, headers, and parked decks
are not encoded by `WalshGeneratedRows`; this is the live-row identity. -/
theorem walshGeneratedFilmNode_normalized (k : ℕ) :
    ∃ front back : Plan (WalshGeneratedAxes k) 1 1,
      front.calls = 0 ∧ back.calls = 0 ∧
      Implements front (BinaryQuery.chirp (walshQueryCount k) (u k)) ∧
      Implements back (pushAddress (BinaryQuery.swapHalves (walshQueryCount k) (u k)) *
        BinaryQuery.chirp (walshQueryCount k) (u k)) ∧
      ∀ (h : ℕ) (x : WalshGeneratedRows k h),
        walshGeneratedOuter back (walshGeneratedFilmRepairedCore (walshGeneratedOuter front x)) =
          fun w => walshCheckSample (x w) := by
  obtain ⟨front, back, fc, bc, hf, hb, normalize⟩ := walshGeneratedOuter_normalizes k
  refine ⟨front, back, fc, bc, hf, hb, fun h x => ?_⟩
  have e : walshGeneratedFilmRepairedCore (walshGeneratedOuter front x) =
      fun w => walshGeneratedRepairedCore (walshGeneratedOuter front x w) :=
    funext (walshGeneratedFilmRepairedCore_eq _)
  rw [e, normalize]

#print axioms walshGeneratedRepairedCore_kernel
#print axioms walshGeneratedOuter_normalizes
#print axioms walshGeneratedFilmRepairedCore_eq
#print axioms walshGeneratedFilmNode_normalized

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

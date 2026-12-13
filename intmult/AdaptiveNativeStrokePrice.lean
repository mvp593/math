/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMeter

/-! General `Score.Tariff` composition for the price layer.

All cutoffs, parameters, scores and packet lists are variables.  Concatenating
two actual child lists for the *same* score and the *same* parameter gives a
tariff for the pointwise `++` list: the spend degree is the maximum of the two
degrees and its constant is their sum, while the peak degree/constant are both
maxima.  The empty list has the nil tariff, and induction (`Tariff.appendList`)
therefore composes any finite family of layers, in particular five layers. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {A : Score (WidePacket cutoff)}
  {s t : Stroke A → List Packet}

private theorem strokePrice_pow_mono {b : ℝ} (hb : 1 ≤ b) {i j : ℕ} (hij : i ≤ j) :
    b ^ i ≤ b ^ j :=
  pow_le_pow_right₀ hb hij

private theorem strokePrice_spend_mono {K K' b θ μ : ℝ} {i j : ℕ}
    (hb : 0 ≤ b) (hK : K ≤ K') (hpow : b ^ i ≤ b ^ j) (hK' : 0 ≤ K')
    (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) :
    K * b ^ i * θ * μ ≤ K' * b ^ j * θ * μ := by
  have h1 : K * b ^ i ≤ K' * b ^ j :=
    mul_le_mul hK hpow (pow_nonneg hb i) hK'
  have h2 : K * b ^ i * θ ≤ K' * b ^ j * θ :=
    mul_le_mul h1 le_rfl hθ (mul_nonneg hK' (pow_nonneg hb j))
  exact mul_le_mul h2 le_rfl hμ
    (mul_nonneg (mul_nonneg hK' (pow_nonneg hb j)) hθ)

/-- The empty child list is priced at every score and parameter. -/
theorem tariff_nil : A.Tariff parameter (fun _ => ([] : List Packet)) where
  contract := by intro u q hq; simp at hq
  spend := ⟨0, 0, le_rfl, by intro u; simp⟩
  peak := ⟨0, 1, le_rfl, by intro u q hq; simp at hq⟩

/-- Length of a pointwise append is the sum of the actual lengths. -/
theorem tariff_append_length (u : Stroke A) :
    ((fun v => s v ++ t v) u).length = (s u).length + (t u).length :=
  List.length_append

/-- Mass of a pointwise append is the sum of the actual masses. -/
theorem tariff_append_mass (u : Stroke A) :
    (((fun v => s v ++ t v) u).map mass).sum =
      ((s u).map mass).sum + ((t u).map mass).sum := by
  simp [List.map_append, List.sum_append]

/-- Append two tariffs for the same score and parameter.

The combined spend uses degree `max d₁ d₂` and constant `K₁ + K₂`; the
combined peak uses degree `max e₁ e₂` and constant `max L₁ L₂`, all forced
by the (≥ 1) log-width factor and the nonnegativity of `frameTheta`/mass. -/
theorem Tariff.append (hs : A.Tariff parameter s) (ht : A.Tariff parameter t) :
    A.Tariff parameter (fun u => s u ++ t u) where
  contract := by
    intro u q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hs.contract u q hq
    · exact ht.contract u q hq
  spend := by
    obtain ⟨d₁, K₁, hK₁, h₁⟩ := hs.spend
    obtain ⟨d₂, K₂, hK₂, h₂⟩ := ht.spend
    refine ⟨max d₁ d₂, K₁ + K₂, add_nonneg hK₁ hK₂, ?_⟩
    intro u
    have hb : (1 : ℝ) ≤ 2 + packetLogWidth u.i.val := by
      linarith [packetLogWidth_ge_one u.i.val]
    have hθ : (0 : ℝ) ≤ NativeLedger.frameTheta parameter u.i.val.n :=
      NativeLedger.frameTheta_nonneg _ _
    have hμ : (0 : ℝ) ≤ mass u.i.val := Nat.cast_nonneg _
    have hpow₁ : (2 + packetLogWidth u.i.val) ^ d₁ ≤
        (2 + packetLogWidth u.i.val) ^ max d₁ d₂ :=
      strokePrice_pow_mono hb (le_max_left _ _)
    have hpow₂ : (2 + packetLogWidth u.i.val) ^ d₂ ≤
        (2 + packetLogWidth u.i.val) ^ max d₁ d₂ :=
      strokePrice_pow_mono hb (le_max_right _ _)
    have hnn : ∀ d : ℕ, (0 : ℝ) ≤ (2 + packetLogWidth u.i.val) ^ d :=
      fun d => pow_nonneg (by linarith) _
    calc ((A.b u.i).stages : ℝ) * (((s u ++ t u).map mass).sum)
        = ((A.b u.i).stages : ℝ) * (((s u).map mass).sum + ((t u).map mass).sum) := by
          rw [List.map_append, List.sum_append]
      _ = ((A.b u.i).stages : ℝ) * ((s u).map mass).sum +
            ((A.b u.i).stages : ℝ) * ((t u).map mass).sum := mul_add _ _ _
      _ ≤ K₁ * (2 + packetLogWidth u.i.val) ^ max d₁ d₂ *
            NativeLedger.frameTheta parameter u.i.val.n * mass u.i.val +
          K₂ * (2 + packetLogWidth u.i.val) ^ max d₁ d₂ *
            NativeLedger.frameTheta parameter u.i.val.n * mass u.i.val := by
        apply add_le_add
        · refine (h₁ u).trans ?_
          exact strokePrice_spend_mono (by linarith) le_rfl hpow₁ hK₁ hθ hμ
        · refine (h₂ u).trans ?_
          exact strokePrice_spend_mono (by linarith) le_rfl hpow₂ hK₂ hθ hμ
      _ = (K₁ + K₂) * (2 + packetLogWidth u.i.val) ^ max d₁ d₂ *
            NativeLedger.frameTheta parameter u.i.val.n * mass u.i.val := by ring
  peak := by
    obtain ⟨e₁, L₁, hL₁, h₁⟩ := hs.peak
    obtain ⟨e₂, L₂, hL₂, h₂⟩ := ht.peak
    refine ⟨max e₁ e₂, max L₁ L₂, le_max_of_le_left hL₁, ?_⟩
    intro u q hq
    have hb : (1 : ℝ) ≤ 2 + packetLogWidth u.i.val := by
      linarith [packetLogWidth_ge_one u.i.val]
    have hμ : (0 : ℝ) ≤ mass u.i.val := Nat.cast_nonneg _
    have hbound : ∀ {L : ℝ} {e : ℕ},
        L ≤ max L₁ L₂ → e ≤ max e₁ e₂ → 0 ≤ L →
        mass q ≤ L * (2 + packetLogWidth u.i.val) ^ e * mass u.i.val →
        mass q ≤ max L₁ L₂ * (2 + packetLogWidth u.i.val) ^ max e₁ e₂ * mass u.i.val := by
      intro L e hL he hL0 hle
      refine hle.trans ?_
      have hpow : (2 + packetLogWidth u.i.val) ^ e ≤
          (2 + packetLogWidth u.i.val) ^ max e₁ e₂ :=
        strokePrice_pow_mono hb he
      have h1 : L * (2 + packetLogWidth u.i.val) ^ e ≤
          max L₁ L₂ * (2 + packetLogWidth u.i.val) ^ max e₁ e₂ :=
        mul_le_mul hL hpow (pow_nonneg (by linarith) _)
          (le_trans zero_le_one (le_max_of_le_left hL₁))
      exact mul_le_mul h1 le_rfl hμ (mul_nonneg (le_trans zero_le_one (le_max_of_le_left hL₁))
        (pow_nonneg (by linarith) _))
    rcases List.mem_append.mp hq with hq | hq
    · exact hbound (le_max_left _ _) (le_max_left _ _) (zero_le_one.trans hL₁) (h₁ u q hq)
    · exact hbound (le_max_right _ _) (le_max_right _ _) (zero_le_one.trans hL₂) (h₂ u q hq)

/-- Any finite list of layer tariffs composes, by induction on the list;
the five-layer case is the list of its five layers in order. -/
theorem Tariff.appendList {l : List (Stroke A → List Packet)}
    (hl : ∀ t ∈ l, A.Tariff parameter t) :
    A.Tariff parameter (fun u => l.flatMap (fun t => t u)) := by
  induction l with
  | nil =>
    have : (fun u : Stroke A => ([] : List (Stroke A → List Packet)).flatMap (fun t => t u)) =
        (fun _ => ([] : List Packet)) := rfl
    rw [this]; exact tariff_nil
  | cons t l ih =>
    have hhead : A.Tariff parameter t := hl t List.mem_cons_self
    have htail : ∀ s ∈ l, A.Tariff parameter s :=
      fun s hs => hl s (List.mem_cons_of_mem _ hs)
    have heq : (fun u : Stroke A => (t :: l).flatMap (fun t => t u)) =
        (fun u => t u ++ l.flatMap (fun t => t u)) := rfl
    rw [heq]
    exact hhead.append (ih htail)

#print axioms tariff_nil
#print axioms Tariff.append
#print axioms Tariff.appendList
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

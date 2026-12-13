/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintStages
import AdaptiveNativeAstraChartPass

/-! Production charge of the *actual* ordered lists of child packets,
using just a bound per pencil stage. There is no extra multiplier on
caller or child volume when turning the row stream into a frame. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {A : Score (WidePacket cutoff)} {t : Stroke A → List Packet}

abbrev mass (q : Packet) := (packetVolume q : ℝ)

structure Tariff (A : Score (WidePacket cutoff)) (parameter : ℕ) (t : Stroke A → List Packet) : Prop where
  contract : ∀ u q, q ∈ t u → q.n * interchangeArity parameter u.i.val.n ≤ u.i.val.n
  spend : ∃ (d : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ u,
    ((A.b u.i).stages : ℝ) * ((t u).map mass).sum ≤
      K * (2 + packetLogWidth u.i.val)^d * NativeLedger.frameTheta parameter u.i.val.n * mass u.i.val
  peak : ∃ (e : ℕ) (L : ℝ), 1 ≤ L ∧ ∀ u q, q ∈ t u →
    mass q ≤ L * (2 + packetLogWidth u.i.val)^e * mass u.i.val

private theorem total {I : Type} (l : List I) (w : I → List Packet) (n C : ℝ)
    (h : ∀ i ∈ l, n * ((w i).map mass).sum ≤ C) :
    n * ((l.flatMap w).map mass).sum ≤ (l.length:ℝ)*C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,mul_add,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem tariff (h : A.Tariff parameter t) (positive : ∀ i, 0 < (A.b i).stages)
    (x : (i : WidePacket cutoff) → A.Data i) {a b : WidePacket cutoff → Tree}
    (s : FrameStage _ a b) (trace : ∀ i, s.calls i = (A.motions i (x i)).schedule.flatMap t)
    (ordinary : NativeAstraChart.Fits (Entry.allowance parameter) s.localCost) :
    Nonempty (FieldMeter s parameter) := by
  obtain ⟨d,K,hK,f⟩ := h.spend
  obtain ⟨e,L,hL,g⟩ := h.peak
  refine ⟨⟨?_,d,K,hK,?_,L,hL,e,?_,?_⟩⟩
  · intro i q hq
    rw [trace] at hq
    obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
    have hc := h.contract u q hq
    rwa [A.parent i (x i) hu] at hc
  · intro i
    have hp : 0 < ((A.b i).stages : ℝ) := by exact_mod_cast positive i
    apply le_of_mul_le_mul_left _ hp
    rw [trace]
    refine (total _ _ _ (K * (2+packetLogWidth i.val)^d * NativeLedger.frameTheta parameter i.val.n * mass i.val) ?_).trans ?_
    · intro u hu
      have q := f u
      rw [A.parent i (x i) hu] at q
      exact q
    · rw [count]
  · intro i q hq
    rw [trace] at hq
    obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
    have hc := g u q hq
    rwa [A.parent i (x i) hu] at hc
  · obtain ⟨C,c⟩ := ordinary
    refine ⟨C*2,fun i => (c i).trans ?_⟩
    rw [Nat.mul_assoc,Nat.two_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Entry.allowance_pos parameter i) _)

#print axioms tariff
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

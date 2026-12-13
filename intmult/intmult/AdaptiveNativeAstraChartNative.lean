/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartScoped

/-! Start at the *actual* native packet input, not a hypothetical header
or aligned bank. Mint the stage and slot headers, split and pad, and inject
every bit before the charged field stage. None of this issues a callback. -/
namespace AdaptiveTape.NativeAstraChart.Native
open OAI.Computability.IntegerMultiplication.Code (send size Tree)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open InterchangeSlotPrep InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 700000
variable {cutoff parameter : ℕ}

abbrev E (parameter : ℕ) (i : WidePacket cutoff) := Entry.scale parameter i 100000
abbrev source (i : WidePacket cutoff) := AdaptivePacketNative.input i.val
abbrev payload (i : WidePacket cutoff) := AdaptivePacketNative.payload i.val

theorem fitsV : Fits (E (cutoff := cutoff) parameter) vol := Slab.Setup.volume

open private payload_count from AdaptivePacketNative in
theorem fitsRows : Fits (E (cutoff := cutoff) parameter) (fun i => (payload i).count) :=
  ((fitsV.succ).scale 4).mono (fun _ => payload_count _)

variable (G : NativeGeometry cutoff parameter)

abbrev initial (i : WidePacket cutoff) := Tree.fork (G.regime.header i) (payload i)

theorem header : Pass (E parameter) source (initial G) := by
  obtain ⟨K,hK⟩ := stageHeaderCost_le_volume cutoff parameter G.fragment G.realizes
  have h : Fits (E parameter) (stageHeaderCost cutoff parameter G.fragment G.realizes) :=
    (fitsV.scale K).mono hK
  exact Pass.ofTask ((prepareHeader cutoff parameter G.fragment G.realizes).left payload) h (h.add fitsRows)

theorem slot : Pass (E parameter) (initial G) G.splitTriple := by
  obtain ⟨u,hu,hr⟩ := prepareInterchangeSlotView (r := G.regime) parameter (fun i => i.val)
    packetHeader G.fragment G.reserve G.fits (stageRegime_geometry cutoff parameter G.fragment G.realizes)
    (fun _ => rfl)
  obtain ⟨K,hK⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val) hu
  have h : Fits (E parameter) u := (fitsV.scale K).mono hK
  exact Pass.ofTask hr (h.add fitsRows) (h.add fitsRows)

theorem start : Pass (E parameter) source G.bankInit :=
  (header G).trans ((slot G).post assocTriple assocTriple_easy)

variable (D : Radices cutoff parameter)

def first : FrameStage (WidePacket cutoff) source D.geometry.bankInit :=
  FrameStage.ofBoundedTask (start D.geometry)

def expose : FrameStage (WidePacket cutoff) source (fun i => send ((RunData.front D).get i)) :=
  ((first D).seq (D.entry.split.seq D.feed)).castOutput (D.fieldIn_eq)

theorem none (i : WidePacket cutoff) : (expose D).calls i = [] := rfl

theorem funded : Fits (E parameter) (expose D).localCost := by
  obtain ⟨C,hC⟩ := D.split_price
  obtain ⟨L,hL⟩ := D.feed_price
  have hs : Fits (E parameter) D.entry.split.localCost := by
    refine ⟨C,fun i => (hC i).trans (Nat.mul_le_mul_left _ ?_)⟩
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by decide : 27603 ≤ 100000))).trans (Nat.le_succ _)
  have hf : Fits (E parameter) D.feed.localCost := ((fitsV.succ).scale L).mono hL
  have hw : Fits (E parameter) (first D).localCost := paid_stage (start D.geometry)
  exact paid_seq hw (paid_seq hs hf)

theorem meter : Nonempty (FieldMeter (expose D) parameter) := by
  refine ⟨⟨?_,0,0,le_rfl,?_,1,le_rfl,0,?_,?_⟩⟩
  · intro i q hq; simp [none] at hq
  · intro i; simp [none]
  · intro i q hq; simp [none] at hq
  · obtain ⟨C,hC⟩ := funded D
    refine ⟨C*2,fun i => (hC i).trans ?_⟩
    rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    exact (Nat.add_le_add (Entry.scale_le_allowance parameter i)
      (Entry.allowance_pos parameter i)).trans (Nat.two_mul _).symm.le

open OAI.Computability.IntegerMultiplication.Code (Codec) in
private theorem moveRight {A B C : Type} [Codec A] [Codec B] [Codec C]
    (w : WidePacket cutoff → A) (a : WidePacket cutoff → B) (b : WidePacket cutoff → C)
    (h₀ : ∃ K, ∀ i, size (w i,a i,b i) ≤ K * E parameter i)
    (h₁ : ∃ K, ∀ i, size (w i,a i) ≤ K * E parameter i)
    (h₂ : ∃ K, ∀ i, size (b i) ≤ K * E parameter i) :
    Scoped (⟨fun i => (w i,a i,b i),h₀⟩ : Stock cutoff parameter (A × B × C))
      ((⟨fun i => (w i,a i),h₁⟩ : Stock cutoff parameter (A × B)).pair ⟨b,h₂⟩) (fun _ => []) :=
  Scoped.route _ _ (fun z => ((z.1,z.2.1),z.2.2)) (by fun_prop) (fun _ => rfl)

theorem input : Scoped (RunData.front D) (D.metaStock.pair D.xStock) (fun _ => []) := by
  obtain ⟨K,h⟩ := D.input_paid
  obtain ⟨J,g⟩ := D.fieldIn_packed_size_le
  exact moveRight (parameter := parameter) (hdrVal D)
    (fun i => NativeLabelWire.marks (NativeStrideGather.strideLabels (D.job i))) D.initial
    ⟨J,fun i => (g i).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))⟩
    ⟨K,fun i => (Nat.le_add_right _ _).trans (h i)⟩ ⟨K,fun i => (Nat.le_add_left _ _).trans (h i)⟩

theorem fromPacket {Y : Type} [OAI.Computability.IntegerMultiplication.Code.Codec Y]
    {y : Stock cutoff parameter Y} {f : Trace cutoff} (h : Scoped (D.metaStock.pair D.xStock) y f) :
    ∃ r : FrameStage (WidePacket cutoff) source (fun i => send (y.get i)),
      Nonempty (FieldMeter r parameter) ∧ ∀ i, r.calls i = f i := by
  obtain ⟨r,⟨hr⟩,hf⟩ := (input D).before h
  obtain ⟨he⟩ := meter D
  exact ⟨(expose D).seq r,he.seq hr,hf⟩

#print axioms start
#print axioms expose
#print axioms meter
#print axioms fromPacket
end
end AdaptiveTape.NativeAstraChart.Native
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

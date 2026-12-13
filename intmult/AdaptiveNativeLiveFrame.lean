/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeReserveCore
import AdaptiveNativeFramePort
import AdaptiveNativeLiveLabelRun
import AdaptiveNativeStagePrice

/-! Interleaved main-slot execution. All recursive predictor and pivot calls
are made in their actual order inside the repair stage. Its result must be
the decoded post-main bank. The final two legacy stages only unpack it.
The bit-tally identity below is adapted from AdaptiveNativeEndpointTransport
and is independent of the fragment. -/
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

namespace AdaptiveTape.NativeLiveFrame
open NativeStrideGather NativeStrideInputABI NativeGatherClock
noncomputable section
variable {cutoff parameter : ℕ}
variable (G : NativeGeometry cutoff parameter)

def nativeRowsT (xs : List (List Bool)) : List (List Tally) :=
  xs.map (List.map fun b => tally b.toNat)

def restoredRowsT (i : WidePacket cutoff) : List (List Tally) :=
  nativeRowsT
    (((mainRestored parameter i.1 (G.fragment i)
        (stageReserve parameter i.1.n) (G.fits i)).rows).tab
      ((mainRestored parameter i.1 (G.fragment i)
        (stageReserve parameter i.1.n) (G.fits i)).bits))

theorem restoredRowsT_payload (i : WidePacket cutoff) :
    send (restoredRowsT G i) =
      AdaptivePacketNative.payload (mainRestored parameter i.1
        (G.fragment i) (stageReserve parameter i.1.n)
        (G.fits i)) := rfl

/-- Every restored-row entry is a bit-tally. -/
theorem restoredRowsT_sub_tally (i : WidePacket cutoff) :
    ∀ r ∈ restoredRowsT G i, ∀ t ∈ r,
      t = bitTally false ∨ t = bitTally true := by
  intro r hr t ht
  simp only [restoredRowsT, nativeRowsT, List.mem_map] at hr ht
  obtain ⟨row, _hrow, hr'⟩ := hr
  subst hr'
  simp only [List.mem_map] at ht
  obtain ⟨b, _hb, ht'⟩ := ht
  rw [← ht']
  cases b <;> simp [bitTally, tally]

theorem zipSafe_nil_left_cons {X Y : Type*} (c : X) (d : Y) (y : Y) (ys : List Y) :
    zipSafe c d (([] : List X), y :: ys)
      = (c, y) :: zipSafe c d (([] : List X), ys) := by
  unfold zipSafe
  simp only [List.length_nil, List.length_cons]
  rw [List.nil_append, List.replicate_succ]
  rfl

/-- `xorNativeRowPair` with empty first row is the second row, when
its entries are bit-tallies (pad `[] = bitTally false`). -/
theorem xorNativeRowPair_nil_left {row : List Tally}
    (hrow : ∀ t ∈ row, t = bitTally false ∨ t = bitTally true) :
    xorNativeRowPair (([] : List Tally), row) = row := by
  induction row with
  | nil => simp [xorNativeRowPair, zipSafe]
  | cons y ys ih =>
    have hy : y = bitTally false ∨ y = bitTally true := hrow y (by simp)
    have hys : ∀ t ∈ ys, t = bitTally false ∨ t = bitTally true :=
      fun t ht => hrow t (List.mem_cons_of_mem _ ht)
    have hIH := ih hys
    unfold xorNativeRowPair
    rw [zipSafe_nil_left_cons]
    simp only [List.map_cons]
    have hhead : xorBitTally (([] : Tally), y) = y := by
      cases hy with
      | inl h0 => rw [h0]; rfl
      | inr h1 => rw [h1]; rfl
    rw [hhead]
    rw [show ((zipSafe ([] : Tally) ([] : Tally)
          (([] : List Tally), ys)).map xorBitTally)
        = xorNativeRowPair (([] : List Tally), ys) from rfl, hIH]

/-- `zeroQueryAdd` with empty first bank is the second bank, when
every entry is a bit-tally. -/
theorem zeroQueryAdd_nil_left {bank : List (List Tally)}
    (hbank : ∀ r ∈ bank, ∀ t ∈ r, t = bitTally false ∨ t = bitTally true) :
    zeroQueryAdd (([] : List (List Tally)), bank) = bank := by
  induction bank with
  | nil => simp [zeroQueryAdd, zipSafe]
  | cons x xs ih =>
    have hx : ∀ t ∈ x, t = bitTally false ∨ t = bitTally true :=
      fun t ht => hbank x (by simp) t ht
    have hxs : ∀ r ∈ xs, ∀ t ∈ r, t = bitTally false ∨ t = bitTally true :=
      fun r hr => hbank r (List.mem_cons_of_mem _ hr)
    have hIH := ih hxs
    unfold zeroQueryAdd
    rw [zipSafe_nil_left_cons]
    simp only [List.map_cons, xorNativeRowPair_nil_left hx]
    rw [show ((zipSafe ([] : List Tally) ([] : List Tally)
          (([] : List (List Tally)), xs)).map xorNativeRowPair)
        = zeroQueryAdd (([] : List (List Tally)), xs) from rfl, hIH]

def destSpecT :
    DestChartSpec cutoff parameter G.fragment
      G.fits where
  fibers := fun _ => []
  zeroQuery := restoredRowsT G
  shapeBound := fun _ => 1
  admissible := fun _ _ hr => by simp at hr
  delivery_eq := fun i => by
    change send (zeroQueryAdd (destChartUndo ([] : List DestChartFiber),
      restoredRowsT G i)) = _
    have h1 : destChartUndo ([] : List DestChartFiber) = ([] : List (List Tally)) := rfl
    rw [h1, zeroQueryAdd_nil_left (restoredRowsT_sub_tally G i)]
    exact restoredRowsT_payload G i

def pivotSpecT :
    PivotBatchSpec cutoff parameter G.fragment
      G.realizes where
  source := fun i => send ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)
  afterBatch := fun i => send ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)
  afterPivotDelivery := fun i => send ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)
  uses := fun _ => []
  boundV := fun i => (send ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)).count
  small := by
    show (stageRegime cutoff parameter G.fragment
      G.realizes).Small
      (fun _ => Tree.atom false)
    exact Strip.Regime.fixed (Tree.atom false)
  chain := fun i => InterchangeBatch.Chain.nil _
  hx := fun _ _ hq => by simp at hq
  hy := fun i => le_rfl
  width_le := fun _ _ hq => by simp at hq
  deliverWork := fun i => size ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)
  deliverSpace := fun i => size ((destSpecT G).fibers i,
    (destSpecT G).zeroQuery i)
  deliver := by
    have htask : Code.Task
        (fun i : WidePacket cutoff => size ((destSpecT G).fibers i,
          (destSpecT G).zeroQuery i))
        (fun i : WidePacket cutoff => send ((destSpecT G).fibers i,
          (destSpecT G).zeroQuery i))
        (fun i : WidePacket cutoff => send ((destSpecT G).fibers i,
          (destSpecT G).zeroQuery i)) :=
      Easy.identity.on (fun i : WidePacket cutoff =>
        ((destSpecT G).fibers i,
          (destSpecT G).zeroQuery i))
    exact (BoundedTask.of_time htask).bound 1 2
      (fun i => by simp only [Nat.one_mul]; omega)
      (fun i => by
        have h1 : (send ((destSpecT G).fibers i,
            (destSpecT G).zeroQuery i)).count
            = size ((destSpecT G).fibers i,
              (destSpecT G).zeroQuery i) := rfl
        change size ((destSpecT G).fibers i,
            (destSpecT G).zeroQuery i) +
          size ((destSpecT G).fibers i,
            (destSpecT G).zeroQuery i) + 1 ≤
          2 * (size ((destSpecT G).fibers i,
            (destSpecT G).zeroQuery i) + 1)
        omega)

structure Entry where
  job : WidePacket cutoff → StrideStage cutoff parameter
  fragment_eq : ∀ i, (job i).1.fragment = G.fragment i
  time : WidePacket cutoff → ℕ
  space : WidePacket cutoff → ℕ
  mint : BoundedTask time space G.bankInit
    (fun i => .fork (G.regime.header i) (abiInput (job i)))

namespace Entry
variable {G} (E : Entry G)

def labels (i : WidePacket cutoff) :=
  Tree.fork (G.regime.header i) (send (strideLabels (E.job i)))

def split : FrameStage (WidePacket cutoff) G.bankInit E.labels :=
  FrameStage.ofBoundedTask (E.mint.compose
    ((labelsABI.on E.job).right G.regime.header))

def Repair (E : Entry G) := FrameStage (WidePacket cutoff) E.labels
  (fun i => .fork (G.regime.header i) ((pivotSpecT G).source i))

def frame (r : E.Repair) : NativeFrame where
  cutoff := cutoff
  parameter := parameter
  geometry := G
  front := ⟨E.labels,_, E.split,r⟩
  pivotSpec := pivotSpecT G
  destSpec := destSpecT G
  connect := rfl
  deliver := fun _ => rfl

theorem actualCalls (r : E.Repair) (i : WidePacket cutoff) :
    (E.frame r).emittedMainCalls i = r.calls i := by
  change [] ++ (r.calls i ++ []) = _
  simp

/-- The ledger and command use the same reached packets, including all
repetitions in the interleaved repair. -/
def packetData (r : E.Repair) (M : NativeFrame.MainSlotCertificate (E.frame r)) :
    InterchangeNativePacketStep.PacketStepData :=
  InterchangeNativeFramePort.packetStepDataOfCompiled (E.frame r).compiled
    ((E.frame r).ledgerOfMain M) rfl ((E.frame r).ledgerOfMain_calls M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms packetData
#print axioms actualCalls
#print axioms split
end Entry
end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

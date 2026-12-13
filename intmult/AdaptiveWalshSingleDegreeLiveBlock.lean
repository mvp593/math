/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTerminalLiveBlock

/-! Generate and fold just the requested plain degree before terminal conversion. -/
namespace AdaptiveTape
set_option maxHeartbeats 1200000
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits (Word)
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode
open private repairCounters repairCounters_task from AdaptiveWalshRepairHeaderSetup
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private momentClock_size from AdaptiveWalshMomentWeights
open private markSlice marked_size short ticks room from AdaptiveWalshMomentFold
open private packedBank rowVolumes shLocal from AdaptiveWalshMomentSweep
open private blockMarks from AdaptiveWalshTerminalLiveBlock

/-- The selected coefficient row uses the same shift order and cell generator. -/
theorem walshSelectedCoeff_eq (k : ℕ) (l : Fin (walshRepairChecks k)) :
    walshPerDegreeRow (tally (walshPackedRowWidth k))
      (scalingRunWords (walshPackedRowWidth k)) (tally l.val) =
      List.ofFn (fun j : Fin (walshShiftCount k) =>
        walshEmittedScaledCoeff (walshScaledScale k l.val) l j) := by
  apply List.ext_getElem
  · simp [walshPerDegreeRow, scalingRunWords, momentClock_size]
  · intro j hj₁ hj₂
    simp only [walshPerDegreeRow, scalingRunWords, momentClock_size, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, walshPerDegreeCell, walshEmittedScaledCoeff]
    rw [walshDyadicMomentWeight_length (s' := tally (walshScaledScale k l.val))
      (by rw [tally_length]; exact walshScaleAt_tally k l.val)]
    rfl

private theorem selectedCode_task :
    Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (tally (walshPackedRowWidth k), scalingRunWords (walshPackedRowWidth k))) := by
  let ctr (k : ℕ) := (tally (walshPackedRowWidth k), tally (walshRepairChecks k))
  let tags (k : ℕ) := scalingRunWords (walshPackedRowWidth k)
  let coded (k : ℕ) := (tally (walshPackedRowWidth k), tags k)
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have select : Easy (fun p : Tally × Tally × Tally × Tally × Tally × Tally × Tally =>
      ((p.2.2.2.2.1,p.2.2.2.2.2.2),p.2.2.2.2.1)) := by fun_prop
  -- the counters, with a copy of the row-width block beside them
  have counts : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (ctr k, (ctr k).1)) := by
    obtain ⟨T,ht,run⟩ := repairCounters_task
    have sz := repairCounters_task.length data
    exact ⟨_,ht.add sz,run.compose (select.on repairCounters)⟩
  -- the shift-tag schedule on the packed row width, beside the counters
  have enumerate : Task (fun k => size (ctr k) + 12 * (walshPackedRowWidth k + 1) * walshShiftCount k)
      (fun k => send (ctr k, (ctr k).1)) (fun k => send (ctr k, tags k)) :=
    ((scalingRunWords_task.on (fun k : ℕ => (ctr k).1)).right (fun k => send (ctr k))).conform
      (fun k => by simp only [ctr,tally_length,momentClock_size,size])
      (fun k => by simp only [ctr]; rfl)
      (fun k => by simp only [ctr,tags,tally_length]; rfl)
  have enumBound : Dom walshWireScale
      (fun k => size (ctr k) + 12 * (walshPackedRowWidth k + 1) * walshShiftCount k) := by
    have base : Dom walshWireScale (fun k => size (ctr k)) :=
      (counts.length data).mono (fun k => by
        change _ ≤ size (ctr k, (ctr k).1)
        simp only [ctr,size_prod,size_tally,tally_length]; omega)
    have w : Dom walshWireScale (fun k => walshPackedRowWidth k + 1) := base.mono (fun k => by
      simp only [ctr,size_prod,size_tally,tally_length]; omega)
    have r : Dom walshWireScale walshShiftCount := (Dom.base _).mono (fun k =>
      (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
    exact base.add (((Dom.const _ 12).mul w).mul r)
  have prepared : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (ctr k, tags k)) := by
    obtain ⟨T,hT,run⟩ := counts
    exact ⟨_,hT.add enumBound,run.compose enumerate⟩
  -- reshape to the compact code of the bank
  have arrange : Easy (fun p : (Tally × Tally) × List Word => (p.1.1, p.2)) := by
    fun_prop
  have preparedSize := prepared.length data
  obtain ⟨u,hu,run⟩ := prepared
  have arranged : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (coded k)) :=
    ⟨_,hu.add preparedSize,run.compose (arrange.on (fun k => (ctr k, tags k)))⟩
  exact arranged

/-- The degree is given in unary. Neither the source nor the command needs an
all-degree coefficient matrix. -/
theorem walshSelectedCoeff_bounded {I : Type} (k : I → ℕ)
    (l : ∀ i, Fin (walshRepairChecks (k i))) :
    ∃ C d : ℕ, let cap (i : I) := C * (walshWireScale (k i)+1)^d
      BoundedTask cap cap (fun i => send (tally (k i), tally (l i).val))
        (fun i => send (List.ofFn (fun j : Fin (walshShiftCount (k i)) =>
          walshEmittedScaledCoeff (walshScaledScale (k i) (l i).val) (l i) j))) := by
  let p := walshWireScale ∘ k
  let code (i : I) := (tally (walshPackedRowWidth (k i)), scalingRunWords (walshPackedRowWidth (k i)))
  let deg (i : I) := tally (l i).val
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have pull {f : ℕ → ℕ} (h : Dom walshWireScale f) : Dom p (f ∘ k) := by
    obtain ⟨d,C,h⟩ := h
    exact ⟨d,C,fun i => h (k i)⟩
  have ds : Dom p (fun i => size (deg i)) := by
    refine ⟨1,2,fun i => ?_⟩
    have h := (l i).isLt.trans_le (MultiplierWorkDraft.walshRepairChecks_le_batch (k i))
    simp only [p, Function.comp_apply, deg, size_tally,tally_length,walshWireScale,pow_one]
    omega
  have cs : Dom p (fun i => size (code i)) := pull (selectedCode_task.length data)
  have ps : Dom p (fun i => size (code i,deg i)) :=
    ((cs.add ds).add (Dom.const p 1)).mono (fun i => by rw [size_prod])
  obtain ⟨T,hT,gen⟩ := selectedCode_task
  obtain ⟨U,hU,row⟩ := walshPerDegreeRow_poly
  have run := ((gen.on k).left (fun i => send (deg i))).compose
    (row.on (fun i => (code i,deg i)))
  have bound := ((pull hT).add ds).add ((hU.map (fun i => (code i,deg i))).sub ps)
  obtain ⟨d,C,cap⟩ := bound.add (((pull data).add ds).add (Dom.const p 1))
  have ready := BoundedTask.of_time run
  refine ⟨C,d,(ready.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  · intro i
    have h := cap i
    dsimp [p, Function.comp_def] at h ⊢
    omega
  · intro i
    have h := cap i
    dsimp [p, Function.comp_def] at h ⊢
    change size (tally (k i),deg i) + _ ≤ _
    rw [size_prod]
    dsimp only
    omega
  · intro i
    exact congrArg send (walshSelectedCoeff_eq (k i) (l i))

/-- Ledger for a single zero-seeded row. Setup parks the physical bank and
seed; only the row fold multiplies its per-step scan by the shift count. -/
def walshSelectedRowBudget (k m b r setup header bank coeff terms : ℕ) : ℕ × ℕ :=
  let V := 12*((m+1)*(FixedPoint.componentBits k+2))
  let seed := m*(384*k+24)+1
  let seedPair := seed + (header+bank+1)+1
  let rowInput := coeff+bank+seed+2
  (V+seedPair + setup + rowInput + (rowInput+((ticks (k,m,b)+1)*r+terms)),
    max (max (V+(header+bank+1)) (2*seedPair))
      (max (setup+(bank+seed+1)) (max (2*rowInput) (room (k,m,b)+terms))))

/-- The selected plain row is produced directly from shift-major samples,
with neither a coefficient row nor any computed moment cells supplied. -/
theorem walshPlainSelectedSlab_runs {I : Type} {a W : ℕ} (k m base : I → ℕ) (s : I → Shape)
    (fit : ∀ i, base i + m i ≤ walshMomentLaneLength a W (s i))
    (hcrit : ∀ i, 6 * walshShiftDegree (k i)^2 * walshRepairChecks (k i) + 1 +
      6 * walshShiftDegree (k i)^2 ≤ k i)
    (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : ∀ i, Fin (walshShiftCount (k i)) → Data (s i))
    (l : ∀ i, Fin (walshRepairChecks (k i))) :
    ∃ C d D e : ℕ,
      let q (i : I) := List.ofFn (fun j : Fin (walshShiftCount (k i)) =>
        walshEmittedScaledCoeff (walshScaledScale (k i) (l i).val) (l i) j)
      let bank (i : I) := packedBank (walshPlainSlabSamples (width i) (x i) (base i) (m i))
      let h (i : I) := (tally (k i),tally (l i).val)
      let budget (i : I) := walshSelectedRowBudget (k i) (m i) (D*(walshWireScale (k i)+1)^e)
        (walshShiftCount (k i)) (C*(walshWireScale (k i)+1)^d) (size (h i))
        (size (bank i)) (size (q i)) (size (walshMomentTerms (q i,bank i)))
      BoundedTask (fun i => (budget i).1) (fun i => (budget i).2)
        (fun i => send ((tally (m i),tally (FixedPoint.componentBits (k i)+1)),(h i,bank i)))
        (fun i => send (walshTerminalBlockBank
          (walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i) (l i)) (base i) (m i))) := by
  let z (i : I) := walshPlainSlabSamples (width i) (x i) (base i) (m i)
  let q (i : I) (j : Fin (walshShiftCount (k i))) :=
    walshEmittedScaledCoeff (walshScaledScale (k i) (l i).val) (l i) j
  let h (i : I) := (tally (k i),tally (l i).val)
  let seed (i : I) := markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))
  obtain ⟨C,d,gen⟩ := walshSelectedCoeff_bounded k l
  obtain ⟨D,e,hw⟩ := walshEmittedScaledCoeff_cellWidth_perDegree
  let src (i : I) := (List.ofFn (q i),(packedBank (z i),seed i))
  have reshape : Easy (fun p : List HermiteFraction × (List WalshMomentSlice × WalshMomentSlice) =>
    ((p.1,p.2.1),p.2.2)) := by fun_prop
  have run := (((walshMomentSeed_bounded k m h (fun i => packedBank (z i))).compose
    (gen.left (fun i => send (packedBank (z i),seed i)))).compose
    (BoundedTask.of_time (reshape.on src))).compose
    (walshMomentRow_bounded k m (fun i => D*(walshWireScale (k i)+1)^e)
      (fun i => walshShiftCount (k i)) q z (fun _ _ => 0) (fun i j => hw _ (hcrit i) (l i) j))
  refine ⟨C,d,D,e,run.conform ?_ ?_ (fun _ => rfl) ?_⟩
  · intro i
    have hs : size (markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))) =
        m i*(384*k i+24)+1 := marked_size ⟨_,rfl⟩
    dsimp only [walshSelectedRowBudget,src,q,z,seed,h,packedBank]
    simp only [size_prod, hs]
    omega
  · intro i
    have hs : size (markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))) =
        m i*(384*k i+24)+1 := marked_size ⟨_,rfl⟩
    have countSize {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    have forkCount (x y : Tree) : (.fork x y : Tree).count = x.count + y.count + 1 := by
      rfl
    dsimp only [walshSelectedRowBudget,src,q,z,seed,h,packedBank]
    simp only [forkCount, countSize, size_prod, hs, Nat.two_mul, max_assoc]
    omega
  · intro i
    apply congrArg send
    rw [← blockMarks (width i)]
    apply congrArg markSlice
    funext j
    exact walshPlainSlab_record (width i) (x i) (base i) (m i) (fit i) (l i) j

/-- A dimension-only envelope: the terms and fold input contain one
shift-major bank paired with one coefficient row. The shift multiplier in
the fold's scan charge does not multiply the resident charge. -/
theorem walshSelectedRowBudget_le {k m b r : ℕ} (setup header : ℕ)
    (q : Fin r → HermiteFraction) (x : Fin r → Fin m → FixedPoint.Record k)
    (hw : ∀ j, short (q j) ≤ b) :
    let L := shLocal (k,m,b,r,0)
    let bank := r*(m*(384*k+24)+2)+1
    let seed := m*(384*k+24)+1
    let V := 12*((m+1)*(FixedPoint.componentBits k+2))
    let A := seed+(header+bank+1)+1
    let B := walshSelectedRowBudget k m b r setup header (size (packedBank x))
      (size (List.ofFn q)) (size (walshMomentTerms (List.ofFn q,packedBank x)))
    B.1 ≤ V+A+setup+3*L+(ticks (k,m,b)+1)*r ∧
      B.2 ≤ max (max (V+(header+bank+1)) (2*A))
        (max (setup+(bank+seed+1)) (max (2*L) (room (k,m,b)+L))) := by
  intro L bank seed V A B
  obtain ⟨hin,hterms⟩ := rowVolumes k m b r q x (fun _ => 0) hw 0
  have hs : size (markSlice (fun _ : Fin m => (0 : FixedPoint.Record k))) = seed :=
    marked_size ⟨_,rfl⟩
  simp only [size_prod, hs] at hin
  have hb : size (packedBank x) = bank := walshMomentPackedBank_size _
  have hrow : size (List.ofFn q) + size (packedBank x) + seed + 2 ≤ L := by
    change size (List.ofFn q) + size (packedBank x) + 1 + seed + 1 ≤ L at hin
    omega
  dsimp only [B,walshSelectedRowBudget]
  rw [hb] at hrow ⊢
  constructor
  · dsimp only [V,A,seed]; omega
  · exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left 2 hrow)
      (Nat.add_le_add_left hterms _)))

/-- The selected marked output occupies one row; even a one-row bank needs
an enclosing list. The excess of the all-degree bank is exact. -/
theorem walshSelectedBlock_size {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (y : Fin (walshRepairChecks k) → Data s) (l : Fin (walshRepairChecks k)) (b N : ℕ) :
    size (walshTerminalBlockBank (y l) b N) = N*(384*k+24)+1 ∧
    size (List.ofFn fun d => walshTerminalBlockBank (y d) b N) =
      size (walshTerminalBlockBank (y l) b N) +
        (walshRepairChecks k-1)*(N*(384*k+24)+2)+2 := by
  have h : size (walshTerminalBlockBank (y l) b N) = N*(384*k+24)+1 := by
    rw [← blockMarks width]
    exact marked_size ⟨_,rfl⟩
  refine ⟨h,?_⟩
  rw [h,walshTerminalLiveBlock_degreeBank_size width]
  have he : walshRepairChecks k = walshRepairChecks k-1+1 := by have := l.isLt; omega
  conv_lhs => rw [he,Nat.add_mul]
  omega

/-- The scan bounds add, while the peak is a maximum with the axis controls
parked during row production. All terminal axes execute on the selected row. -/
theorem walshPlainSelectedTerminalBlock {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = FixedPoint.componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (l : I → Fin (walshRepairChecks k)) (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let y (t : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s t) (width t) (x t) (l t)
    let ctrl (t : I) := walshTerminalBlockControls (W := W) (s t) axes (N t)
    let bank (t : I) := packedBank (walshPlainSlabSamples (width t) (x t) (b t) (N t))
    let q (t : I) := List.ofFn (fun j => walshEmittedScaledCoeff (walshScaledScale k (l t).val) (l t) j)
    let h (t : I) := (tally k, tally (l t).val)
    (∀ t, walshTerminalBlockGood hw parent (s t) (y t) axes) →
    ∃ C d D e : ℕ, ∃ scan peak : I → ℕ,
      let B (t : I) := walshSelectedRowBudget k (N t) (D*(walshWireScale k+1)^e)
        (walshShiftCount k) (C*(walshWireScale k+1)^d) (size (h t))
        (size (bank t)) (size (q t)) (size (walshMomentTerms (q t,bank t)))
      BoundedTask scan peak
        (fun t => send (walshTerminalBlockBank (y t) (b t) (N t),ctrl t))
        (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) ∧
      BoundedTask (fun t => (B t).1 + scan t) (fun t => max ((B t).2 + size (ctrl t)) (peak t))
        (fun t => send (((tally (N t),tally (FixedPoint.componentBits k+1)),(h t,bank t)),ctrl t))
        (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) := by
  intro axes N b y ctrl bank q h good
  have fit (t : I) : b t + N t ≤ walshMomentLaneLength a W (s t) :=
    (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2
  obtain ⟨C,d,D,e,produce⟩ := walshPlainSelectedSlab_runs (a := a) (W := W)
    (fun _ : I => k) N b s fit (fun _ => hcrit) width x l
  obtain ⟨scan,peak,convert⟩ := walshTerminalBlock_bounded hw parent axes s y b N hone
    (fun t => ⟨n t / N t,rfl⟩) (fun _ => dvd_rfl) fit good
  exact ⟨C,d,D,e,scan,peak,convert,(produce.left (fun t => send (ctrl t))).compose convert⟩

#print axioms walshSelectedCoeff_eq
#print axioms walshSelectedCoeff_bounded
#print axioms walshPlainSelectedSlab_runs
#print axioms walshSelectedRowBudget_le
#print axioms walshSelectedBlock_size
#print axioms walshPlainSelectedTerminalBlock
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

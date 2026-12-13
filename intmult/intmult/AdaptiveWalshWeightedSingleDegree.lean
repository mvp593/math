/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSingleDegreeLiveBlock

/-! # Direct selected weighted slab and terminal readback -/
namespace AdaptiveTape
set_option maxHeartbeats 1500000
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode FixedPoint TapeDeck
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private asRecord from AdaptiveWalshMomentPacket
open private blockMarks from AdaptiveWalshTerminalLiveBlock
open private packedBank from AdaptiveWalshMomentSweep

/-- For fixed precision, compute the selected scale from the runtime degree;
no list of scales or degree schedule is produced. -/
theorem walshSelectedScale_bounded (k : ℕ) :
    ∃ S P : Tally → ℕ, BoundedTask S P (fun t => send t)
      (fun t => send (walshScaleAt (tally (walshPackedRowWidth k)) t,t)) := by
  have args : Easy (fun t : Tally => (t,tally (walshPackedRowWidth k))) := by fun_prop
  have pair : Poly (fun t : Tally => (walshScaleAt (tally (walshPackedRowWidth k)) t,t)) :=
    (args.poly.compose walshScaleAt_poly).pair (by fun_prop)
  obtain ⟨_,_,run⟩ := pair
  exact ⟨_,_,BoundedTask.of_time run⟩

/-- Setup copies only the chosen degree into the original slab columns.
The row command uses the live signed predictor on both real and imaginary legs. -/
theorem walshWeightedSelectedSlab_runs {a W k : ℕ} (hw : 0 < W)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k)) :
    ∃ C e : ℕ, ∃ S P : Tally → ℕ,
    ∀ {I : Type} (s : I → Shape) (_pos : ∀ u, 0 < (s u).level)
      (_hd : ∀ u, W^(s u).level ∣ (s u).pref)
      (width : ∀ u, (s u).w = componentBits k)
      (x : ∀ u, Fin (walshShiftCount k) → Data (s u))
      (_hsrc : ∀ u i, ‖nodeValues (a+1) (fractionBits k) (s u) (x u i)‖ ≤ (2:ℝ)^(17*k))
      (base len : I → ℕ) (_fit : ∀ u, base u + len u ≤ walshMomentLaneLength a W (s u))
      (l : I → Fin (walshRepairChecks k)),
    let cols (u : I) := walshWeightedSlabColumns (width u) (x u) (base u) (len u)
    let t (u : I) := tally (l u).val
    let d (u : I) := (walshScaleAt (tally (walshPackedRowWidth k)) (t u),t u)
    let prep (u : I) := (cols u,d u)
    let work (u : I) := walshSetupDegreeWork (prep u) +
      walshPairDynRowMapWork k C e sign (walshAddressDenominator k) (d u,cols u)
    BoundedTask (fun u => (size (cols u) + S (t u)) + work u)
      (fun u => max (P (t u) + size (cols u)) (size (prep u) + work u))
      (fun u => send (cols u,t u))
      (fun u => send (walshTerminalBlockBank
        (walshPairedRowField a W (s u) (width u) (x u) sign
          (walshScaledScale k (l u).val) (l u).val) (base u) (len u))) := by
  obtain ⟨S,P,scale⟩ := walshSelectedScale_bounded k
  obtain ⟨C,e,row⟩ := walshPairDynRowMap_task k sign (walshAddressDenominator k)
  refine ⟨C,e,S,P,?_⟩
  intro I s pos hd width x hsrc base len fit l cols t d prep work
  have setup := (walshSetupOneDegree_task k sign).on prep
  have mapped := row.on (fun u => (d u,cols u))
  have emit := BoundedTask.of_time (setup.compose mapped)
  have start := (scale.on t).right (fun u => send (cols u))
  refine (start.compose emit).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro u
  apply congrArg send
  have ht : (d u).1 = tally (walshScaledScale k (l u).val) := by
    apply List.ext_getElem
    · exact (walshScaleAt_tally k (l u).val).trans (tally_length _).symm
    · intros; exact Subsingleton.elim _ _
  rw [← blockMarks (width u)]
  change List.map (fun col => walshPairDynOut sign (walshAddressDenominator k)
    ((d u).1, ((d u).2, (col, (walshPairDynPark sign (walshAddressDenominator k) (d u), [])))))
      (cols u) = _
  have hd' : d u = (tally (walshScaledScale k (l u).val), t u) := Prod.ext ht rfl
  rw [hd']
  simp only [cols, walshWeightedSlabColumns, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  let q := tally (walshScaledScale k (l u).val)
  let col := List.ofFn (fun i : Fin (walshShiftCount k) =>
    Dusk.mark (asRecord (width u) (x u i (base u+j.val))))
  exact (walshPairDynOut_at_tally sign (walshScaledScale k (l u).val) (l u).val
    (walshAddressDenominator k)
    (q, (t u, (col, (walshPairDynPark sign (walshAddressDenominator k) (q,t u), []))))).trans
    (walshWeightedSlab_record hw (pos u) (hd u) (width u) (x u) sign hlog (hsrc u)
      (base u) (len u) (fit u) (l u) j)

/-- Compile all physical terminal axes on just the selected weighted slab row,
at the canonical aligned block containing the requested absolute address. -/
theorem walshWeightedSelectedTerminalBlock {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ t, W^(s t).level ∣ (s t).pref)
    (hsrc : ∀ t i, ‖nodeValues (a+1) (fractionBits k) (s t) (x t i)‖ ≤ (2:ℝ)^(17*k))
    (l : I → Fin (walshRepairChecks k)) (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let y (t : I) := walshPairedRowField a W (s t) (width t) (x t) sign
      (walshScaledScale k (l t).val) (l t).val
    let ctrl (t : I) := walshTerminalBlockControls (W := W) (s t) axes (N t)
    let src (t : I) := (walshWeightedSlabColumns (width t) (x t) (b t) (N t),tally (l t).val)
    (∀ t, walshTerminalBlockGood hw parent (s t) (y t) axes) →
    ∃ S P : I → ℕ, BoundedTask S P
      (fun t => send (src t,ctrl t))
      (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) := by
  intro axes N b y ctrl src good
  have fit (t : I) : b t + N t ≤ walshMomentLaneLength a W (s t) :=
    (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2
  obtain ⟨_,_,_,_,row⟩ := walshWeightedSelectedSlab_runs (a := a) hw sign hlog
  have produce := row s (fun t => by rw [hone t]; decide) hd width x hsrc b N fit l
  obtain ⟨scan,peak,convert⟩ := walshTerminalBlock_bounded hw parent axes s y b N hone
    (fun t => ⟨n t / N t,rfl⟩) (fun _ => dvd_rfl) fit good
  exact ⟨_,_,(produce.left (fun t => send (ctrl t))).compose convert⟩

/-- Exact resident excess of the all-degree marked weighted bank over the
selected row. This is an intermediate-size comparison, not a solver-peak bound. -/
theorem walshWeightedSelectedSlab_saving {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (l : Fin (walshRepairChecks k)) (b N : ℕ) :
    let y (d : Fin (walshRepairChecks k)) := walshPairedRowField a W s width x sign
      (walshScaledScale k d.val) d.val
    size (walshTerminalBlockBank (y l) b N) = N*(384*k+24)+1 ∧
    size (List.ofFn fun d => walshTerminalBlockBank (y d) b N) =
      size (walshTerminalBlockBank (y l) b N) +
        (walshRepairChecks k-1)*(N*(384*k+24)+2)+2 := by
  intro y
  exact walshSelectedBlock_size width y l b N

/-- The selected setup avoids every omitted degree's whole runtime forest.
This counts the actual removed forest cells, including the outer list spine. -/
theorem walshSelectedSetup_saving {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (cols : List WalshMomentSlice) (pre post : List (Tally × Tally)) (d : Tally × Tally) :
    let F (q : Tally × Tally) := walshPairDynColumnForest sign (walshAddressDenominator k) q cols
    (walshSetupBankForest k sign (cols, pre ++ d :: post)).count =
      (F d).count + costSum (fun q => (F q).count + 1) (pre ++ post) + 2 := by
  intro F
  change (Task.forest F (pre ++ d :: post)).count = _
  have h (ds : List (Tally × Tally)) :
      (Task.forest F ds).count = costSum (fun q => (F q).count + 1) ds + 1 := by
    induction ds with
    | nil => rfl
    | cons q qs ih =>
      simp only [Task.forest_cons, Tree.count, costSum_cons, ih]
      omega
  rw [h]
  induction pre with
  | nil => simp only [List.nil_append, costSum_cons]; omega
  | cons q qs ih => simp only [List.cons_append, costSum_cons] at *; omega

/-- Both converted marks are read at the very same original address and
selected degree. Both input slabs are charged; no solver fit is asserted. -/
theorem walshSelectedTerminalPair {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hlog : 256 ≤ Nat.clog 2 (2+k))
    (hd : ∀ t, W^(s t).level ∣ (s t).pref)
    (hsrc : ∀ t i, ‖nodeValues (a+1) (fractionBits k) (s t) (x t i)‖ ≤ (2:ℝ)^(17*k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (l : I → Fin (walshRepairChecks k)) (n : I → ℕ) (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let yW (t : I) := walshPairedRowField a W (s t) (width t) (x t) sign
      (walshScaledScale k (l t).val) (l t).val
    let yP (t : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s t) (width t) (x t) (l t)
    let ctrl (t : I) := walshTerminalBlockControls (W := W) (s t) axes (N t)
    let srcW (t : I) := (walshWeightedSlabColumns (width t) (x t) (b t) (N t),tally (l t).val)
    let srcP (t : I) := ((tally (N t),tally (componentBits k+1)),
      ((tally k,tally (l t).val),packedBank (walshPlainSlabSamples (width t) (x t) (b t) (N t))))
    (∀ t, walshTerminalBlockGood hw parent (s t) (yW t) axes) →
    (∀ t, walshTerminalBlockGood hw parent (s t) (yP t) axes) →
    ∃ S P : I → ℕ, BoundedTask S P
      (fun t => send (((srcW t,ctrl t),tally (n t-b t)),((srcP t,ctrl t),tally (n t-b t))))
      (fun t => send (Dusk.mark (Reached.applyAxes hw parent (s t) axes (yW t) (n t)),
        Dusk.mark (Reached.applyAxes hw parent (s t) axes (yP t) (n t)))) := by
  intro axes N b yW yP ctrl srcW srcP goodW goodP
  obtain ⟨_,_,w⟩ := walshWeightedSelectedTerminalBlock hw parent s hone width x sign hlog hd hsrc l n hn goodW
  obtain ⟨_,_,_,_,_,_,_,p⟩ := walshPlainSelectedTerminalBlock hw parent s hone width x hcrit l n hn goodP
  obtain ⟨_,_,rw⟩ := walshTerminalLiveBlock_extract s hone
    (fun t => Reached.applyAxes hw parent (s t) axes (yW t)) n hn (fun t => send (srcW t,ctrl t)) w
  obtain ⟨_,_,rp⟩ := walshTerminalLiveBlock_extract s hone
    (fun t => Reached.applyAxes hw parent (s t) axes (yP t)) n hn (fun t => send (srcP t,ctrl t)) p
  exact ⟨_,_,(rw.left (fun t => send ((srcP t,ctrl t),tally (n t-b t)))).compose
    (rp.right (fun t => send (Dusk.mark (Reached.applyAxes hw parent (s t) axes (yW t) (n t)))))⟩

#print axioms walshWeightedSelectedSlab_saving
#print axioms walshSelectedSetup_saving
#print axioms walshSelectedTerminalPair
#print axioms walshSelectedScale_bounded
#print axioms walshWeightedSelectedSlab_runs
#print axioms walshWeightedSelectedTerminalBlock
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

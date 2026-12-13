/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPackedScan
import OAI.Computability.NearSquareRoot.PrecisionCartesian
import OAI.Computability.IntegerMultiplication.Match

/-! A constant-weight multiply-add pass for the ordinary moment and lift
scans. The only input coefficient is one cell of the small weight matrix. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

abbrev WalshMomentScanInput := HermiteFraction × (List Dusk.Pair × List Dusk.Pair)

private def blankRecord : Dusk.Pair := ([],[])

private def alignedRows (p : WalshMomentScanInput) : List (Dusk.Pair × Dusk.Pair) :=
  lock id blankRecord blankRecord p.2

private def weightedRows (p : WalshMomentScanInput) : List WalshPackedMulAddInput :=
  (alignedRows p).map (fun r => (p.1,r))

/-- Apply one weight to an aligned source slice and add it to the accumulator. -/
def walshMomentScan (p : WalshMomentScanInput) : List Dusk.Pair :=
  (weightedRows p).map walshPackedMulAdd

theorem walshMomentScan_records {m k : ℕ} (q : HermiteFraction)
    (x a : Fin m → FixedPoint.Record k) :
    walshMomentScan (q,(List.ofFn (fun j => Dusk.mark (x j)),List.ofFn (fun j => Dusk.mark (a j)))) =
      List.ofFn (fun j => Dusk.mark (walshGrainMulAdd q (x j) (a j))) := by
  simp only [walshMomentScan, weightedRows, alignedRows, lock, List.ofFn_eq_map,
    fair, List.map_map, Function.comp_def, id_eq, walshGrainMulAdd_mark]

/-- Two aligned record slices enter the command as separate lists. Pairing
and coefficient broadcast are included in the resource bounds. -/
theorem walshMomentScan_bounded {I : Type} (k m : I → ℕ) (q : I → HermiteFraction)
    (x a : (i : I) → Fin (m i) → FixedPoint.Record (k i)) :
    let p (i : I) : WalshMomentScanInput :=
      (q i,(List.ofFn (fun j => Dusk.mark (x i j)),List.ofFn (fun j => Dusk.mark (a i j))))
    let b (i : I) := (q i).1.2.length + (q i).2.length + 1
    let w (i : I) := 768*k i + 2*b i + 52
    let V (i : I) := m i*(384*k i + 24)+1
    let prep (i : I) := size (p i) + (m i+1)*size (q i) + size (alignedRows (p i)) + 1
    BoundedTask
      (fun i => prep i + (size (weightedRows (p i)) + V i + m i*(16384*(w i*b i))))
      (fun i => max (2 * prep i) (size (weightedRows (p i)) + V i + 16384*w i))
      (fun i => send (p i)) (fun i => send (walshMomentScan (p i))) := by
  intro p b w V prep
  have zip : Easy alignedRows := Easy.snd.compose (easy_lock id Easy.identity _ _)
  have paired (i : I) : alignedRows (p i) = List.ofFn (fun j => (Dusk.mark (x i j),Dusk.mark (a i j))) := by
    simp only [p, alignedRows, lock, fair, List.ofFn_eq_map, List.map_map, Function.comp_def, id_eq]
  have rows (i : I) : weightedRows (p i) = List.ofFn (fun j => (q i,Dusk.mark (x i j),Dusk.mark (a i j))) := by
    rw [weightedRows,paired,List.map_ofFn]
    rfl
  have align : Easy (fun p : WalshMomentScanInput => (p.1,alignedRows p)) := Easy.fst.pair zip
  have broadcast := Cartesian.broadcastLeft (X := HermiteFraction) (Y := Dusk.Pair × Dusk.Pair)
  have pack : BoundedTask prep (fun i => 2 * prep i)
      (fun i => send (p i)) (fun i => send (weightedRows (p i))) := by
    refine ((BoundedTask.of_time (align.on p)).compose
      ((BoundedTask.of_time broadcast).on (fun i => (q i,alignedRows (p i))))).mono ?_ ?_
    · intro i
      simp only [paired,List.length_ofFn,prep]
      omega
    · intro i
      change max (size (p i) + size (p i))
        (size (q i,alignedRows (p i)) + (((alignedRows (p i)).length+1)*size (q i) + size (alignedRows (p i)))) ≤ _
      have hq : size (q i) ≤ (m i+1)*size (q i) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [max_le_iff, size_prod (q i,alignedRows (p i))]
      simp only [paired,List.length_ofFn,prep] at *
      constructor <;> omega
  have scan := walshFixedPointScan_bounded k m b (fun i _ => q i) x a (fun _ _ => le_rfl)
  have converted : BoundedTask
      (fun i => size (weightedRows (p i)) + V i + m i*(16384*(w i*b i)))
      (fun i => size (weightedRows (p i)) + V i + 16384*w i)
      (fun i => send (weightedRows (p i))) (fun i => send (walshMomentScan (p i))) :=
    scan.conform (fun i => by rw [rows]) (fun i => by rw [rows])
      (fun i => congrArg send (rows i).symm)
      (fun i => congrArg send (walshMomentScan_records (q i) (x i) (a i)).symm)
  exact pack.compose converted

private theorem constantCells {X : Type} [Codec X] (xs : List X) (c : ℕ)
    (h : ∀ x ∈ xs, size x = c) : size xs = xs.length*(c+1)+1 := by
  induction xs with
  | nil => simp [size_nil]
  | cons x xs ih =>
    rw [size_cons, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.succ_mul]
    omega

/-- Linear in the slice length and record width for fixed coefficient width;
workspace does not carry the multiplicative short-arithmetic time factor. -/
theorem walshMomentScan_volume {I : Type} (k m : I → ℕ) (q : I → HermiteFraction)
    (x a : (i : I) → Fin (m i) → FixedPoint.Record (k i)) :
    let p (i : I) : WalshMomentScanInput :=
      (q i,(List.ofFn (fun j => Dusk.mark (x i j)),List.ofFn (fun j => Dusk.mark (a i j))))
    let b (i : I) := (q i).1.2.length + (q i).2.length + 1
    let V (i : I) := (m i+1)*(768*k i + 2*b i + 52)
    BoundedTask (fun i => (16384*b i+8)*V i) (fun i => 16392*V i)
      (fun i => send (p i)) (fun i => send (walshMomentScan (p i))) := by
  intro p b V
  have run := walshMomentScan_bounded k m q x a
  have base (i : I) :
      size (p i) = size (q i) + 2 * (m i*(384*k i+24)+1) + 2 := by
    have vol (f : Fin (m i) → FixedPoint.Record (k i)) :
        size (List.ofFn (Dusk.mark ∘ f)) = m i*(384*k i+24)+1 := by
      rw [constantCells _ (384*k i+23),List.length_ofFn]
      intro y hy
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
      exact FixedPoint.record_size _ _
    change size (q i,(List.ofFn (Dusk.mark ∘ x i),List.ofFn (Dusk.mark ∘ a i))) = _
    rw [size_prod (q i,_), size_prod (List.ofFn (Dusk.mark ∘ x i),List.ofFn (Dusk.mark ∘ a i))]
    change size (q i) + (size (List.ofFn (Dusk.mark ∘ x i)) + size (List.ofFn (Dusk.mark ∘ a i)) + 1) + 1 = _
    rw [vol,vol]; omega
  have cells (i : I) : size (alignedRows (p i)) = m i*(768*k i+48)+1 ∧
      size (weightedRows (p i)) = m i*(768*k i+49+size (q i))+1 := by
    have seq (i : I) : alignedRows (p i) = List.ofFn (fun j => (Dusk.mark (x i j),Dusk.mark (a i j))) := by
      simp only [p, alignedRows, lock, fair, List.ofFn_eq_map, List.map_map, Function.comp_def, id_eq]
    simp only [weightedRows,seq,List.map_ofFn]
    constructor
    · rw [constantCells _ (768*k i+47),List.length_ofFn]
      intro y hy
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
      rw [size_prod, FixedPoint.record_size, FixedPoint.record_size]; omega
    · rw [constantCells _ (768*k i+48+size (q i)),List.length_ofFn]
      · congr 1; congr 1; omega
      · intro y hy
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
        change size (q i,(Dusk.mark (x i j),Dusk.mark (a i j))) = _
        rw [size_prod (q i,_), size_prod (Dusk.mark (x i j),Dusk.mark (a i j))]
        change size (q i) + (size (Dusk.mark (x i j)) + size (Dusk.mark (a i j)) + 1) + 1 = _
        rw [FixedPoint.record_size, FixedPoint.record_size]; omega
  refine run.mono ?_ ?_
  all_goals
    intro i
    obtain ⟨ha,hw⟩ := cells i
    change size (alignedRows (p i)) = _ at ha
    change size (weightedRows (p i)) = _ at hw
    dsimp only at ⊢
    rw [base i,ha,hw]
    rw [show (q i).1.2.length + (q i).2.length + 1 = b i from rfl]
    have hq : size (q i) = 2*b i+3 := by
      rw [hermiteFraction_size]
      dsimp only [b]; omega
    rw [hq]
    simp only [max_le_iff,V]
  · ring_nf
    omega
  · constructor <;> ring_nf <;> omega

end AdaptiveTape

#print axioms AdaptiveTape.walshMomentScan_volume
#print axioms AdaptiveTape.walshMomentScan_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

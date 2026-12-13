/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTerminalSlabDependency
import OAI.Computability.NearSquareRoot.KernelPassMixBanks

/-! # A gathered terminal-axis conversion

The input is an original-ordinal marked bank and a prepared unary read schedule.
The gather deliberately uses one bank copy per requested output; it does not
assume free random access, deduplication, or that the contiguous output slab is
closed under the child reads. Schedule production is outside this interface.
-/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode KernelPassMix

abbrev WalshTerminalQuery := Tally × ((Tally × Tally) × (Tally × Tally))
abbrev WalshTerminalBank := List Dusk.Pair
abbrev WalshTerminalGathered := Tally × List Dusk.Pair

private def terminalPad : Dusk.Pair := ([], [])

def walshTerminalSlot (c : Shape) (n : ℕ) : Fin 4 :=
  ⟨n / c.suff % 4, Nat.mod_lt _ (by decide)⟩

def walshTerminalQuery (c : Shape) (n : ℕ) : WalshTerminalQuery :=
  let r (j : Fin 4) := tally (walshTerminalSlabRead c n j)
  (tally (walshTerminalSlot c n).val, ((r 0, r 1), (r 2, r 3)))

def walshTerminalGather (p : WalshTerminalBank × WalshTerminalQuery) : WalshTerminalGathered :=
  let (b, d, (r0, r1), (r2, r3)) := p
  (d, [Iter.pick terminalPad (b, r0), Iter.pick terminalPad (b, r1),
    Iter.pick terminalPad (b, r2), Iter.pick terminalPad (b, r3)])

theorem walshTerminalGather_easy : Easy walshTerminalGather := by
  unfold walshTerminalGather
  dsimp only
  fun_prop

/-- The physical cell uses the pinned signed mix, width ruler and truncating
shift, then keeps the requested digit. -/
def walshTerminalCompute (p : WalshTerminalGathered) : Dusk.Pair :=
  Iter.pick terminalPad (mixMarked PhysicalWalshBase.coeff
    (ruler (p.2.headD terminalPad).1, p.2), p.1)

theorem walshTerminalCompute_easy : Easy walshTerminalCompute := by
  have prep : Easy (fun p : WalshTerminalGathered =>
      (ruler (p.2.headD terminalPad).1, p.2)) := by fun_prop
  exact ((prep.compose (mixMarked_easy _)).pair Easy.fst).compose (Iter.facile _)

theorem walshTerminalGather_exact (c : Shape) (y : Data c) (N n : ℕ)
    (hr : ∀ j, walshTerminalSlabRead c n j < N) :
    walshTerminalGather (List.ofFn (fun i : Fin N => Dusk.mark (y i.val)),
      walshTerminalQuery c n) =
    (tally (walshTerminalSlot c n).val,
      List.ofFn (fun j : Fin 4 => Dusk.mark (y (walshTerminalSlabRead c n j)))) := by
  have read (j : Fin 4) : Iter.pick terminalPad
      (List.ofFn (fun i : Fin N => Dusk.mark (y i.val)),
        tally (walshTerminalSlabRead c n j)) = Dusk.mark (y (walshTerminalSlabRead c n j)) :=
    Iter.entry (fun i : Fin N => Dusk.mark (y i.val)) ⟨_, hr j⟩ terminalPad
  change (_, [_, _, _, _]) = (_, [_, _, _, _])
  rw [read 0, read 1, read 2, read 3]
  rfl

theorem walshTerminalCompute_exact {w : ℕ} (v : Fin 4 → Dusk.Grain w)
    (hf : PhysicalWalshBase.FitsGroup v) (d : Fin 4) :
    walshTerminalCompute (tally d.val, List.ofFn (fun j => Dusk.mark (v j))) =
      Dusk.mark (PhysicalWalshBase.transform v d) := by
  have hw : ruler ((List.ofFn (fun j => Dusk.mark (v j))).headD terminalPad).1 =
      tally (w+1) := by
    change ruler (Dusk.mark (v 0)).1 = _
    simp [ruler, tally, Dusk.mark]
  unfold walshTerminalCompute
  dsimp only
  rw [hw, mixMarked_exact _ v (fun j => divA_fits _ _ _ (hf j)), Iter.entry]
  rfl

/-- Pointwise agreement at the absolute ordinal, not the offset within the slab. -/
theorem walshTerminalCell_exact {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {s : Shape} (hone : s.level = 1)
    (axis : Fin (a+1)) (y : Data s) (N n : ℕ)
    (hr : ∀ j, walshTerminalSlabRead (descend (a+1) W axis s) n j < N)
    (hf : PhysicalWalshBase.FitsGroup
      (fun j => y (walshTerminalSlabRead (descend (a+1) W axis s) n j))) :
    walshTerminalCompute (walshTerminalGather
      (List.ofFn (fun i : Fin N => Dusk.mark (y i.val)),
        walshTerminalQuery (descend (a+1) W axis s) n)) =
      Dusk.mark (run hw parent (descend (a+1) W axis s) y n) := by
  let c := descend (a+1) W axis s
  exact (congrArg walshTerminalCompute (walshTerminalGather_exact c y N n hr)).trans
    ((walshTerminalCompute_exact _ hf (walshTerminalSlot c n)).trans
      (congrArg Dusk.mark (congrFun (congrFun
        (run_base hw parent c (Reached.descend_level_one hone axis)).symm y) n)))

abbrev WalshTerminalInput := WalshTerminalBank × List WalshTerminalQuery

/-- The bank copies and scheduled reads are charged before the pinned arithmetic. -/
def walshTerminalGatherBatch (p : WalshTerminalInput) : List WalshTerminalGathered :=
  p.2.map (fun q => walshTerminalGather (p.1, q))

private def gatherCopies (p : WalshTerminalInput) := (List.replicate p.2.length p.1, p.2)

def walshTerminalGatherWork (p : WalshTerminalInput) : ℕ :=
  size p + (p.2.length + 1) * size p.1 + size (gatherCopies p)

def walshTerminalGatherPeak (p : WalshTerminalInput) : ℕ :=
  max (size p + (size p + (p.2.length + 1) * size p.1))
    (size (gatherCopies p) + size (gatherCopies p))

theorem walshTerminalGatherBatch_bounded :
    BoundedTask walshTerminalGatherWork walshTerminalGatherPeak
      (fun p => send p) (fun p => send (walshTerminalGatherBatch p)) := by
  have arrange : Easy (fun p : WalshTerminalInput => ((ruler p.2, p.1), p.2)) := by fun_prop
  have copies := (generate.on (fun p : WalshTerminalInput => (ruler p.2, p.1))).left
    (fun p => send p.2)
  have prep : Task (fun p : WalshTerminalInput => size p + (p.2.length + 1) * size p.1)
      (fun p => send p) (fun p => send (gatherCopies p)) := by
    refine (Task.compose arrange copies).conform (fun p => ?_) (fun _ => rfl) (fun p => ?_)
    · change size p + ((ruler p.2).length + 1) * size p.1 = _
      rw [ruler_length]
    · change send (List.replicate (ruler p.2).length p.1, p.2) = send (gatherCopies p)
      rw [ruler_length]
      rfl
  have gather := (easy_lock _ walshTerminalGather_easy [] ([], (([], []), ([], [])))).on gatherCopies
  have eq (p : WalshTerminalInput) :
      lock walshTerminalGather [] ([], (([], []), ([], []))) (gatherCopies p) =
        walshTerminalGatherBatch p := by
    unfold lock gatherCopies walshTerminalGatherBatch
    have hc : List.replicate p.2.length p.1 = p.2.map (fun _ => p.1) := List.map_const'.symm
    conv_lhs => rw [hc, ← List.map_id p.2]
    rw [List.map_map, fair, List.map_map]
    rfl
  exact (BoundedTask.of_time prep).compose (BoundedTask.of_time
    (gather.conform (fun _ => rfl) (fun _ => rfl) (fun p => congrArg send (eq p))))

/-- A single physical terminal-axis slab pass, with the gather and arithmetic
charged in separate phases. In particular `base` need not be zero. -/
theorem walshTerminalSlab_bounded {I : Type} {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) (s : I → Shape) (hone : ∀ t, (s t).level = 1)
    (axis : I → Fin (a+1)) (y : ∀ t, Data (s t)) (N base len : I → ℕ)
    (hr : ∀ t (i : Fin (len t)) j,
      walshTerminalSlabRead (descend (a+1) W (axis t) (s t)) (base t+i.val) j < N t)
    (hf : ∀ t (i : Fin (len t)), PhysicalWalshBase.FitsGroup
      (fun j => y t (walshTerminalSlabRead (descend (a+1) W (axis t) (s t)) (base t+i.val) j))) :
    let p (t : I) : WalshTerminalInput :=
      (List.ofFn (fun i : Fin (N t) => Dusk.mark (y t i.val)),
        List.ofFn (fun i : Fin (len t) =>
          walshTerminalQuery (descend (a+1) W (axis t) (s t)) (base t+i.val)))
    let arithmetic (t : I) := size (walshTerminalGatherBatch (p t))
    BoundedTask (fun t => walshTerminalGatherWork (p t) + arithmetic t)
      (fun t => max (walshTerminalGatherPeak (p t)) (arithmetic t + arithmetic t))
      (fun t => send (p t))
      (fun t => send (List.ofFn (fun i : Fin (len t) =>
        Dusk.mark (run hw parent (descend (a+1) W (axis t) (s t)) (y t) (base t+i.val))))) := by
  intro p arithmetic
  have eq (t : I) : (walshTerminalGatherBatch (p t)).map walshTerminalCompute =
      List.ofFn (fun i : Fin (len t) =>
        Dusk.mark (run hw parent (descend (a+1) W (axis t) (s t)) (y t) (base t+i.val))) := by
    simp only [walshTerminalGatherBatch, p, List.map_ofFn]
    exact congrArg List.ofFn (funext (fun i => walshTerminalCell_exact hw parent (hone t)
      (axis t) (y t) (N t) (base t+i.val) (hr t i) (hf t i)))
  exact (walshTerminalGatherBatch_bounded.on p).compose (BoundedTask.of_time
    ((walshTerminalCompute_easy.mapping.on (fun t => walshTerminalGatherBatch (p t))).conform
      (fun _ => rfl) (fun _ => rfl) (fun t => congrArg send (eq t))))

#print axioms walshTerminalCell_exact
#print axioms walshTerminalGatherBatch_bounded
#print axioms walshTerminalSlab_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

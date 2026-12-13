/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedPhysicalProjection
import OAI.Computability.NearSquareRoot.PhysicalWalshGatherPermutation
import OAI.Computability.NearSquareRoot.SynchronizedBitAddress
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceGeometry

namespace AdaptiveTape.WalshGeneratedPhysical

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalsh PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication

set_option maxHeartbeats 2000000
noncomputable section

private theorem fan_pos (k : ℕ) : 0 < W k := by
  unfold W walshBatchWidth walshShiftCount
  positivity

private theorem arity_ge (k : ℕ) : 1 < A k := by
  unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
  have : 0 < 2 ^ walshQueryExponent k := Nat.two_pow_pos _
  omega

/-- The actual stable mask order, with the same `Fin` transport as
`PhysicalWalsh.GatherProgram.gatherPerm`. -/
def gather {k : ℕ} (bits : Finset (Fin k)) : Equiv.Perm (Fin (2 ^ k)) :=
  let mask := List.ofFn (fun i : Fin k => decide (i ∈ bits))
  BoxFin.bitAddress ((finCongr (show mask.length = k from List.length_ofFn)).permCongr
    (GatherMask.perm mask))

/-- Zero-extended physical input, with no records supplied at padded ordinals. -/
def initial {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k) : ℕ → Record k :=
  fun n => if hn : n < 2 ^ k then x ((gather bits).symm ⟨n,hn⟩) else 0

abbrev agenda {k : ℕ} (bits : Finset (Fin k)) :=
  Pieces.schedule (A k) (W k) (fan_pos k) k bits.card (componentBits k)

abbrev planned (k : ℕ) := Plan (A k - 1 + 1) (W k) (W k)

/-- One actual rounded scheduled piece, with the same width guard used by
`PhysicalWalsh.Pieces.trajectory`. -/
def advance {k : ℕ} (p : planned k) (s : Shape) (x : ℕ → Record k) : ℕ → Record k :=
  if h : s.w = componentBits k then
    cast (congrArg (fun n => ℕ → Dusk.Grain n) h)
      (PhysicalWalshNode.run (fan_pos k) p s
        (cast (congrArg (fun n => ℕ → Dusk.Grain n) h.symm) x))
  else x

/-- The state at agenda index `j` is the result of applying the physical
rounded node to exactly the prefix of the generated agenda preceding `j`. -/
def stage {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k) (p : planned k) :
    ℕ → ℕ → Record k
  | 0 => initial bits x
  | n+1 => if hn : n < (agenda bits).length then
      advance p ((agenda bits).get ⟨n,hn⟩) (stage bits x p n)
    else stage bits x p n

theorem geometry {k : ℕ} (bits : Finset (Fin k)) (j : Fin (agenda bits).length) :
    let s := (agenda bits).get j
    s.w = componentBits k ∧
    count (A k) s = WalshPadding.paddedRows (2 ^ (k - bits.card)) (W k)
      (WalshPadding.depth (A k) bits.card) * 2 ^ bits.card ∧
    W k ^ s.level ∣ s.pref := by
  intro s
  obtain ⟨d,t,e⟩ := (Pieces.mem_schedule (fan_pos k) k bits.card (componentBits k) s).mp (List.get_mem _ j)
  rw [← e]
  exact ⟨rfl, Pieces.count_shape _ _ _ _ _ _ t.isLt,
    Pieces.pref_dvd (arity_ge k) _ _ _ _ d _⟩

def reached {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k)
    (p : planned k) (j : Fin (agenda bits).length) : Data ((agenda bits).get j) :=
  cast (congrArg (fun n => ℕ → Dusk.Grain n) (geometry bits j).1.symm) (stage bits x p j.val)

/-- The rational rows read directly from the reached scheduled piece. -/
def projected {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k)
    (p : planned k) (j : Fin (agenda bits).length)
    (hl : 0 < ((agenda bits).get j).level)
    (g : Fin (groups (W k) ((agenda bits).get j))) (t : Fin ((agenda bits).get j).suff) (imag : Bool) :
    WalshGeneratedRows k (H k ((agenda bits).get j)) :=
  rows hl (geometry bits j).1 (reached bits x p j) g t imag

private theorem cast_apply_roundtrip {u v : ℕ} (h : u = v) (x : ℕ → Dusk.Grain v) (n : ℕ) :
    cast (congrArg Dusk.Grain h)
      (cast (congrArg (fun w => ℕ → Dusk.Grain w) h.symm) x n) = x n := by
  cases h
  rfl

/-- The exact padded slot, after the actual agenda prefix and before the current
piece. The padding statement concerns the input, not an unjustified zero claim
about slots after earlier rounded passes. -/
theorem projected_ordinal {k : ℕ} (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k)
    (p : planned k) (j : Fin (agenda bits).length)
    (hl : 0 < ((agenda bits).get j).level)
    (g : Fin (groups (W k) ((agenda bits).get j))) (t : Fin ((agenda bits).get j).suff) (imag : Bool)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k ((agenda bits).get j))) :
    projected bits x p j hl g t imag w b z =
      component (k := k) imag (stage bits x p j.val (ordinal hl g t w b z)) ∧
    ordinal hl g t w b z < WalshPadding.paddedRows (2 ^ (k - bits.card)) (W k)
      (WalshPadding.depth (A k) bits.card) * 2 ^ bits.card := by
  refine ⟨?_, (ordinal_lt hl (geometry bits j).2.2 g t w b z).trans_eq (geometry bits j).2.1⟩
  unfold projected rows reached
  congr 1
  exact cast_apply_roundtrip (geometry bits j).1 (stage bits x p j.val) _

theorem projected_normalized (k : ℕ) :
    ∃ front back : Plan (A k) 1 1, front.calls = 0 ∧ back.calls = 0 ∧
    ∀ (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k) (p : planned k)
      (j : Fin (agenda bits).length) (hl : 0 < ((agenda bits).get j).level)
      (g : Fin (groups (W k) ((agenda bits).get j))) (t : Fin ((agenda bits).get j).suff) (imag : Bool),
      walshGeneratedOuter back (walshGeneratedFilmRepairedCore
        (walshGeneratedOuter front (projected bits x p j hl g t imag))) =
        fun w => walshCheckSample (projected bits x p j hl g t imag w) := by
  obtain ⟨front,back,hf,hb,he⟩ := normalized k
  exact ⟨front,back,hf,hb,fun bits x p j hl g t imag =>
    he _ hl (geometry bits j).1 (reached bits x p j) g t imag⟩

/-- Rejoin the two normalized rational components with one rounding at the
record boundary. This is a semantic output, not a claim about tape execution. -/
def normalizedRecords {k : ℕ} {s : Shape} (_width : s.w = componentBits k)
    (re im : WalshGeneratedRows k (H k s)) :
    WalshFilmLabel k → Fin (walshShiftCount k) → Addr (A k) (H k s) → Dusk.Grain s.w :=
  fun w b z => Grid.wrapMap s.w
    ⟨round (re w b z * (2 : ℚ) ^ fractionBits k), round (im w b z * (2 : ℚ) ^ fractionBits k)⟩

/-- After rejoining, the physical live slots contain the rounded normalized
transform, while the original spectators are preserved as stored records. -/
theorem projected_normalized_rejoin (k : ℕ) :
    ∃ front back : Plan (A k) 1 1, front.calls = 0 ∧ back.calls = 0 ∧
    ∀ (bits : Finset (Fin k)) (x : Fin (2 ^ k) → Record k) (p : planned k)
      (j : Fin (agenda bits).length) (hl : 0 < ((agenda bits).get j).level)
      (g : Fin (groups (W k) ((agenda bits).get j))) (t : Fin ((agenda bits).get j).suff),
      let s := (agenda bits).get j
      let src := reached bits x p j
      let target := fun imag w => walshCheckSample (projected bits x p j hl g t imag w)
      let eval := fun imag => walshGeneratedOuter back (walshGeneratedFilmRepairedCore
        (walshGeneratedOuter front (projected bits x p j hl g t imag)))
      let out := rejoin hl src g t (normalizedRecords (geometry bits j).1 (eval false) (eval true))
      (∀ w b z, out (ordinal hl g t w b z) =
        normalizedRecords (geometry bits j).1 (target false) (target true) w b z) ∧
      (∀ n, (∀ w b z, n ≠ ordinal hl g t w b z) → out n = src n) := by
  obtain ⟨front,back,fc,bc,e⟩ := projected_normalized k
  refine ⟨front,back,fc,bc,fun bits x p j hl g t => ?_⟩
  dsimp only
  rw [e bits x p j hl g t false, e bits x p j hl g t true]
  refine ⟨rejoin_live hl _ g t _, fun n hn => ?_⟩
  apply rejoin_parked
  rintro ⟨hg, ht⟩
  let s := (agenda bits).get j
  let r := PhysicalWalshNode.inner (A k) s
  let c : Fin r := ⟨n % r, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos)⟩
  let lane := n / r
  let pos : 0 < W k := fan_pos k
  let b : Fin (W k) := ⟨lane % W k, Nat.mod_lt _ pos⟩
  let lv := finProdFinEquiv.symm (b.cast (Nat.mul_comm _ _))
  have hb : role ((label k).symm lv.1) lv.2 = b := by
    unfold role
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    change (finProdFinEquiv lv).val = b.val
    rw [Equiv.apply_symm_apply]
    rfl
  have hc : cell k s hl (((cell k s hl).symm c).1,t) = c := by
    rw [← ht]
    exact (cell k s hl).apply_symm_apply c
  apply hn ((label k).symm lv.1) lv.2 ((cell k s hl).symm c).1
  rw [ordinal, hb, hc]
  change n = (g.val * W k + lane % W k) * r + n % r
  rw [← hg]
  change n = (lane / W k * W k + lane % W k) * r + n % r
  have e : lane / W k * W k + lane % W k = lane := by simpa only [Nat.mul_comm (W k)] using Nat.div_add_mod lane (W k)
  rw [e]
  simpa only [lane, Nat.mul_comm r] using (Nat.div_add_mod n r).symm

#print axioms projected_ordinal
#print axioms projected_normalized
#print axioms projected_normalized_rejoin

end
end AdaptiveTape.WalshGeneratedPhysical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

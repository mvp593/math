/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedLayout
import AdaptiveWalshAstraWeightedTranspose
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Flat words and shift-major packets are two orders of the same physical
three-dimensional grid. Splitting and transposition use unary geometry only. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private markSlice from AdaptiveWalshMomentFold
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 1000000

variable {X : Type} {p : Parent}

theorem flatten_pair {m n : ℕ} (a : Fin (m*n) → X) :
    (grid fun i : Fin m => fun j : Fin n => a (finProdFinEquiv (i,j))).flatten = List.ofFn a := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg a
  apply Fin.ext
  change j.val + n * i.val = i.val*n+j.val
  ring

def tile (x : p.Bank) (g : Fin (slabs p)) (b : Shift p.k) : WalshMomentSlice :=
  List.ofFn fun j : Fin (cells p) => Dusk.mark (x (physical p (b,finProdFinEquiv (g,j))))

@[simp] theorem tile_length (x : p.Bank) (g b) : (tile x g b).length = cells p := List.length_ofFn

theorem tile_size (x : p.Bank) (g b) : size (tile x g b) = cells p * (384*p.k+24)+1 := by
  simp only [tile,size_ofFn_bank,record_size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  ring

theorem tile_words (x : p.Bank) : (grid (tile x)).flatten.flatten = p.words x := by
  let a := fun q : Fin (slabs p * walshShiftCount p.k) =>
    tile x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  have h : (grid (tile x)).flatten = List.ofFn a := by
    simpa only [a, Equiv.symm_apply_apply] using (flatten_pair (m := slabs p) (n := walshShiftCount p.k) a)
  rw [h,Parent.words,List.ofFn_congr (dimensions p).symm]
  conv_rhs => rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext q
  obtain ⟨⟨g,b⟩,rfl⟩ := (finProdFinEquiv (m := slabs p) (n := walshShiftCount p.k)).surjective q
  dsimp only [a]
  rw [Equiv.symm_apply_apply]
  apply congrArg List.ofFn
  funext j
  apply congrArg Dusk.mark
  apply congrArg x
  apply Fin.ext
  rw [physical_val]
  change _ = (b.val + walshShiftCount p.k*g.val)*cells p+j.val
  ring

theorem tile_packed (x : p.Bank) :
    (grid (flip (tile x))).map List.flatten = packedBank (gather p x) := by
  rw [grid,List.map_ofFn]
  apply congrArg List.ofFn
  funext b
  exact flatten_pair (m := slabs p) (n := cells p)
    (fun j => Dusk.mark (x (physical p (b,j))))

theorem flatten_tiles {m n : ℕ} (a : Fin m → Fin n → List X) :
    (grid a).flatten.length = m*n ∧
    (grid a).flatten = List.ofFn fun q => a (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
  have e := flatten_pair (m := m) (n := n)
    (fun q => a (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
  simp only [Equiv.symm_apply_apply] at e
  exact ⟨by rw [e,List.length_ofFn],e⟩

theorem flat_size {m n : ℕ} [Codec X] (a : Fin m → Fin n → List X) {s : ℕ}
    (ha : ∀ i j, size (a i j) = s) :
    size (grid a).flatten = m*n*(s+1)+1 ∧
    size (grid a) = m*n*(s+1)+2*m+1 := by
  rw [(flatten_tiles a).2]
  simp only [grid,size_ofFn_bank,ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  constructor <;> ring

theorem physical_positive (p : Parent) :
    0 < slabs p ∧ 0 < walshShiftCount p.k ∧ 0 < cells p := by
  have h : 0 < extent p := Nat.mul_pos p.s.pref_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < 2) _) p.s.suff_pos)
  rw [← dimensions,Nat.mul_pos_iff_of_pos_right] at h
  · exact ⟨(Nat.pos_of_mul_pos_right h),(Nat.pos_of_mul_pos_left h),
      Nat.mul_pos (pow_pos (by decide : 0 < 2) _) p.s.suff_pos⟩
  · exact Nat.mul_pos (pow_pos (by decide : 0 < 2) _) p.s.suff_pos

def controls (m n w : ℕ) := ((tally m,tally n),(tally (m*n),tally w))

theorem partition_task {I : Type} [Codec X] {m n w : I → ℕ}
    (a : (i : I) → Fin (m i) → Fin (n i) → List X)
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (ha : ∀ i j k, (a i j k).length = w i) :
    let price i := size (tally (m i), tally (n i)) +
      (size (tally (w i)) + size (grid (a i)).flatten.flatten) +
      (size (tally (n i)) + size (grid (a i)).flatten)
    BoundedTask price price
      (fun i => send ((tally (m i),tally (n i)), (tally (m i * n i),tally (w i)),
        (grid (a i)).flatten.flatten))
      (fun i => send (grid (a i))) := by
  intro price
  let q (i : I) : {p : ℕ × List (List X) // 0 < p.1 ∧ ∀ r ∈ p.2, r.length = p.1} :=
    ⟨(w i,(grid (a i)).flatten), hw i, by
      intro r hr
      rw [(flatten_tiles (a i)).2] at hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact ha _ _ _⟩
  have first := ((segmentUniformBlocks_bounded (A := X)).on q).right
    (fun i => send (tally (m i),tally (n i)))
  have run := first.compose (grid_split hn a)
  refine (run.conform (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl)).mono (fun _ => le_rfl) ?_
  · intro i
    simp only [q,(flatten_tiles (a i)).1,send_prod]
  · intro i
    change max ((size (tally (w i)) + size (grid (a i)).flatten.flatten) +
      size (tally (m i), tally (n i))) (size (tally (n i)) + size (grid (a i)).flatten) ≤ _
    unfold price; omega

#print axioms tile_words
#print axioms tile_packed
#print axioms partition_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

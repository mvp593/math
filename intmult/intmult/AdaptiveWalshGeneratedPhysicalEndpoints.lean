/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedReachedProjection
import AdaptiveWalshPieceProg

namespace AdaptiveTape.WalshGeneratedPhysical

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier

set_option maxHeartbeats 2000000
noncomputable section

private abbrev U (k : ℕ) := 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k

/-- Columnwise half swap on the very paired columns read by the live projection. -/
def swap (k h : ℕ) : Equiv.Perm (Addr (A k) h) :=
  (expose h).trans ((Equiv.piCongrRight fun _ : Fin h × Fin 2 =>
    (BinaryQuery.swapHalves (walshQueryCount k) (U k)).toEquiv).trans (expose h).symm)

def negative {k h : ℕ} (z : Addr (A k) h) : Bool := decide
  ((∑ c, (BinaryQuery.phaseBit (m := walshQueryCount k) (u := U k) (letterAt (z c) 0) +
      BinaryQuery.phaseBit (m := walshQueryCount k) (u := U k) (letterAt (z c) 1))) ≠ 0)

/-- `x + (-2)x` implements a sign change without a zero-accumulator scratch row. -/
def signCoeff (neg : Bool) : HermiteFraction := ((neg, [false, neg]), [true])

private theorem signCoeff_valid (neg : Bool) : hermiteFractionValid (signCoeff neg) := by
  unfold hermiteFractionValid
  cases neg <;> decide

private theorem signCoeff_width (neg : Bool) :
    (signCoeff neg).1.2.length + (signCoeff neg).2.length + 1 ≤ 4 := by
  cases neg <;> decide

private theorem signCoeff_value (neg : Bool) : hermiteFractionValue (signCoeff neg) =
    if neg then -2 else 0 := by
  cases neg <;> norm_num [signCoeff, hermiteFractionValue, Grid.whole, Grid.tag, Bits.value]

/-- Reindex all physical ordinals by their prefix row and the same active/suffix
chart as `ordinal`. -/
def bankChart (k : ℕ) (s : Shape) (hl : 0 < s.level) :
    Fin (count (A k) s) ≃ Fin s.pref × (Addr (A k) (H k s) × Fin s.suff) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (cell k s hl).symm)

def swapBank (k : ℕ) (s : Shape) (hl : 0 < s.level) : Equiv.Perm (Fin (count (A k) s)) :=
  (bankChart k s hl).trans ((Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (swap k (H k s)) (Equiv.refl _))).trans (bankChart k s hl).symm)

private def read {n : ℕ} (j : Fin n) (xs : List Dusk.Pair) : Dusk.Pair :=
  Iter.pick ([], []) (xs, tally j.val)

private theorem read_easy {n : ℕ} (j : Fin n) : Easy (read j) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

private theorem chirpTask {I : Type} {k n : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (flag : Fin n → Bool) :
    BoundedTask (fun i => size (walshPieceProgBank (x i))) (fun i => (send (walshPieceProgBank (x i))).count + size (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (List.ofFn fun j => (signCoeff (flag j), Dusk.mark (x i j), Dusk.mark (x i j)))) := by
  let f (j : Fin n) (xs : List Dusk.Pair) := (signCoeff (flag j), read j xs, read j xs)
  have e (j : Fin n) : Easy (f j) := (Easy.const _).pair ((read_easy j).pair (read_easy j))
  refine (BoundedTask.of_time ((Toom.easy_ofFn f e).on (fun i => walshPieceProgBank (x i)))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  simp only [f, read, walshPieceProgBank, Iter.entry]

private theorem swapTask {I : Type} {k n : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (π : Equiv.Perm (Fin n)) :
    BoundedTask (fun i => size (walshPieceProgBank (x i))) (fun i => (send (walshPieceProgBank (x i))).count + size (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (x i))) (fun i => send (walshPieceProgBank (x i ∘ π))) := by
  refine (BoundedTask.of_time ((Toom.easy_ofFn (fun j => read (π j)) (fun j => read_easy (π j))).on
    (fun i => walshPieceProgBank (x i)))).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  simp only [read, walshPieceProgBank, Iter.entry, Function.comp_apply]

private def flags (k : ℕ) (s : Shape) (hl : 0 < s.level) (j : Fin (count (A k) s)) : Bool :=
  negative (bankChart k s hl j).2.1

/-- The generated chirp compiled on the full physical bank for fixed geometry.
The command reads the live bank; the finite routing schedule is specialized. -/
def chirpProg {I : Type} {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (x : WalshPieceState (fun _ : I => k) (fun _ => count (A k) s)) :=
  WalshPieceProg.mac (fun _ : I => 4) (fun _ j => signCoeff (flags k s hl j))
    (fun _ => id) (fun _ => id) (fun _ j => signCoeff_valid (flags k s hl j))
    (fun _ j => signCoeff_width (flags k s hl j)) (chirpTask x (flags k s hl))

/-- The back endpoint is chirp followed by the paired-coordinate swap. -/
def backProg {I : Type} {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (x : WalshPieceState (fun _ : I => k) (fun _ => count (A k) s)) :=
  (chirpProg hl x).seq (WalshPieceProg.copy (fun _ => swapBank k s hl) (swapTask _ (swapBank k s hl)))

/-- The bank supplied to the AST is the same reached state as the projection,
restricted to exactly the padded physical ordinals of the active descriptor. -/
def bank {k : ℕ} (bits : Finset (Fin k)) (p : planned k) (j : Fin (agenda bits).length)
    (x : Fin (2 ^ k) → Record k) : Fin (count (A k) ((agenda bits).get j)) → Record k :=
  fun i => stage bits x p j.val i.val

/-- Front and back are concrete ASTs on that geometry and across every input
payload. The back runner here is an endpoint, not a compiled repaired core. -/
def frontReached {k : ℕ} (bits : Finset (Fin k)) (p : planned k)
    (j : Fin (agenda bits).length) (hl : 0 < ((agenda bits).get j).level) :=
  chirpProg hl (bank bits p j)

/-- Exact AST chirp action, independent of the rounded-grid feasibility. -/
theorem chirp_entry {k : ℕ} {s : Shape} (hl : 0 < s.level)
    (v : EuclideanSpace ℂ (Fin (count (A k) s))) (r : Fin (count (A k) s)) :
    walshArrayOperator (walshArrayMulAddPlan (fun j => signCoeff (flags k s hl j)) id id) v r =
      (if flags k s hl r then (-1 : ℂ) else 1) * v r := by
  rw [walshArrayOperator_apply]
  simp only [walshArrayMulAddPlan, WalshArrayEntry.eval, id_eq, signCoeff_value]
  cases flags k s hl r
  · simp
  · simp; ring

/-- The endpoint chart reads precisely the active address from the film projection. -/
theorem chart_ordinal {k : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    (bankChart k s hl ⟨ordinal hl g t w b z, ordinal_lt hl hd g t w b z⟩).2 = (z,t) := by
  have pr : g.val * W k + (role w b).val < s.pref := by
    rw [← groups_mul hl hd]
    have e := (finProdFinEquiv (g,role w b)).isLt
    change (role w b).val + W k * g.val < _ at e
    simpa only [Nat.mul_comm (W k), Nat.add_comm (role w b).val] using e
  have e : (⟨ordinal hl g t w b z, ordinal_lt hl hd g t w b z⟩ : Fin (count (A k) s)) =
      finProdFinEquiv ((⟨_,pr⟩ : Fin s.pref),cell k s hl (z,t)) := by
    apply Fin.ext
    change _ = (cell k s hl (z,t)).val + PhysicalWalshNode.inner (A k) s *
      (g.val * W k + (role w b).val)
    unfold ordinal
    ac_rfl
  rw [e]
  change (cell k s hl).symm
    (finProdFinEquiv.symm (finProdFinEquiv ((⟨_, pr⟩ : Fin s.pref), cell k s hl (z,t)))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The AST's copy source never changes the group's label/shift or trailing
spectator. It swaps exactly the paired address used in `projected`. -/
theorem swap_ordinal {k : ℕ} {s : Shape} (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (z : Addr (A k) (H k s)) :
    (swapBank k s hl ⟨ordinal hl g t w b z, ordinal_lt hl hd g t w b z⟩).val =
      ordinal hl g t w b (swap k (H k s) z) := by
  have pr : g.val * W k + (role w b).val < s.pref := by
    rw [← groups_mul hl hd]
    have e := (finProdFinEquiv (g,role w b)).isLt
    change (role w b).val + W k * g.val < _ at e
    simpa only [Nat.mul_comm (W k), Nat.add_comm (role w b).val] using e
  let q : Fin s.pref := ⟨_, pr⟩
  have e (a : Addr (A k) (H k s)) :
      (⟨ordinal hl g t w b a, ordinal_lt hl hd g t w b a⟩ : Fin (count (A k) s)) =
        (bankChart k s hl).symm (q,(a,t)) := by
    apply Fin.ext
    change _ = (cell k s hl (a,t)).val + PhysicalWalshNode.inner (A k) s * q.val
    change (g.val * W k + (role w b).val) * PhysicalWalshNode.inner (A k) s +
      (cell k s hl (a,t)).val = _
    rw [Nat.add_comm, Nat.mul_comm (g.val * W k + (role w b).val)]
  rw [e z]
  change ((bankChart k s hl).symm ((Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (swap k (H k s)) (Equiv.refl _)))
    (bankChart k s hl ((bankChart k s hl).symm (q,(z,t)))))).val = _
  rw [Equiv.apply_symm_apply]
  exact (congrArg Fin.val (e (swap k (H k s) z))).symm

/-- A back AST for any reached-sized intermediate bank on the same descriptor. -/
def backReached {I : Type} {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (agenda bits).length) (hl : 0 < ((agenda bits).get j).level)
    (x : WalshPieceState (fun _ : I => k) (fun _ => count (A k) ((agenda bits).get j))) :=
  backProg hl x

#print axioms frontReached
#print axioms backReached
#print axioms chart_ordinal
#print axioms swap_ordinal
#print axioms chirp_entry

end
end AdaptiveTape.WalshGeneratedPhysical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

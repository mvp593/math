/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalLiveMark
import ChartBatch

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

theorem walshFinalMark_size (k : ℕ) (p : WalshFinalCellInput) :
    size (walshFinalMark k p) = 384*k+23 := by
  unfold walshFinalMark walshFinalEncode
  rw [walshPairedMark_eq_recordPair2, walshRecordPair2_size_record]

def walshFinalRows (k : ℕ) (p : List WalshFinalCellInput) : List Dusk.Pair := p.map (walshFinalMark k)

theorem walshFinalRows_size (k : ℕ) (p : List WalshFinalCellInput) :
    size (walshFinalRows k p) = p.length*(384*k+24)+1 := by
  induction p with
  | nil => simp [walshFinalRows, size, Tree.count]
  | cons a p ih =>
    change size (walshFinalMark k a :: walshFinalRows k p) = (p.length+1)*(384*k+24)+1
    rw [size_cons, walshFinalMark_size, ih, Nat.add_mul]
    omega

/-- A single traversal of prepared local cells charges the two streams and
 the sum of all local stages, while reusing the maximum local workspace. -/
theorem walshFinalRows_bounded (k : ℕ) :
    ∃ C e : ℕ,
      let b (p : WalshFinalCellInput) := C*(size p+1)^e
      let q (p : WalshFinalCellInput) := walshFinalEncodeBudget k (walshFinalEncodeAtInput k (walshFinalCell p))
      let t (p : WalshFinalCellInput) := b p + size (walshFinalCell p) + q p
      let s (p : WalshFinalCellInput) := max (max (size p+b p) (2*size (walshFinalCell p))) (q p)
      BoundedTask
        (fun p : List WalshFinalCellInput => size p + size (walshFinalRows k p) +
          ∑ j ∈ Finset.range p.length, t (p[j]?.getD default))
        (fun p : List WalshFinalCellInput => size p + size (walshFinalRows k p) + (p.map s).foldl max 0)
        send (fun p => send (walshFinalRows k p)) := by
  obtain ⟨C,e,h⟩ := walshFinalMark_bounded k
  let b (p : WalshFinalCellInput) := C*(size p+1)^e
  let q (p : WalshFinalCellInput) := walshFinalEncodeBudget k (walshFinalEncodeAtInput k (walshFinalCell p))
  let t (p : WalshFinalCellInput) := b p + size (walshFinalCell p) + q p
  let s (p : WalshFinalCellInput) := max (max (size p+b p) (2*size (walshFinalCell p))) (q p)
  let rows : List WalshFinalCellInput → List WalshFinalCellInput := id
  have call := h.on (fun p : (l : List WalshFinalCellInput) × Fin l.length => p.1[p.2.val])
  have fits : ∀ p r, r ∈ rows p → s r ≤ (p.map s).foldl max 0 := by
    intro p r hr
    have aux (l : List ℕ) (a n : ℕ) (hm : n ∈ l ∨ n ≤ a) : n ≤ l.foldl max a := by
      induction l generalizing a with
      | nil => simpa using hm
      | cons c cs ih =>
        apply ih
        rcases hm with hm | hm
        · rcases List.mem_cons.mp hm with he | he
          · exact Or.inr (he ▸ le_max_right ..)
          · exact Or.inl he
        · exact Or.inr (hm.trans (le_max_left ..))
    exact aux _ _ _ (Or.inl (List.mem_map.mpr ⟨r,hr,rfl⟩))
  exact ⟨C,e,boundedRowMap rows (walshFinalMark k) t s (fun p => (p.map s).foldl max 0) call fits⟩

private theorem encodeBudget_le (k : ℕ) (p : WalshFinalEncodePair) :
    walshFinalEncodeBudget k p ≤ 600000*(size p+k+1)^2 := by
  let n := size p+k+1
  have hsz : size p = size p.1+size p.2+1 := rfl
  have hr : size p.1+1 ≤ n := by change _ ≤ size p+k+1; omega
  have hi : size p.2+1 ≤ n := by change _ ≤ size p+k+1; omega
  have hlen (r : WalshRecordEncodeInput) : r.2.2.1.2.length+r.2.2.2.length+1 ≤ size r+1 := by
    have h : size r = size r.1 + (size r.2.1 + ((2*r.2.2.1.2.length+3) + (2*r.2.2.2.length+1)+1)+1)+1 := by
      rw [size_prod, size_prod, size_prod, Grid.sign_area, Grid.dept, Bits.size_word]
    omega
  have hR := Nat.mul_le_mul hr ((hlen p.1).trans hr)
  have hI := Nat.mul_le_mul hi ((hlen p.2).trans hi)
  have hn : n ≤ n*n := Nat.le_mul_of_pos_left n (by change 0 < size p+k+1; omega)
  unfold walshFinalEncodeBudget
  change _ ≤ 600000*n^2
  rw [pow_two]
  have hk : k+1 ≤ n := by change _ ≤ size p+k+1; omega
  omega

private theorem encodeAtInput_size (k : ℕ) (q : HermiteFraction × HermiteFraction) :
    size (walshFinalEncodeAtInput k q) = size q + 664*k + 28 := by
  unfold walshFinalEncodeAtInput
  simp only [size_prod,size_tally,tally_length,componentBits,fractionBits]
  omega

theorem walshFinalMark_uniform (k : ℕ) :
    ∃ C e : ℕ,
      let cost (p : WalshFinalCellInput) := C*(size p+k+1)^e
      BoundedTask cost cost send (fun p => send (walshFinalMark k p)) := by
  obtain ⟨C,e,h⟩ := walshFinalMark_bounded k
  let gauge (p : WalshFinalCellInput) := size p+k
  let b (p : WalshFinalCellInput) := C*(size p+1)^e
  let m (p : WalshFinalCellInput) := size (walshFinalCell p)
  let n (p : WalshFinalCellInput) := size (walshFinalEncodeAtInput k (walshFinalCell p))+k+1
  have ds : Dom gauge size := (Dom.base gauge).mono (fun p => by dsimp [gauge]; omega)
  have db : Dom gauge b := (Dom.const gauge C).mul ((ds.add (Dom.const gauge 1)).pow e)
  have dm : Dom gauge m := (walshFinalCell_poly.length).sub ds
  have dn : Dom gauge n := (dm.add (Dom.const gauge (665*k+29))).mono (fun p => by
    unfold n m
    rw [encodeAtInput_size]
    omega)
  have dq : Dom gauge (fun p => walshFinalEncodeBudget k (walshFinalEncodeAtInput k (walshFinalCell p))) :=
    ((Dom.const gauge 600000).mul (dn.pow 2)).mono (fun p => encodeBudget_le k _)
  have dt := (ds.add db).add ((Dom.const gauge 2).mul dm) |>.add dq
  obtain ⟨d,A,ha⟩ := dt
  refine ⟨A,d,h.mono ?_ ?_⟩
  · intro p
    exact (show b p + m p + _ ≤ _ by dsimp [b,m] at *; omega).trans (ha p)
  · intro p
    apply le_trans _ (ha p)
    simp only [max_le_iff]
    dsimp [b,m]
    omega

#print axioms walshFinalMark_uniform
#print axioms encodeBudget_le
#print axioms encodeAtInput_size
#print axioms walshFinalRows_size
#print axioms walshFinalRows_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

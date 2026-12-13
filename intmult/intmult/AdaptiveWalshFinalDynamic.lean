/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalRows
import OAI.Computability.NearSquareRoot.BoundedProgramForget

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

theorem walshRecordEncode_poly : Poly walshRecordEncode := by
  have stage : Poly walshRecordScale := walshRecordScale_easy.poly
  have h : Poly walshRationalMulAdd := by
    apply Poly.of_bound walshRationalMulAdd_bounded.forget
    refine ⟨2,1024,fun p => ?_⟩
    have hlen : p.2.1.1.2.length + p.2.1.2.length+1 ≤ size p+1 := by
      have hs : size p.2.1 = (2*p.2.1.1.2.length+3) + (2*p.2.1.2.length+1)+1 := by
        rw [size_prod,Grid.sign_area,Grid.dept,size_word]
      have h : size p = size p.1 + (size p.2.1+size p.2.2+1)+1 := rfl
      omega
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlen)
  exact stage.compose h

/-- Width and precision are live unary fields, so this is one command across
all precision parameters, rather than a separate compiled command per k. -/
abbrev WalshFinalDynamicInput := Tally × (Tally × WalshFinalCellInput)

def walshFinalDynamicMark (p : WalshFinalDynamicInput) : Dusk.Pair :=
  let q := walshFinalCell p.2.2
  Grid.spell (Grid.fit (p.1 ++ [()],
    (walshRecordEncode (p.1,p.2.1,q.1),walshRecordEncode (p.1,p.2.1,q.2))))

theorem walshFinalDynamicMark_poly : Poly walshFinalDynamicMark := by
  have q : Poly (fun p : WalshFinalDynamicInput => walshFinalCell p.2.2) :=
    (by fun_prop : Poly (fun p : WalshFinalDynamicInput => p.2.2)).compose walshFinalCell_poly
  have head : Poly (fun p : WalshFinalDynamicInput => (p.1,p.2.1)) := by fun_prop
  have r := (head.pair q.fstCompose)
  have rr : Poly (fun p : WalshFinalDynamicInput => (p.1,p.2.1,(walshFinalCell p.2.2).1)) :=
    r.compose (by fun_prop : Easy (fun p : (Tally × Tally) × HermiteFraction => (p.1.1,p.1.2,p.2))).poly
  have ii : Poly (fun p : WalshFinalDynamicInput => (p.1,p.2.1,(walshFinalCell p.2.2).2)) :=
    (head.pair q.sndCompose).compose (by fun_prop : Easy (fun p : (Tally × Tally) × HermiteFraction => (p.1.1,p.1.2,p.2))).poly
  have w : Poly (fun p : WalshFinalDynamicInput => p.1 ++ [()]) := by fun_prop
  exact (w.pair ((rr.compose walshRecordEncode_poly).pair (ii.compose walshRecordEncode_poly))).compose
    (Grid.fit_easy.compose Grid.spell_easy).poly

theorem walshFinalDynamicMark_bounded :
    ∃ C e : ℕ,
      let b (p : WalshFinalDynamicInput) := C*(size p+1)^e
      BoundedTask b (fun p => size p+b p) send (fun p => send (walshFinalDynamicMark p)) := by
  obtain ⟨_,⟨e,C,h⟩,task⟩ := walshFinalDynamicMark_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono h)⟩

theorem walshFinalDynamicMark_eq (k : ℕ) (p : WalshFinalCellInput) :
    walshFinalDynamicMark (tally (componentBits k), (tally (fractionBits k),p)) = walshFinalMark k p := by
  unfold walshFinalDynamicMark walshFinalMark walshFinalEncode walshFinalEncodeAtInput
  rw [walshPairedMark_eq_recordPair2]
  unfold walshRecordPair2
  have h : tally (componentBits k) ++ [()] = tally (componentBits k+1) := by
    unfold tally
    rw [List.replicate_add]
    rfl
  rw [h]

#print axioms walshFinalDynamicMark_eq
#print axioms walshFinalDynamicMark_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

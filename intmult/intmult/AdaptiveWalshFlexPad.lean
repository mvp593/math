/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexConjugate
import OAI.Computability.NearSquareRoot.PhysicalWalshXorInterior

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space Staff Carry PhysicalWalshNode PhysicalWalsh PhysicalWalshGrid
noncomputable section
set_option maxHeartbeats 430000

def raw (a : ℕ) (s : Shape) := SwapPrefix.length (a+1) 1 s
def padded (a : ℕ) (s : Shape) := SwapPrefix.paddedSize (a+1) 1 s
def cuts (a : ℕ) (s : Shape) := SwapPrefix.cuts (a+1) 1 s
def wide (a : ℕ) (s : Shape) := padded a s * (2*(s.w+1))

theorem raw_eq (a : ℕ) (s : Shape) : raw a s = count (a+1) s := by
  simp only [raw,SwapPrefix.length,PhysicalWalshNode.count,groups,Nat.div_one,max_eq_right (show 1 ≤ s.pref from s.pref_pos)]

theorem padded_eq (a : ℕ) (s : Shape) : padded a s = extent (a+1) s := by
  simp only [padded,SwapPrefix.paddedSize,extent,groups,Nat.div_one,max_eq_right (show 1 ≤ s.pref from s.pref_pos)]

theorem raw_le (a : ℕ) (s : Shape) : raw a s ≤ padded a s := SwapPrefix.length_le ..
theorem padded_le (a : ℕ) (s : Shape) : padded a s ≤ wide a s := Nat.le_mul_of_pos_right _ (by positivity)

theorem cuts_size (a : ℕ) (s : Shape) : size (cuts a s) ≤ 5*(wide a s+1) := by
  have := raw_le a s
  have := padded_le a s
  change size (tally (padded a s-raw a s),tally (raw a s)) ≤ _
  simp only [size_prod,size_tally,tally_length]; omega

variable {X : Type} {r : Regime X} {a : X → ℕ} {s : X → Shape}

theorem mintCuts (b : Known r a s) : Mint r (fun i => cuts (a i) (s i)) := by
  have active : Realizes r (fun i => grow (a i+1) (s i).level) := by
    convert (b.arity.plus (Realizes.fix 1)).times b.span using 1
    funext i
    unfold spanBits grow
    rw [Nat.mul_left_comm (a i+1) 2,← pow_succ',Nat.sub_add_cancel (b.level i)]
  have rows := ((Figure.natural 2).repeated active).multiplied b.low
  have real : Figure r (fun i => raw (a i) (s i)) := by
    simp only [raw_eq]; exact b.high.multiplied rows
  have pad : Figure r (fun i => padded (a i) (s i)) := by
    simp only [padded_eq]; exact ((Figure.natural 2).repeated b.high.short_log).multiplied rows
  exact (Mint.tally (pad.subtracted real)).pair (Mint.tally real)

variable (a s) (x : (i : X) → Data (s i))

theorem padRun :
    let V i := wide (a i) (s i)
    BoundedTask V V (fun i => send (cuts (a i) (s i), records (raw (a i) (s i)) (x i)))
      (fun i => send (records (padded (a i) (s i)) (SwapPrefix.extend (a i+1) 1 (s i) (x i)))) := by
  intro V
  let N i := raw (a i) (s i)
  let M i := padded (a i) (s i)
  let xs i := (List.range (N i)).map (x i)
  let z i := SwapPrefix.extend (a i+1) 1 (s i) (x i)
  have nonempty i : xs i ≠ [] := by
    intro h
    have t := congrArg List.length h
    simp only [xs,List.length_map,List.length_range,List.length_nil] at t
    exact (SwapPrefix.length_pos (a i+1) 1 (s i)).ne' t
  have append := Padding.appendZeros (Shape.w ∘ s) (fun i => M i-N i) xs nonempty
  have eq i : Padding.padded (M i-N i) ((List.range (N i)).map (x i)) = records (M i) (z i) :=
    SwapPrefix.pad_eq ..
  simp only [xs,List.length_map,List.length_range,List.map_map,eq] at append
  have bound i : (N i + (M i-N i)+1)*((s i).w+1) ≤ V i := by
    have h : N i ≤ M i := raw_le ..
    have hp : 0 < N i := SwapPrefix.length_pos ..
    change _ ≤ M i*(2*((s i).w+1))
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have drop := easyWithin V (Easy.snd (X:=Tally) (Y:=List Dusk.Pair))
    (fun i => (tally (N i),records (M i) (z i))) 10 (fun i => by
      have h : N i ≤ V i := (raw_le ..).trans (padded_le ..)
      have sz : size (records (M i) (z i)) ≤ 4*V i+1 := recordSize _
      simp only [size_prod,size_tally,tally_length]; omega)
  apply (append.compose drop).bound 2 1 <;> intro i <;> have := bound i <;> simp only [Function.comp_apply] <;> omega

theorem cropRun :
    let V i := wide (a i) (s i)
    BoundedTask V V (fun i => send (cuts (a i) (s i), records (padded (a i) (s i)) (x i)))
      (fun i => send (records (raw (a i) (s i)) (x i))) := by
  intro V
  let cut (p : (Tally × Tally) × List Dusk.Pair) := p.2.take p.1.2.length
  have run : Easy cut := (easy_cut ((Easy.fst.compose Easy.snd).pair Easy.snd)).compose Easy.fst
  have taken := easyWithin V run (fun i => (cuts (a i) (s i),records (padded (a i) (s i)) (x i))) 12 (fun i => by
    have sz : size (records (padded (a i) (s i)) (x i)) ≤ 4*V i+1 := recordSize _
    have h : size (cuts (a i) (s i)) ≤ 5*(V i+1) := cuts_size ..
    simp only [size_prod] at h ⊢; omega)
  have eq i : cut (cuts (a i) (s i),records (padded (a i) (s i)) (x i)) = records (raw (a i) (s i)) (x i) := by
    change ((List.range (padded (a i) (s i))).map (Dusk.mark ∘ x i)).take (tally (raw (a i) (s i))).length = _
    rw [tally_length,← List.map_take,List.take_range,Nat.min_eq_left (raw_le ..)]; rfl
  simp only [eq] at taken
  exact taken

#print axioms padRun
#print axioms cropRun
#print axioms mintCuts
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

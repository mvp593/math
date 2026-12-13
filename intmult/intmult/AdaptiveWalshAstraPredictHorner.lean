/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictWords
import AdaptiveWalshAstraPredictMint
import AdaptiveWalshAstraPredictCommon

/-! Uniform exact signed numerator tape in physical Horner order, including
nonzero-degree seed. Width, sign, denominator, degree and window offset are
computed, not advice. A second entry point below extracts the coefficient
for a given marker without producing the table. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Horner
open OAI.Computability.IntegerMultiplication Code Strip Staff Carry
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open private tallyToGrid tallyToGrid_poly from AdaptiveWalshWireProducersCoeffs
noncomputable section
set_option maxHeartbeats 1000000

def start (k : ℕ) : Grid.S :=
  Grid.plus (tallyToGrid (tally (walshQueryCount k/2)),Grid.neg (tallyToGrid (tally (walshWindowDegree k/2))))

theorem start_eq (k : ℕ) : Grid.whole (start k) = walshWindowStart k := by
  rw [start,Grid.plus_v,Grid.neg_r,tallyToGrid_value,tallyToGrid_value,tally_length,tally_length]
  unfold walshWindowStart walshWindowDegree
  omega

theorem start_le (k : ℕ) : |Grid.whole (start k)| ≤ ((walshQueryCount k+walshWindowDegree k:ℕ):ℤ) := by
  rw [start_eq,abs_le]; unfold walshWindowStart walshWindowDegree
  omega

theorem start_has : Mint.width.Has start := by
  have a := (Mint.queries.dividing (Realizes.fix 2)).thenDo tallyToGrid_poly
  have b := ((Mint.degree.dividing (Realizes.fix 2)).thenDo tallyToGrid_poly).ez Grid.easy_neg
  exact (a.pair b).ez Grid.easy_plus

def bits (k : ℕ) := Radix.width (walshQueryCount k+walshWindowDegree k) (walshWindowDegree k)

theorem bits_has : Realizes Mint.width bits := by
  have d := Mint.degree
  have o : Realizes Mint.width (fun _ => 1) := Realizes.fix 1
  have m := Mint.queries.plus d
  exact ((((d.plus o).plus d).plus (d.times d)).plus (((o.plus m).plus d).times d)).plus o

def buffer (k : ℕ) :=
  (Radix.evalBiased (start k,tally (walshWindowDegree k),tally (bits k)),tally (bits k))

theorem buffer_has : Mint.width.Has buffer :=
  ((start_has.pair (Mint.degree.pair bits_has)).thenDo Radix.evalBiased_poly).pair bits_has

def coefficient (k n : ℕ) := Radix.pick (buffer k,tally n)

theorem coefficient_correct (k n : ℕ) (h : n ≤ walshWindowDegree k) :
    hermiteFractionValid (coefficient k n) ∧ hermiteFractionValue (coefficient k n) = numeratorCoeff k n := by
  have t := Radix.pick_value _ (start_le k) _ n h
  dsimp only at t
  rw [start_eq] at t
  exact t

def order (k : ℕ) := walshWindowDegree k :: scheduledDescending (walshWindowDegree k)

theorem order_has : Mint.width.Has (fun k => (order k).map tally) := by
  have a : Poly down := by unfold down; fun_prop
  have b := ((Mint.degree.plus (Realizes.fix 1)).thenDo a)
  have e (d : ℕ) : down (tally (d+1)) = (d :: scheduledDescending d).map tally := by
    simp only [down,Tape.lined,scheduledDescending_eq,List.range_succ,List.map_append,
      List.reverse_append,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
      ← List.map_reverse,List.singleton_append]
  change Mint.width.Has (fun k => down (tally (walshWindowDegree k+1))) at b
  simp only [e] at b
  exact b

def table (k : ℕ) := (order k).map (coefficient k)

theorem table_has : Mint.width.Has table := by
  have b := (buffer_has.pair order_has).thenDo (Poly.push default default Radix.pick_poly)
  simp only [polyPush,List.map_map] at b
  exact b

theorem table_correct (k : ℕ) :
    (∀ q ∈ table k, hermiteFractionValid q) ∧
    (table k).map hermiteFractionValue = (order k).map (numeratorCoeff k) := by
  have valid (n : ℕ) (h : n ∈ order k) : n ≤ walshWindowDegree k := by
    simp only [order,scheduledDescending_eq,List.mem_cons,List.mem_reverse,List.mem_range] at h
    omega
  constructor
  · intro q h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact (coefficient_correct k n (valid n hn)).1
  rw [table,List.map_map]
  exact List.map_congr_left (fun n hn => (coefficient_correct k n (valid n hn)).2)

theorem table_bounded : ∃ d C : ℕ, let t (k : ℕ) := C * (k+1)^d
    BoundedTask t t (fun k => send (tally k)) (fun k => send (table k)) := Mint.bounded_of_has table_has

#print axioms coefficient_correct
#print axioms table_correct
#print axioms table_bounded
end
end AdaptiveTape.SharedExecution.AstraPredict.Horner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

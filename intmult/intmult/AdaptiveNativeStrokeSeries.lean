/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRoute
import AdaptiveNativeStrokeJoin

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) {I X Y Z V : Type}
  [Codec X] [Codec Y] [Codec Z] [Codec V] (w : I → WidePacket cutoff) (e : ℕ)

/-- A series keeps its true recursive trace. Only the *count* is
compared with the mathematical listing; the machine is free to enumerate
all destinations by an effective ranking rather than `Finset.toList`. -/
def Series (x : I → X) (y : I → Y) (n : I → ℕ) :=
  ∃ ps : I → List (Program H), Ribbon (fun j => budget parameter e (w j)) x y
    (fun j => paidCalls (w j) (ps j)) ∧ ∀ j, (paidLetters (w j) (ps j)).length = n j

namespace Series
variable {H w e} {x : I → X} {y : I → Y} {z : I → Z} {v : I → V} {n m : I → ℕ}

theorem localPass (a : NativeAstraChart.Pass (fun j => budget parameter e (w j)) x y) :
    Series H w e x y (fun _ => 0) := ⟨fun _ => [],Ribbon.closed a,fun _ => rfl⟩

theorem seq (a : Series H w e x y n) (b : Series H w e y z m) :
    Series H w e x z (fun j => n j + m j) := by
  obtain ⟨l,hl,sl⟩ := a
  obtain ⟨r,hr,sr⟩ := b
  refine ⟨fun j => l j ++ r j,?_,?_⟩
  · simp only [paidCalls,List.flatMap_append]; exact StrokeJoin.join hl hr
  · intro j; dsimp only; rw [← sl j,← sr j]; simp only [paidLetters,List.flatMap_append,List.length_append]

theorem pair (a : Series H w e x y n) (b : Series H w e z v m) :
    Series H w e (fun j => (x j,z j)) (fun j => (y j,v j)) (fun j => n j + m j) := by
  obtain ⟨l,hl,sl⟩ := a
  obtain ⟨r,hr,sr⟩ := b
  refine ⟨fun j => l j ++ r j,?_,?_⟩
  · simp only [paidCalls,List.flatMap_append]; exact StrokeJoin.joinPair hl hr
  · intro j; dsimp only; rw [← sl j,← sr j]; simp only [paidLetters,List.flatMap_append,List.length_append]

end Series

attribute [local instance] Slice.prime

theorem listedCount (i : WidePacket cutoff) {D : Type} [Fintype D]
    (l : List D) (hl : l.Perm (Finset.univ : Finset D).toList)
    (x : D → Cell H i) (op : D → Instr H i) :
    (paidLetters i (singles H i (l.flatMap fun a => entries H i (x a) (explicit H i (op a))))).length =
      (scheduleBy (explicit H i) (instrRoute H i id op)).length := by
  rw [paid_singles,List.flatMap_assoc,scheduleBy]
  have h := List.flatMap_congr (l := l) (fun d _ => letters H i (x d) (explicit H i (op d)))
  rw [h]
  exact (List.Perm.flatMap_right (fun d => AstraPivot.Gate.trace (explicit H i (op d))) hl).length_eq

#print axioms Series.localPass
#print axioms Series.seq
#print axioms Series.pair
#print axioms listedCount
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

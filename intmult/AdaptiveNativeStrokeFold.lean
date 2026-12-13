/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRoll

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeAstraChart InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 400000

/-- Close an empty-trace ribbon, using its own binder for the unreachable
recursive call. In particular the command runs under any ambient environment. -/
theorem Ribbon.toPass {I X Y : Type} [Codec X] [Codec Y] {E : I → ℕ} {x : I → X} {y : I → Y}
    (h : Ribbon E x y (fun _ => [])) : Pass E x y := by
  obtain ⟨s,hs,C,hC⟩ := h.term
  refine ⟨.tie s.cmd,C+1,?_⟩
  intro i env r b hr
  have child : ∀ q ∈ s.calls i, False := by simp [hs i]
  have run := s.run i s.cmd env (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun q hq => (child q hq).elim) r b hr
  rw [hs i] at run
  have cap := hC i
  unfold FrameStage.localCost at cap
  simp only [List.map_nil,List.sum_nil,childPeak_nil,Nat.add_zero] at run
  rw [Nat.add_mul,one_mul]
  exact run.tie.mono (by omega) (by omega) (by omega)

namespace StrokeFold
variable {I X Y : Type} [Codec X] [Codec Y] {S K : I → Type}
  (store : ∀ i, S i → Y) (tag : ∀ i, K i → X) (step : ∀ i, S i → K i → S i)

abbrev Event (S K : I → Type) := Σ i, S i × K i
abbrev before (u : Event S K) := store u.1 u.2.1
abbrev after (u : Event S K) := store u.1 (step u.1 u.2.1 u.2.2)

def events (i : I) : S i → List (K i) → List (Event S K)
  | _, [] => []
  | s, k::ks => ⟨i,s,k⟩ :: events i (step i s k) ks

theorem chain (i : I) (s : S i) (ks : List (K i)) :
    OpenFold.Chain (before store) (after store step) (store i s)
      (events step i s ks) (store i (ks.foldl (step i) s)) := by
  induction ks generalizing s with
  | nil => exact .nil _
  | cons k ks ih =>
    exact OpenFold.Chain.cons (x := before (K := K) store) (y := after store step)
      (⟨i,s,k⟩ : Event S K) (ih (step i s k))

theorem labels (i : I) (s : S i) (ks : List (K i)) :
    (events step i s ks).map (fun u => tag u.1 u.2.2) = ks.map (tag i) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => rw [events,List.map_cons,List.map_cons,ih]

theorem index (i : I) (s : S i) (ks : List (K i)) {u : Event S K} (h : u ∈ events step i s ks) :
    u.1 = i := by
  induction ks generalizing s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons k ks ih =>
    rw [events,List.mem_cons] at h
    rcases h with rfl|h
    · rfl
    · exact ih _ h

/-- One local scan for a row from its scalar instruction list. The
ordered call-free chain is charged at the wider budget exactly once. -/
theorem fold {E F : I → ℕ} (s : ∀ i, S i) (ks : ∀ i, List (K i))
    (h : Pass (fun u : Event S K => E u.1)
      (fun u => (tag u.1 u.2.2,before store u)) (after store step))
    (hn : NativeAstraChart.Fits F (fun i => (ks i).length * (E i + 1)))
    (hz : NativeAstraChart.Fits F (fun i => size (store i ((ks i).foldl (step i) (s i))))) :
    Pass F (fun i => ((ks i).map (tag i),store i (s i)))
      (fun i => store i ((ks i).foldl (step i) (s i))) := by
  let p : I → OpenFold.Path (before (K := K) store) (after store step) := fun i =>
    ⟨_,_,_,chain store step i (s i) (ks i)⟩
  have len : NativeAstraChart.Fits F (fun i => (p i).schedule.length * (E i + 1)) := by
    refine hn.mono ?_
    intro i
    have a := congrArg List.length (labels tag step i (s i) (ks i))
    simp only [List.length_map] at a
    exact Nat.mul_le_mul_right _ a.le
  have r := (Ribbon.closed h).roll (D := E) p
    (fun i u hu => (congrArg E (index step i (s i) (ks i) hu)).le) len hz
  have empty {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
    induction l <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.nil_append]
  simp only [p,labels,empty] at r
  exact r.toPass

#print axioms Ribbon.toPass
#print axioms fold
end StrokeFold
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

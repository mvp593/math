/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDock

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Tape.Credit
open private in_plan from AdaptiveWalshAstraPredictDeterministic
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024

structure Chips (P : Parent) (o : Ops P) (g s l m t : Cmd) (G S L M T : ℕ) : Prop where
  good : Route.Good P P.k
  front : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ f ∈ freeList P.k,
    ∀ x : P.Bank, Routes.Local l L P (n,.source f) (bank x) (bank (o.front f x))
  back : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ f ∈ freeList P.k,
    ∀ y a : P.Bank, Routes.Local t T P (n,.commit f) (.fork (bank y) (bank a)) (bank (o.back f y a))
  gather : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ i < chargedRectCount P.k,
    ∀ q : Query P.k, ∀ x : P.Bank, Routes.Local g G P (n,.prepare i q.1.val q.2)
      (bank x) (bank (o.gather i q.1.val q.2 x))
  scatter : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ i < chargedRectCount P.k,
    ∀ q : Query P.k, ∀ y a : P.Bank, Routes.Local s S P (n,.collect i q.1.val q.2)
      (.fork (bank y) (bank a)) (bank (o.scatter i q.1.val q.2 y a))
  middle : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ f ∈ freeList P.k,
    ∀ y : P.Bank, Routes.Local m M P (n,.deliver f) (bank y) (bank (o.middle f y))

private theorem charged_mem {P : Parent} {n i : ℕ} (hn : n ∈ scheduledDescending (walshWindowDegree P.k))
    (hi : i < chargedRectCount P.k) (q : Query P.k) :
    (n,Kind.prepare i q.1.val q.2) ∈ plan P.k ∧ (n,Kind.collect i q.1.val q.2) ∈ plan P.k := by
  have eq : q ∈ scheduledChargedEntries P.k := by
    exact List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,List.mem_finRange _,rfl⟩⟩
  have aux (b : Block P.k) (h : b ∈ common n i q) : b ∈ plan P.k :=
    in_plan P hn (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr ⟨q,eq,h⟩⟩))
  exact ⟨aux _ List.mem_cons_self,aux _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem free_mem {P : Parent} {n : ℕ} (hn : n ∈ scheduledDescending (walshWindowDegree P.k))
    {f : Rect P.k} (hf : f ∈ freeList P.k) {b : Block P.k} (hb : b ∈ sides n f) : b ∈ plan P.k :=
  in_plan P hn (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hb⟩))

private def pick (g s l m t : Cmd) : ℕ → Cmd
  | 2 => g
  | 3 => s
  | 4 => l
  | 5 => m
  | _ => t

theorem compile (g s l m t : Cmd) (G S L M T : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ P : Parent, ∀ o : Ops P, Chips P o g s l m t G S L M T →
    ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ saved x, Boundaries o saved x n cmd K := by
  obtain ⟨a,A,ha⟩ := Dock.gather.run
  obtain ⟨b,B,hb⟩ := Dock.scatter.run
  obtain ⟨c,C,hc⟩ := Dock.middle.run
  let U := A G+B S+A L+C M+B T
  obtain ⟨cmd,K,d⟩ := dispatch (pick (a g) (b s) (a l) (c m) (b t)) U 6
  refine ⟨cmd,K,?_⟩
  intro P o h n hn saved x
  constructor
  · intro i hi q z
    let v : Frame := ⟨P,h.good,_,(charged_mem (P := P) hn hi q).1,saved,x,z,x⟩
    apply d P _ (by simp [opcode,mark,pin])
    simp only [work,base,read_back]
    exact raise (ha g G v (o.gather i q.1.val q.2 x) (h.gather n hn i hi q x)) (by unfold U; omega)
  · intro i hi q z y
    let v : Frame := ⟨P,h.good,_,(charged_mem (P := P) hn hi q).2,saved,x,z,y⟩
    apply d P _ (by simp [opcode,mark,pin])
    simp only [work,exposed,read_back]
    exact raise (hb s S v (o.scatter i q.1.val q.2 y z) (h.scatter n hn i hi q y z)) (by unfold U; omega)
  · intro f hf z
    let v : Frame := ⟨P,h.good,(n,.source f),free_mem (P := P) hn hf List.mem_cons_self,saved,x,z,x⟩
    apply d P _ (by simp [opcode,mark,pin])
    simp only [work,base,read_back]
    exact raise (ha l L v (o.front f x) (h.front n hn f hf x)) (by unfold U; omega)
  · intro f hf z y
    let v : Frame := ⟨P,h.good,(n,.deliver f),free_mem (P := P) hn hf (by simp [sides]),saved,x,z,y⟩
    apply d P _ (by simp [opcode,mark,pin])
    exact raise (hc m M v (o.middle f y) (h.middle n hn f hf y)) (by unfold U; omega)
  · intro f hf z y
    let v : Frame := ⟨P,h.good,(n,.commit f),free_mem (P := P) hn hf (by simp [sides]),saved,x,z,y⟩
    apply d P _ (by simp [opcode,mark,pin])
    simp only [work,exposed,read_back]
    exact raise (hb t T v (o.back f y z) (h.back n hn f hf y z)) (by unfold U; omega)

#print axioms compile
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

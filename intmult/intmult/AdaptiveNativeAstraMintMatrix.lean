/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintFlip
import AdaptiveNativeAstraMintSegment

/-! Move between label-major and shift-major physical tapes, using exactly
one reversible narrow transpose. A logical cell is a C*S-record block. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable {I X A : Type} [Codec X] [Codec A] {R P T N B : I → ℕ} {x : I → X}

structure Rulers (R N P T : I → ℕ) (x : I → X) : Prop where
  pre : ∀ i, 0 < P i
  positive : ∀ i, 0 < R i
  tail : ∀ i, 0 < T i
  split : ∀ i, P i * R i * T i = N i
  p : Fast R N x (fun i => tally (P i))
  r : Fast R N x (fun i => tally (R i))
  t : Fast R N x (fun i => tally (T i))
  pr : Fast R N x (fun i => tally (P i * R i))

namespace Rulers

theorem via {Y : Type} [Codec Y] {y : I → Y} (h : Rulers R N P T x) (g : Fast R N y x) :
    Rulers R N P T y := ⟨h.pre,h.positive,h.tail,h.split,g.thenDo h.p,g.thenDo h.r,
      g.thenDo h.t,g.thenDo h.pr⟩

theorem swap (h : Rulers R N P T x) : Fast R N x (fun i => tally (R i * P i)) :=
  h.pr.eq fun _ => congrArg tally (Nat.mul_comm ..)

theorem total (h : Rulers R N P T x) : Cost R N (fun i => P i * R i * T i) :=
  (Cost.vol R N).mono (fun i => (h.split i).le)

theorem switched (h : Rulers R N P T x) : Cost R N (fun i => R i * P i * T i) :=
  h.total.mono (fun i => by rw [Nat.mul_comm (R i)])

end Rulers

namespace Matrix
open Narrow
variable (f : (i : I) → Fin (R i) → Fin (P i) → List A)

def labels (i : I) := (outer f i).flatten.flatten

def shifts (i : I) := (inner f i).map List.flatten

theorem dim (ht : ∀ i j u, (f i j u).length = T i) (i : I) :
    (labels f i).length = P i * R i * T i := by
  have h : ∀ a ∈ (outer f i).flatten, a.length = T i := by
    intro a ha; obtain ⟨r,hr,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; apply ht
  have w : ∀ r ∈ outer f i, r.length = R i := by
    intro r hr; obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr; rw [List.length_ofFn]
  rw [labels,flat_length h,flat_length w,outer,List.length_ofFn]

theorem labels_fit (h : Rulers R N P T x) (ht : ∀ i j u, (f i j u).length = T i)
    (hb : ∀ i j u a, a ∈ f i j u → size a ≤ B i) (db : Dom R B) : Fits R N (labels f) := by
  refine ((Cost.const R N 1).add ((Cost.vol R N).factor (db.add (Dom.const _ 1)))).mono ?_
  intro i; rw [← h.split i,← dim f ht]
  apply sizeList; intro a ha
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp ha
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl; exact hb _ _ _ _ hm

theorem outward (h : Rulers R N P T x) (ht : ∀ i j u, (f i j u).length = T i)
    (hx : Fast R N x (labels f)) : Fast R N x (outer f) := by
  refine segment h.p h.r h.pr h.t h.total (outer f) (fun _ => List.length_ofFn) ?_ ?_ hx
  · intro i r hr; obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr; rw [List.length_ofFn]
  intro i r hr a ha; obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact ht i j u

theorem inward (h : Rulers R N P T x) (ht : ∀ i j u, (f i j u).length = T i)
    (hx : Fast R N x (shifts f)) : Fast R N x (inner f) := by
  have flat : Fast R N x (fun i => (inner f i).flatten.flatten) := by
    refine (hx.thenDo (Fast.easy hx.finish Easy.flatten)).eq ?_
    intro i; unfold shifts; generalize inner f i = l
    induction l <;> simp_all only [List.flatten_nil,List.map_nil,List.map_cons,List.flatten_cons,List.flatten_append]
  refine segment h.r h.p h.swap h.t h.switched (inner f) (fun _ => List.length_ofFn) ?_ ?_ flat
  · intro i r hr; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr; rw [List.length_ofFn]
  intro i r hr a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp ha; exact ht i j u

theorem route (h : Rulers R N P T x) (ht : ∀ i j u, (f i j u).length = T i)
    (hb : ∀ i j u a, a ∈ f i j u → size a ≤ B i) (db : Dom R B) :
    Fast R N (fun i => (x i,labels f i)) (shifts f) ∧
    Fast R N (fun i => (x i,shifts f i)) (labels f) := by
  have hs i j u : size (f i j u) ≤ blockSize (T i) (B i) := by
    have he := sizeList _ (hb i j u); rw [ht] at he; exact he
  obtain ⟨forw,back⟩ := reversible f hs (outer_cost h.pre h.positive h.tail h.split db)
  have enter := h.p.start.pair (labels_fit f h ht hb db)
  have e := h.via (Fast.easy enter Easy.fst)
  have packed := outward f e ht (Fast.easy enter Easy.snd)
  have flipped := (e.r.pair packed).thenDo forw
  have ready : Fast R N (fun i => (x i,labels f i)) (shifts f) :=
    flipped.thenDo (Fast.easy flipped.finish Easy.flatten.mapping)
  refine ⟨ready,?_⟩
  have leave := h.p.start.pair ready.finish
  have l := h.via (Fast.easy leave Easy.fst)
  have re := inward f l ht (Fast.easy leave Easy.snd)
  have done := ((l.r.pair l.p).pair re).thenDo back
  exact done.thenDo (Fast.easy done.finish (Easy.flatten.compose Easy.flatten))

#print axioms route
end Matrix
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

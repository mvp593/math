/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriBank

/-! One linear-volume sweep. Neither the moving modulus `n` nor the
spectator count is put into the polynomial parameter `R`. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open AstraMint
variable {I A X : Type} [Codec A] [Codec X] {R N p n s B : I → ℕ}
  {x : (i : I) → Grid (p i) (n i) (s i) A} {a : I → X}

structure Start (R N : I → ℕ) (a : I → X) (x : (i : I) → Grid (p i) (n i) (s i) A) : Prop where
  positive : ∀ i, 0 < s i
  volume : ∀ i, p i*n i*s i ≤ N i
  pre : Fast R N a (fun i => tally (p i))
  radix : Fast R N a (fun i => tally (n i))
  tail : Fast R N a (fun i => tally (s i))
  payload : Fast R N a (fun i => bank (x i))

namespace Start
variable (h : Start R N a x)
include h

theorem total : Cost R N (fun i => p i*n i*s i) := (Cost.vol R N).mono h.volume

theorem rows : Fast R N a (fun i => fibers (x i)) := by
  have c := h.total.mono (b := fun i => p i*n i) fun i => Nat.le_mul_of_pos_right _ (h.positive i)
  have l := Fast.lengths h.pre h.radix c
  have pq : Fast R N a (fun i => tally (p i*n i)) := by
    refine (l.thenDo (Fast.easy l.finish Easy.flatten)).eq ?_
    intro i; rw [← recover_tally (List.flatten _)]
    congr 1; rw [flat_length (w := n i),List.length_replicate]
    intro t ht
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    exact tally_length _
  refine segment h.pre h.radix pq h.tail h.total (fun i => fibers (x i))
    (fun _ => List.length_ofFn) ?_ ?_ h.payload
  · intro i r hr; obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hr; exact length_tab _
  intro i r hr t ht; obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp ht; exact List.length_ofFn

variable [∀ i, NeZero (n i)]

theorem sign : Fast R N a (fun i => bank (permute (fun _ z => -z) (x i))) := by
  have q := h.rows.thenDo (Fast.easy h.rows.finish flip_easy.mapping)
  refine (q.thenDo (Fast.easy q.finish (Easy.flatten.compose Easy.flatten))).eq ?_
  intro i; rw [flip_rows]; rfl

theorem shift {d : (i : I) → Fin (p i) → ZMod (n i)}
    (hd : Fast R N a (fun i => offsets (d i))) :
    Fast R N a (fun i => bank (permute (fun u z => z + d i u) (x i))) := by
  have q := hd.pair h.rows
  have k := q.thenDo (Fast.easy q.finish (easy_lock slide slide_easy [] []))
  refine (k.thenDo (Fast.easy k.finish (Easy.flatten.compose Easy.flatten))).eq ?_
  intro i; rw [slide_rows]; rfl

end Start

#print axioms Start.rows
#print axioms Start.sign
#print axioms Start.shift
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

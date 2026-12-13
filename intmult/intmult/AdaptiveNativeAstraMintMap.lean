/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintList
import OAI.Computability.NearSquareRoot.PhysicalWalshMint

/-! Independent streaming mint of a varying number of long control records.
Only the input instructions are cloned. The produced controls, including
both spectator dimensions, are charged once by their actual serialized size. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open OAI.Computability.NearSquareRoot.PhysicalWalsh
set_option maxHeartbeats 900000
variable {I X Y A : Type} [Codec X] [Codec Y] {r : Regime I}

theorem mintTest {x : I → X} {b : I → Prop} (c : Classified r b)
    (yes : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      (∀ k, b (u k)) → Mint s (fun k => x (u k)))
    (no : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      (∀ k, ¬b (u k)) → Mint s (fun k => x (u k))) : Mint r x := by
  obtain ⟨f,h,e⟩ := c
  let Y := {i : I // f i = true}
  let N := {i : I // f i = false}
  have a {Z : Type} (g : Z → I) : Access r (r.pull g) g := ⟨Dom.base _,Regime.self⟩
  obtain ⟨t,⟨d,C,H⟩,hy⟩ := yes (a (Subtype.val : Y → I)) (fun k => (e _).mpr k.property)
  obtain ⟨v,⟨l,B,G⟩,hn⟩ := no (a (Subtype.val : N → I)) (fun k h => by
    have eq := (e _).mp h; rw [k.property] at eq; contradiction)
  have t' := (Dom.const r.scale C).mul (((Dom.base _).add (Dom.const _ 1)).pow d)
  have v' := (Dom.const r.scale B).mul (((Dom.base _).add (Dom.const _ 1)).pow l)
  obtain ⟨b,hb,run⟩ := h.pair (show r.Has r.header from Regime.self)
  refine ⟨_,hb.add (t'.add v'),?_⟩
  have cmd := Task.control (a := fun i => (C*(r.scale i+1)^d + B*(r.scale i+1)^l) + size (x i))
    (f := r.header) (g := send ∘ x) f
    (hn.mono (fun k => Nat.add_le_add ((G k).trans (Nat.le_add_left ..)) le_rfl))
    (hy.mono (fun k => Nat.add_le_add ((H k).trans (Nat.le_add_right ..)) le_rfl))
  exact (run.compose cmd).conform (fun _ => (Nat.add_assoc ..).symm) (fun _ => rfl) (fun _ => rfl)

private theorem payMap (l : List A) (f : A → Y) (D : ℕ) :
    costSum (fun j => D + size (f j)) l ≤ l.length * D + size (l.map f) := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,size_cons,costSum_cons,List.length_cons,Nat.succ_mul]; omega

theorem mintMap [Inhabited X] {l : I → List A} {f : I → A → X}
    (h : r.Has (fun i => (l i).map (f i))) (g : I → A → Y)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → A, (∀ k, j k ∈ l (u k)) → s.Has (fun k => f (u k) (j k)) →
      Mint s (fun k => g (u k) (j k))) : Mint r (fun i => (l i).map (g i)) := by
  let J := {z : I × A // z.2 ∈ l z.1}
  let u (z : J) := z.val.1
  let j (z : J) := z.val.2
  let wire (i : I) (x : A) := (r.header i,f i x)
  have ready : r.Has (fun i => (l i).map (wire i)) :=
    mapped h wire (fun a _ _ hf => (show _ from a.has (x := r.header) Regime.self).pair hf)
  have gauge : Dom (fun z : J => r.scale (u z)) (fun z => size (wire (u z) (j z))) :=
    ((extent ready).map u).mono (fun z => (size_bel
      (List.mem_map_of_mem (f := wire (u z)) z.property)).le)
  let s : Regime J := ⟨fun z => r.scale (u z),fun z => send (wire (u z) (j z)),gauge⟩
  have input : s.Has (fun z => wire (u z) (j z)) := Regime.self
  have a : Access r s u := ⟨Dom.base _,fpart input⟩
  obtain ⟨t,⟨d,C,ht⟩,cmd⟩ := step a j (fun z => z.property) (spart input)
  let unit i := C * (r.scale i+1)^d
  let pay i x := unit i + size (g i x)
  have m := Task.mapTask I (fun i x => send (wire i x)) (fun i x => send (g i x))
    (a := pay) (B := fun i x => x ∈ l i)
    (cmd.mono (fun z => Nat.add_le_add (ht z) le_rfl))
  have H := (m.on (fun i => ⟨(i,l i),fun _ hx => hx⟩)).conform
    (b' := fun i => costSum (pay i) (l i) + size ((l i).map (wire i)))
    (p' := fun i => send ((l i).map (wire i))) (q' := fun i => send ((l i).map (g i)))
    (fun i => by simp only [size,← Task.forest_send,Task.forest_map])
    (fun i => by rw [← Task.forest_send,Task.forest_map])
    (fun i => by rw [← Task.forest_send,Task.forest_map])
  have hl : Realizes r (fun i => (l i).length) := by simpa only [List.length_map] using hlen h
  have cost : Dom r.scale unit := (Dom.const _ C).mul (((Dom.base _).add (Dom.const _ 1)).pow d)
  have total := ((diameter _ hl).mul cost).add (extent ready)
  obtain ⟨b,hb,start⟩ := ready
  refine ⟨_,hb.add total,(start.compose H).mono ?_⟩
  intro i; have he := payMap (l i) (g i) (unit i); dsimp only [pay]; omega

#print axioms mintMap
#print axioms mintTest
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

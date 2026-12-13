/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSwap

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Staff Carry Space PhysicalWalsh PhysicalWalshNode
open _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 440000

variable {X : Type} {r : Regime X} {g : X → Grid} {s w : X → ℕ}

theorem swapMint (hg : r.Has (fun i => (g i).header)) (hs : Figure r s)
    (hw : Realizes r (fun i => w i+1)) : Mint r (fun i => swapKey (g i) (s i) (w i)) := by
  have p : Realizes r (fun i => (g i).pre) := hg.ez Easy.fst
  have gap : Realizes r (fun i => (g i).gap) := hg.ez (Easy.snd.compose Easy.fst)
  have n : Realizes r (fun i => (g i).wing) := hg.ez (Easy.snd.compose Easy.snd)
  have rows : Figure r (fun i => (g i).grid.count) := by
    simp_rw [SlotSwap.geometry_count]
    exact (Figure.natural 2).repeated (((p.plus n).plus gap).plus n)
  have bits := (Figure.natural 2).multiplied (Figure.of_spoken hw)
  exact ((Mint.tally rows).pair (Mint.tally (hs.multiplied bits))).pair
    ((Mint.of_has hg).pair ((Mint.tally (rows.multiplied hs)).pair (Mint.tally bits)))

private theorem sizeKey (z : Grid) (b w : ℕ) (hb : 0 < b) :
    size (swapKey z b w) ≤ 32 * (z.grid.count*b*(2*(w+1))) := by
  have h : z.pre+z.wing+z.gap+z.wing < z.grid.count := by
    rw [SlotSwap.geometry_count]; exact Nat.lt_two_pow_self
  have hz : 0 < z.grid.count := by omega
  have main := Nat.le_mul_of_pos_right z.grid.count hb
  have aux := Nat.le_mul_of_pos_left b hz
  have row := Nat.le_mul_of_pos_left (2*(w+1)) hb
  have col := Nat.le_mul_of_pos_left (b*(2*(w+1))) hz
  have base := Nat.le_mul_of_pos_right (z.grid.count*b) (show 0 < 2*(w+1) by positivity)
  simp only [swapKey,dims,SlotSwap.Geometry.header,size_prod,size_tally,tally_length]
  rw [Nat.mul_assoc z.grid.count b] at base ⊢
  omega

theorem recordSize {n w : ℕ} (f : ℕ → Dusk.Grain w) :
    (send (records n f)).count ≤ 4*(n*(2*(w+1)))+1 := by
  have z := Padding.marks_size ((List.range n).map f)
  rw [List.map_map,List.length_map,List.length_range] at z
  change size ((List.range n).map (Dusk.mark ∘ f)) ≤ _
  rw [z]; ring_nf; omega

/-- The only runtime input in addition to the bank is the compact regime
header. Its polynomial setup is paid from the total bank, not each record. -/
theorem swapOn (p : InterchangeProgram) (hg : r.Has (fun i => (g i).header))
    (hs : Figure r s) (hw : Realizes r (fun i => w i+1)) (pos : ∀ i, 0 < s i) :
    ∃ d : ℕ, ∀ {Y : Type} (pick : Y → X) (f : (y : Y) → ℕ → Dusk.Grain (w (pick y))),
      let m y := (g (pick y)).grid.count * s (pick y)
      let V y := m y * (2*(w (pick y)+1))
      (∀ y, (r.scale (pick y)+1)^d ≤ V y) →
      BoundedTask (fun y => V y * swapRate p (g (pick y)).wing)
        (fun y => V y * wingRoom (g (pick y)).wing)
        (fun y => .fork (r.header (pick y)) (send (records (m y) (f y))))
        (fun y => send (records (m y) (f y ∘ swapped (g (pick y)) (s (pick y))))) := by
  obtain ⟨d,C,h⟩ := (swapMint hg hs hw).bounded
  refine ⟨d,?_⟩
  intro Y pick f m V fit
  let T y := V y * swapRate p (g (pick y)).wing
  let S y := V y * wingRoom (g (pick y)).wing
  let B y := C*(r.scale (pick y)+1)^d + size (swapKey (g (pick y)) (s (pick y)) (w (pick y)))
  have paid y : B y ≤ C*V y + 32*V y :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (fit y)) (sizeKey _ _ _ (pos _))
  have space y : V y ≤ S y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have time y : V y ≤ T y := (space y).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have pre := (h.on pick).left (fun y => send (records (m y) (f y)))
  have body := recordSwap p (g ∘ pick) (s ∘ pick) (w ∘ pick) (fun _ => pos _) f
  apply (pre.compose body).bound (C+40) (C+40)
  · intro y
    change B y + T y + 1 ≤ (C+40)*(T y+1)
    have := (paid y).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (time y)) (Nat.mul_le_mul_left _ (time y)))
    rw [Nat.add_mul,Nat.mul_succ]; omega
  · intro y
    change max (B y + (send (records (m y) (f y))).count) (S y) + 1 ≤ (C+40)*(S y+1)
    have := (paid y).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (space y)) (Nat.mul_le_mul_left _ (space y)))
    have sz : (send (records (m y) (f y))).count ≤ 4*V y+1 := recordSize _
    have := space y
    rw [Nat.add_mul,Nat.mul_succ]; omega

#print axioms swapOn
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

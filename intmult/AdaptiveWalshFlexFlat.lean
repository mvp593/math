/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFold
import AdaptiveWalshFlexOpcode
import AdaptivePositionSharpRate

/-! Sharp, flat-to-flat, whole-field XOR. Both spectator layouts may vary
with the input; the command does not specialize to the arity or field size. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Staff
open PhysicalWalsh.XorSweep Space AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 450000

abbrev Field (A U : Type) (n : ℕ) := A → (Fin n → Bool) → U → Bead

def deck {A U : Type} (s : Series A) (k : ℕ) (u : Series U) (f : Field A U k) :=
  strip ((s.cart (line 2 k)).cart u) (fun z => f z.1.1 (prefixBit z.1.2) z.2)

def toggle {A U : Type} {n : ℕ} (f : Field A U n) : Field A U n :=
  fun a => f a ∘ directed (gate (n / 3))

private theorem pack {A U : Type} (s : Series A) (n : ℕ) (u : Series U) (f : Field A U n) :
    stripe s (fun a => packet (k := n) (w := u.count) (fun z i => f a z (u.follow i))) =
    stripe s (fun a => stripe (line 2 n) (fun b => strip u (f a (prefixBit b)))) := by
  apply congrArg (stripe s); funext a
  apply congrArg (stripe (line 2 n)); funext b
  exact stripe_natural_follow u (fun v => send (f a (prefixBit b) v))

theorem flatXor (p : InterchangeProgram) {X : Type} {r : Regime X} {A U : X → Type}
    {s : (x : X) → Series (A x)} {u : (x : X) → Series (U x)} {k : X → ℕ}
    (hs : Station r s) (hk : Realizes r k) (hu : Station r u) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X)
      (f : (y : Y) → Field (A (pick y)) (U (pick y)) (k (pick y))),
      (∀ y, H * (r.scale (pick y)+1)^D ≤ min (s (pick y)).count (u (pick y)).count) →
      let rate y := _root_.AdaptiveTape.PositionSharpRate.table p.packetTimeConstant (k (pick y))
      (∀ y, 25 * rate y ≤ (s (pick y)).count) →
      let V y := volume (s (pick y)).count (k (pick y)) (u (pick y)).count
      BoundedTask (fun y => V y * rate y) V
        (fun y => .fork (r.header (pick y)) (deck (s (pick y)) (k (pick y)) (u (pick y)) (f y)))
        (fun y => deck (s (pick y)) (k (pick y)) (u (pick y)) (toggle (f y))) := by
  have hc := p.packetTimeConstant_pos.le
  obtain ⟨c, op⟩ := p.dispatch
  obtain ⟨d,h,run⟩ := aligned (_root_.AdaptiveTape.PositionSharpRate.opcode_positive hc) op hs hk
  obtain ⟨e,frame⟩ := foldOn hs (Adic.terminal (p := 2) (by decide) k hk) hu
  refine ⟨max d e,h+1,?_⟩
  intro Y pick f reserve rate high V
  let S y := s (pick y)
  let K y := k (pick y)
  let L y := u (pick y)
  let T y := line 2 (K y)
  let w y := (L y).count
  have room (y : Y) : (r.scale (pick y)+1)^e ≤ min (S y).count (L y).count := by
    apply le_trans _ (reserve y)
    rw [Nat.succ_mul]
    exact (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)).trans (Nat.le_add_left ..)
  have low (y : Y) : h * (r.scale (pick y)+1)^d ≤ w y :=
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))).trans
      ((reserve y).trans (min_le_right ..))
  have fit (y : Y) : (S y).count * (T y).count * (L y).count ≤ V y := by
    simp only [V,volume,S,T,K,L,lineSize,Nat.mul_assoc, le_refl]
  have folded := frame pick V (fun y => (room y).trans (min_le_left ..))
    (fun y => (room y).trans (min_le_right ..)) fit
  let view (g : (y : Y) → Field (A (pick y)) (U (pick y)) (K y))
      (y : Y) (z : A (pick y) × Block 2 (K y)) := g y z.1 (prefixBit z.2)
  let out y := toggle (f y)
  have first := (folded (view f)).1
  have last := (folded (view out)).2
  have clock (y : Y) : (4 + 3 * guardWidth (K y)) * _root_.AdaptiveTape.PositionSharpRate.opcode p.packetTimeConstant (K y) ≤
      25 * rate y := by
    change _ ≤ 25 * ((1 + Nat.clog 2 (K y+1)) * _root_.AdaptiveTape.PositionSharpRate.opcode p.packetTimeConstant (K y))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold guardWidth; omega)
  have core := run pick w (fun y => 25 * rate y) (fun y a z i => f y a z ((L y).follow i)) low clock high
  have body : BoundedTask (fun y => V y * (25 * rate y + 1)) V
      (fun y => .fork (r.header (pick y)) (nested S T L (view f) y)) (nested S T L (view out)) :=
    core.conform (fun _ => rfl) (fun _ => rfl)
      (fun y => congrArg (Tree.fork _) (pack (S y) (K y) (L y) (f y)))
      (fun y => pack (S y) (K y) (L y) (out y))
  apply ((first.compose body).compose last).bound 28 1
  · intro y
    have hz : V y ≤ V y * rate y := Nat.le_mul_of_pos_right _ (_root_.AdaptiveTape.PositionSharpRate.table_positive hc _)
    rw [Nat.mul_succ, Nat.mul_left_comm (V y) 25]; omega
  · intro y; simp

#print axioms flatXor
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

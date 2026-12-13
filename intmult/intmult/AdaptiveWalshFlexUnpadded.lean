/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPad

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space Staff Carry PhysicalWalshNode PhysicalWalsh
open _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 450000
variable {X : Type} {r : Regime X} {a : X → ℕ} {s : X → Shape}

theorem cover (a : ℕ) (s : Shape) (ha : 4 ≤ a) (hl : 0 < s.level) : 2^(a/2-2) ≤ wide a s := by
  apply le_trans _ (padded_le ..)
  rw [padded_eq,← balanced_size ha s hl]
  apply le_trans ((reserves a s).trans (min_le_left ..))
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos s.suff_pos (Nat.two_pow_pos _)))

theorem within (p : InterchangeProgram) (a : ℕ) (s : Shape) :
    wide a s ≤ deckSize a s ∧ deckSize a s ≤ ticks p a s := by
  simp only [wide,padded_eq]
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _),
    Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))⟩

theorem frameCuts (p : InterchangeProgram) (b : Known r a s) :
    ∃ d : ℕ, ∀ {Y : Type} (pick : Y → X) (f : (y : Y) → Data (s (pick y))) (n : Y → ℕ) (out : Y → Tree),
    let V y := wide (a (pick y)) (s (pick y))
    (∀ y, (r.scale (pick y)+1)^d ≤ V y) → (∀ y, n y ≤ padded (a (pick y)) (s (pick y))) →
    BoundedTask V V (fun y => send (cuts (a (pick y)) (s (pick y)),records (n y) (f y))) out →
    Shared (fun y => ticks p (a (pick y)) (s (pick y))) (fun y => deckSize (a (pick y)) (s (pick y)))
      (r.header ∘ pick) (fun y => send (records (n y) (f y))) out := by
  obtain ⟨d,C,run⟩ := (mintCuts b).bounded
  refine ⟨d,?_⟩
  intro Y pick f n out V fit hn body
  let B y := C*(r.scale (pick y)+1)^d + size (cuts (a (pick y)) (s (pick y)))
  have paid y : B y ≤ C*V y + 5*(V y+1) := Nat.add_le_add (Nat.mul_le_mul_left _ (fit y)) (cuts_size ..)
  have pre := (run.on pick).left (fun y => send (records (n y) (f y)))
  have full : BoundedTask V V (fun y => .fork (r.header (pick y)) (send (records (n y) (f y)))) out := by
    apply (pre.compose body).bound (C+15) (C+15)
    · intro y
      change B y + V y + 1 ≤ _
      have := paid y
      rw [Nat.add_mul,Nat.mul_succ]; omega
    · intro y
      change max (B y + (send (records (n y) (f y))).count) (V y) + 1 ≤ _
      have sz := recordSize (n:=n y) (f y)
      have h : n y*(2*((s (pick y)).w+1)) ≤ V y := Nat.mul_le_mul_right _ (hn y)
      have := paid y
      rw [Nat.add_mul,Nat.mul_succ]; omega
  exact full.mono (fun y => (within p _ _).1.trans (within p _ _).2) (fun _ => (within p _ _).1)

def plain (a : ℕ) (s : Shape) (x : Data s) := send (records (PhysicalWalshNode.count (a+1) s) x)

theorem unpadXor {p : InterchangeProgram} (b : Known r a s) (g : (i : X) → Fin (a i+1) × Fin (a i+1))
    (core : GateRun p r a s (fun i => PhysicalWalshNode.xor (a i) (g i) (s i))) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (f : (y : Y) → Data (s (pick y))),
    (∀ y, H*(r.scale (pick y)+1)^D ≤ 2^(a (pick y)/2-2)) →
    Shared (fun y => ticks p (a (pick y)) (s (pick y))) (fun y => deckSize (a (pick y)) (s (pick y)))
      (r.header ∘ pick) (fun y => plain (a (pick y)) (s (pick y)) (f y))
      (fun y => plain (a (pick y)) (s (pick y)) (PhysicalWalshNode.xor (a (pick y)) (g (pick y)) (s (pick y)) (f y))) := by
  obtain ⟨d,load⟩ := frameCuts p b
  obtain ⟨e,h,run⟩ := core
  refine ⟨d+e,1+h,?_⟩
  intro Y pick f fit
  let A y := a (pick y)
  let S y := s (pick y)
  let ext y := SwapPrefix.extend (A y+1) 1 (S y) (f y)
  let result y := PhysicalWalshNode.xor (A y) (g (pick y)) (S y) (ext y)
  have ready y : (r.scale (pick y)+1)^d ≤ wide (A y) (S y) := by
    apply le_trans _ ((fit y).trans (cover _ _ (b.large _) (b.level _)))
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d e)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have start := load pick f _ _ ready (fun _ => raw_le ..) (padRun A S f)
  have finish := load pick result _ _ ready (fun _ => le_rfl) (cropRun A S result)
  have mid := run pick ext (fun y => le_trans (by gcongr <;> omega) (fit y))
  have room y := (within p (A y) (S y)).2
  have eq y : records (raw (A y) (S y)) (result y) = records (raw (A y) (S y))
      (PhysicalWalshNode.xor (A y) (g (pick y)) (S y) (f y)) := by
    apply List.map_congr_left
    intro n hn
    have inside := (Interior.xorIndex_bound (W:=1) (S y) (b.level (pick y)) (g (pick y)) n).mpr (List.mem_range.mp hn)
    simp only [result,PhysicalWalshNode.xor,Function.comp_apply,ext,SwapPrefix.extend,A,inside,↓reduceIte]
  change Shared _ _ _ (fun y => send (records (padded (A y) (S y)) (result y)))
    (fun y => send (records (raw (A y) (S y)) (result y))) at finish
  simp only [eq] at finish
  simp only [raw_eq,padded_eq] at finish
  simp only [raw_eq,padded_eq] at start
  exact (start.thenDo mid room).thenDo finish room

#print axioms unpadXor
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRows
import OAI.Computability.NearSquareRoot.CRTPositionGuardRuler
import OAI.Computability.NearSquareRoot.CRTControlledElementaryRun

/-! Manufacture the complete XOR instruction stream from the shared width
and distribute it to the high spectator rows in physical order. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Staff
open PhysicalWalsh.XorSweep Space
noncomputable section

variable {X : Type} {r : Regime X} {k : X → ℕ} {A : X → Type} {s : (x : X) → Series (A x)}

theorem header_small (hk : Realizes r k) : r.Small (header ∘ k) := by
  have ops := program_has (third_realizes hk) (guardWidth_realizes hk)
  have h := (Regime.Has.pair hk ops).thenDo
    (Poly.push ([] : Tally) (.inl (0,0) : Op) Poly.identity)
  have eq (n : ℕ) : send (polyPush id (tally n, code n)) = header n := by
    rw [← Task.forest_send, polyPush, Task.forest_map]
    rfl
  change r.Small (fun x => send (polyPush id (tally (k x), code (k x)))) at h
  simpa only [eq, Function.comp_def] using h

theorem prepare (hs : Station r s) (hk : Realizes r k) (d : ℕ) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (w : Y → ℕ)
      (f : (y : Y) → A (pick y) → Rows (k (pick y)) (w y)),
      (∀ y, H * (r.scale (pick y) + 1)^D ≤ w y) →
      (∀ y, (k (pick y)+1)^d ≤ w y) ∧ (∀ y, (header (k (pick y))).count ≤ w y) ∧
      let V y := volume (s (pick y)).count (k (pick y)) (w y)
      BoundedTask V V
        (fun y => .fork (r.header (pick y)) (stripe (s (pick y)) (fun a => packet (f y a))))
        (fun y => stripe (s (pick y)) (fun a => .fork (header (k (pick y))) (packet (f y a)))) := by
  have small := header_small hk
  obtain ⟨e, copies⟩ := clones (l := fun _ => 0) hs (fun _ => le_rfl) _ small
  have width : Dom r.scale (fun x => k x + 1) := by
    apply (Regime.Small.extent hk).mono
    intro x
    change k x + 1 ≤ size (tally (k x))
    simp only [size_tally, tally_length]; omega
  obtain ⟨D,H,fit⟩ := ((width.pow d).add small.extent).add
    (((Dom.base r.scale).add (Dom.const r.scale 1)).pow e)
  refine ⟨D,H,?_⟩
  intro Y pick w f low
  have cover (y : Y) : (k (pick y)+1)^d + (header (k (pick y))).count +
      (r.scale (pick y)+1)^e ≤ w y := (fit (pick y)).trans (low y)
  have wd (y : Y) : (k (pick y)+1)^d ≤ w y := by have := cover y; omega
  refine ⟨wd, fun y => by have := cover y; omega, ?_⟩
  intro V
  let W y := 2^k (pick y) * w y
  have wp y : 0 < w y := (Nat.pow_pos (Nat.succ_pos _)).trans_le (wd y)
  have pos y : 0 < W y := Nat.mul_pos (Nat.two_pow_pos _) (wp y)
  have bound y : w y ≤ W y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  let rows y := s (pick y)
  let data (y : Y) (a : A (pick y)) := packet (f y a)
  let cost y := (V y : ℝ)
  have setup : Carries cost (r.header ∘ pick) (stackRun rows (fun y _ => header (k (pick y)))) := by
    apply (copies.slide pick).larger
    intro y
    change mass r (fun x => (s x).count) (fun _ => 0) e (pick y) ≤ (V y : ℝ)
    simp only [mass, Nat.cast_zero, zero_add]
    have q : (r.scale (pick y)+1)^e ≤ W y := by have := cover y; have := bound y; omega
    exact_mod_cast Nat.mul_le_mul_left (s (pick y)).count q
  have cap : Volume cost (stackRun rows data) := by
    refine ⟨7, fun y => ?_⟩
    have h := stripe_size (rows y) (data y) (5*W y) (fun a => packet_size _ (wp y))
    have u := Nat.mul_le_mul_left (rows y).count (show 5*W y+1 ≤ 6*W y by have := pos y; omega)
    rw [Nat.mul_left_comm (rows y).count 6] at u
    have live : 0 < (rows y).count * W y := Nat.mul_pos (hs.1 _) (pos y)
    have v : (stripe (rows y) (data y)).count ≤ 7 * ((rows y).count * W y) := by omega
    change ((stripe (rows y) (data y)).count : ℝ) ≤ (7 : ℕ) * (((rows y).count * W y : ℕ) : ℝ)
    exact_mod_cast v
  exact boundedOfCarries (zipper rows (fun y _ => header (k (pick y))) data (setup.first cap))

/-- A single command, including the header compiler, for an arbitrary
family of aligned XORs. The payload may vary after the degree is fixed. -/
theorem aligned {c : Cmd} {F : ℕ → ℕ} (positive : ∀ n, 1 ≤ F n)
    (dispatch : OpcodeRunsAtRate c F) (hs : Station r s) (hk : Realizes r k) :
    ∃ D H : ℕ, ∀ {Y : Type} (pick : Y → X) (w factor : Y → ℕ)
      (f : (y : Y) → A (pick y) → Rows (k (pick y)) (w y)),
      (∀ y, H * (r.scale (pick y) + 1)^D ≤ w y) →
      (∀ y, (4 + 3 * guardWidth (k (pick y))) * F (k (pick y)) ≤ factor y) →
      (∀ y, factor y ≤ (s (pick y)).count) →
      let V y := volume (s (pick y)).count (k (pick y)) (w y)
      BoundedTask (fun y => V y * (factor y + 1)) V
        (fun y => .fork (r.header (pick y)) (stripe (s (pick y)) (fun a => packet (f y a))))
        (fun y => stripe (s (pick y)) (fun a => packet (f y a ∘ directed (gate (k (pick y) / 3))))) := by
  obtain ⟨d, run⟩ := scan positive dispatch
  obtain ⟨D,H,prep⟩ := prepare hs hk d
  refine ⟨D,H,?_⟩
  intro Y pick w factor f low rate high V
  obtain ⟨wd, hd, start⟩ := prep pick w f low
  have finish := run (fun y => s (pick y)) (k ∘ pick) w factor f wd hd
    (fun y => (Nat.mul_le_mul_right _ (program_length ..)).trans (rate y)) high (fun _ => hs.1 _)
  apply (start.compose finish.task).bound 2 1
  · intro y
    change V y + V y * (factor y + 1) + 1 ≤ 2 * (V y * (factor y + 1) + 1)
    rw [Nat.mul_succ]; omega
  · intro y
    change max (V y) (V y) + 1 ≤ 1 * (V y + 1)
    simp

#print axioms aligned
#print axioms header_small
#print axioms prepare
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

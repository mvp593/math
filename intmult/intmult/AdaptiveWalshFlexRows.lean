/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexStream

/-! Scan the high spectators one at a time. Only a single row's running time
has to fit in the space occupied by the full array. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Loom
open EffectiveTask Reflections Controlled.PositionRows PhysicalWalsh.XorSweep
noncomputable section

def header (k : ℕ) := Task.forest (key k) (code k)

theorem packet_size {k w : ℕ} (f : Rows k w) (hw : 0 < w) :
    (packet f).count ≤ 5 * (2^k*w) := by
  have h := stripe_size (line 2 k) (fun a => strip (Series.natural w) (f (prefixBit a)))
    (2*w+1) (fun a => by simpa only [Series.count_natural] using bulk (Series.natural w) (f (prefixBit a)))
  rw [lineSize] at h
  have u := Nat.mul_le_mul_left (2^k) (show 2*w+1+1 ≤ 4*w by omega)
  rw [Nat.mul_left_comm] at u
  have := Nat.mul_pos (Nat.two_pow_pos k) hw
  change (packet f).count ≤ _ at h
  omega

def volume (n k w : ℕ) := n * (2^k*w)

theorem scan {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (dispatch : OpcodeRunsAtRate c F) :
    ∃ d : ℕ, ∀ {I : Type} {A : I → Type} (s : (i : I) → Series (A i)) (k w factor : I → ℕ)
      (f : (i : I) → A i → Rows (k i) (w i)),
      (∀ i, (k i + 1)^d ≤ w i) → (∀ i, (header (k i)).count ≤ w i) →
      (∀ i, (code (k i)).length * F (k i) ≤ factor i) → (∀ i, factor i ≤ (s i).count) →
      (∀ i, 0 < (s i).count) →
      let V i := volume (s i).count (k i) (w i)
      EffectiveBoundedTask.Runs (RowCommandScan.scanCmd (sweepCmd c))
        (fun i => V i * (factor i + 1)) V
        (fun i => stripe (s i) (fun a => .fork (header (k i)) (packet (f i a))))
        (fun i => stripe (s i) (fun a => packet (f i a ∘ directed (gate (k i / 3))))) := by
  obtain ⟨d, run⟩ := xorRows positive dispatch
  refine ⟨d, ?_⟩
  intro I A s k w factor f low head rate high pos V
  let W i := 2^k i * w i
  have hw i : 0 < w i := (Nat.pow_pos (Nat.succ_pos _)).trans_le (low i)
  have wfit i : w i ≤ W i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have wpos i : 0 < W i := (hw i).trans_le (wfit i)
  let src (i : I) (a : A i) := Tree.fork (header (k i)) (packet (f i a))
  let dst (i : I) (a : A i) := packet (f i a ∘ directed (gate (k i / 3)))
  let pick (z : Sigma A) : (i : I) × Rows (k i) (w i) := ⟨z.1,f z.1 z.2⟩
  have localRun : Runs (sweepCmd c) (fun z : Sigma A => W z.1 * factor z.1)
      (fun z => src z.1 z.2) (fun z => dst z.1 z.2) := by
    apply ((run k w).on pick).bound 260
    rintro ⟨i,a⟩
    let L := (code (k i)).length
    have cost : L * (130 * (2^k i * (w i + (k i+1)^d) * F (k i))) ≤ 260 * (W i * factor i) := by
      calc
        _ ≤ L * (130 * (2^k i * (2*w i) * F (k i))) := by gcongr; have := low i; omega
        _ = 260 * (W i * (L * F (k i))) := by unfold W; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rate i))
    change L * (130 * (2^k i * (w i + (k i+1)^d) * F (k i))) + 1 + 1 ≤ 260 * (W i * factor i + 1)
    omega
  have cap (i : I) (g : A i → Tree) (hg : ∀ a, (g a).count ≤ 7*W i) :
      (stripe (s i) g).count ≤ 9*V i := by
    have h := stripe_size (s i) g _ hg
    have u := Nat.mul_le_mul_left (s i).count (show 7*W i+1 ≤ 8*W i by have := wpos i; omega)
    rw [Nat.mul_left_comm (s i).count 8] at u
    change (stripe (s i) g).count ≤ 9*((s i).count*W i)
    have := Nat.mul_pos (pos i) (wpos i)
    omega
  refine RowCommandScan.seriesRows _ s src dst W V factor localRun 9
    (fun i => cap i _ ?_) (fun i => cap i _ ?_) (fun _ => le_rfl) high
  · intro a
    have h : (packet (f i a)).count ≤ 5*W i := packet_size _ (hw i)
    have := (head i).trans (wfit i)
    have := wpos i
    simp only [src, Tree.count]; omega
  · intro a
    exact (packet_size _ (hw i)).trans (Nat.mul_le_mul_right _ (by decide : 5 ≤ 7))

#print axioms scan
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

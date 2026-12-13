/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexHeaders
import OAI.Computability.NearSquareRoot.CRTControlledRowPackets

/-! Fold and unfold flat bead arrays around a row command. The same
carving proof also bounds the output packet on arbitrary contents. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Loom Space
noncomputable section
variable {X : Type} {A B U : X → Type}
variable (s : (x : X) → Series (A x)) (t : (x : X) → Series (B x)) (u : (x : X) → Series (U x))
variable (f : (x : X) → A x × B x → U x → Bead)

def flat (x : X) := strip (((s x).cart (t x)).cart (u x)) (fun z => f x z.1 z.2)
def nested (x : X) := stripe (s x) (fun a => stripe (t x) (fun b => strip (u x) (f x (a,b))))

private theorem area {a b v : ℕ} (ha : 0 < a) (hb : 0 < b) (hv : a*b ≤ v) :
    ((a:ℝ)+1)*(b+1:ℝ) ≤ (4:ℕ)*(v:ℝ) := by
  exact_mod_cast (calc
    (a+1)*(b+1) ≤ (2*a)*(2*b) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(a*b) := by ring
    _ ≤ 4*v := Nat.mul_le_mul_left _ hv)

theorem foldArray {V : X → ℕ} {head : X → Tree}
    (ps : ∀ x, 0 < (s x).count) (pt : ∀ x, 0 < (t x).count) (pu : ∀ x, 0 < (u x).count)
    (fits : ∀ x, (s x).count * (t x).count * (u x).count ≤ V x)
    (outer : Carries (fun x => (V x : ℝ)) head (fun x => rulers (s x) (t x)))
    (inner : Carries (fun x => (V x : ℝ)) head (fun x => rulers ((s x).cart (t x)) (u x))) :
    BoundedTask V V (fun x => .fork (head x) (flat s t u f x))
        (fun x => .fork (head x) (nested s t u f x)) ∧
      BoundedTask V V (nested s t u f) (flat s t u f) := by
  let cost x := (V x : ℝ)
  let st x := (s x).cart (t x)
  have hst x : (st x).count * (u x).count ≤ V x := by simpa only [st,Series.count_cart] using fits x
  have pst x : 0 < (st x).count := by simp only [st, Series.count_cart]; exact Nat.mul_pos (ps x) (pt x)
  have cap : Volume cost (flat s t u f) := by
    refine ⟨3, fun x => ?_⟩
    have h : (flat s t u f x).count ≤ 2*((st x).cart (u x)).count+1 := bulk _ _
    rw [Series.count_cart] at h
    have h₁ := hst x
    have h₂ := Nat.mul_pos (pst x) (pu x)
    unfold cost
    exact_mod_cast (show (flat s t u f x).count ≤ 3 * V x by omega)
  have left := Carries.dropRight outer.budget outer.small cap
  have right := Carries.dropLeft outer.budget outer.small cap
  let leaf (x : X) (z : (A x × B x) × U x) := send (f x z.1 z.2)
  let cell (x : X) (z : A x × B x) := strip (u x) (f x z)
  have cells := Strip.carve st u leaf right (left.chain inner)
    ⟨4, fun x => area (pst x) (pu x) (hst x)⟩
  have rows := Strip.carve s t cell cells (left.chain outer)
    ⟨4,fun x => area (ps x) (pt x) ((Nat.le_mul_of_pos_right _ (pu x)).trans (fits x))⟩
  refine ⟨boundedOfCarries (left.twice rows), ?_⟩
  have init := Carries.idles outer.budget rows.out
  exact boundedOfCarries (Strip.flatten st u leaf (Strip.flatten s t cell init))

private theorem max_paid {a b c p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : p ≤ c) :
    max a b * p ≤ a * b * c :=
  Nat.mul_le_mul (max_le (Nat.le_mul_of_pos_right _ hb) (Nat.le_mul_of_pos_left _ ha)) hc

variable {s t u}

theorem foldOn {r : Regime X} (hs : Station r s) (ht : Station r t) (hu : Station r u) :
    ∃ D : ℕ, ∀ {Y : Type} (pick : Y → X) (V : Y → ℕ),
      (∀ y, (r.scale (pick y)+1)^D ≤ (s (pick y)).count) →
      (∀ y, (r.scale (pick y)+1)^D ≤ (u (pick y)).count) →
      (∀ y, (s (pick y)).count * (t (pick y)).count * (u (pick y)).count ≤ V y) →
      ∀ g : (y : Y) → A (pick y) × B (pick y) → U (pick y) → Bead,
      let S y := s (pick y)
      let T y := t (pick y)
      let L y := u (pick y)
      BoundedTask V V (fun y => .fork (r.header (pick y)) (flat S T L g y))
          (fun y => .fork (r.header (pick y)) (nested S T L g y)) ∧
        BoundedTask V V (nested S T L g) (flat S T L g) := by
  let st x := (s x).cart (t x)
  obtain ⟨a, outer⟩ := packetRulers hs ht
  obtain ⟨b, inner⟩ := packetRulers (hs.product ht) hu
  let p x := (r.scale x+1)^(max a b)
  let budget x := max (max (s x).count (t x).count) (max (st x).count (u x).count) * p x
  have out := outer budget (fun x => Nat.mul_le_mul (le_max_left ..)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)))
  have inn := inner budget (fun x => Nat.mul_le_mul (le_max_right ..)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)))
  refine ⟨max a b, ?_⟩
  intro Y pick V high low fit g S T L
  have pay (y : Y) : ((budget (pick y) : ℕ) : ℝ) ≤ V y := by
    apply Nat.cast_le.mpr
    change max (max (S y).count (T y).count) (max ((S y).cart (T y)).count (L y).count) * p (pick y) ≤ _
    rw [Series.count_cart, max_mul_of_nonneg _ _ (Nat.zero_le _),
      max_mul_of_nonneg ((S y).count * (T y).count) _ (Nat.zero_le _)]
    apply le_trans _ (fit y)
    apply max_le (max_paid (hs.1 _) (ht.1 _) (low y))
    apply max_le (Nat.mul_le_mul_left _ (low y))
    rw [Nat.mul_comm (L y).count]
    exact Nat.mul_le_mul_right _ ((high y).trans (Nat.le_mul_of_pos_right _ (ht.1 _)))
  exact foldArray S T L g (fun _ => hs.1 _) (fun _ => ht.1 _) (fun _ => hu.1 _) fit
    ((out.slide pick).larger pay) ((inn.slide pick).larger pay)

#print axioms foldOn
#print axioms foldArray
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

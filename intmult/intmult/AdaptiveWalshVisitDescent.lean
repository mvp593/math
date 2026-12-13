/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCost
import AdaptiveWalshPhysicalCore

/-! # Actual rose-path descent through physical core visits

A *rose path* from `root` is a finite sequence of actual physical-core
visits `v ∈ physicalCore k` applied successively: at each positive-level
shape `s`, the child is `visitShape s v = descend (A k) (W k) v.2.1 s`.
`Descends k root h child` is the inductive closure of this one-step
relation (path length `h`), with `root` fixed so every descendant is
tied to that root.

For every rose descendant (under the root divisibility
`W k ^ root.level ∣ root.pref`) we prove:

* `W k ^ h * count (A k) child = count (A k) root` — the `W^h` invariant;
* width preserved: `child.w = root.w`;
* divisibility preserved: `W k ^ child.level ∣ child.pref`;
* strict depth: `child.level + h = root.level`, hence the level cap is
  inherited: `child.level ≤ 2 ^ root.level` (indeed `child.level ≤
  2 ^ child.level` and `child.level ≤ root.level ≤ 2 ^ root.level`);
* lower bound: if `2 ^ k ≤ count (A k) root` and the depth/batch-log
  budget `W k ^ h ≤ 2 ^ (k / 2)` (e.g. `h * b ≤ k / 2` when
  `W k = 2 ^ b`, the dyadic form of `walshBatchWidth`), then
  `2 ^ (k / 2) ≤ count (A k) child`.

One-step inputs are the already-checked `visitShape_split`,
`visitShape_smaller` (`AdaptiveWalshPhysicalCore`) and
`PhysicalWalshNode.child_divisible`. -/

namespace AdaptiveTape.SharedExecution.VisitDescent

open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical

noncomputable section

variable {k : ℕ}

/-- `W k = walshBatchWidth k > 0`: a product of two positive powers. -/
theorem walshW_pos (k : ℕ) : 0 < W k := by
  unfold W walshBatchWidth walshShiftCount
  exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- Rose-path closure from a fixed `root`: `h` actual
`visitShape`-steps, each through a member of `physicalCore k` at a
positive level. -/
inductive Descends (k : ℕ) (root : Shape) : ℕ → Shape → Prop
  | refl : Descends k root 0 root
  | step {h : ℕ} {s : Shape} (hs : Descends k root h s)
      (hl : 0 < s.level) (v : CoreVisit k) (hv : v ∈ physicalCore k) :
      Descends k root (h + 1) (visitShape s v)

/-- A single actual core visit is a one-step rose descendant. -/
theorem descends_one {root : Shape} (hl : 0 < root.level)
    (v : CoreVisit k) (hv : v ∈ physicalCore k) :
    Descends k root 1 (visitShape root v) :=
  Descends.step Descends.refl hl v hv

theorem visitShape_w (s : Shape) (v : CoreVisit k) :
    (visitShape s v).w = s.w := rfl

theorem visitShape_level (s : Shape) (v : CoreVisit k) :
    (visitShape s v).level = s.level - 1 := rfl

/-- Divisibility is inherited by a `visitShape` child. -/
theorem visitShape_dvd {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (v : CoreVisit k) :
    W k ^ (visitShape s v).level ∣ (visitShape s v).pref :=
  child_divisible s v.2.1 hl hd

/-- One-step volume identity (each child is exactly one `W k`-th of its
parent, under the divisibility hypothesis). -/
theorem visitShape_split' {s : Shape} (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (v : CoreVisit k) :
    W k * count (A k) (visitShape s v) = count (A k) s :=
  visitShape_split hl hd v

/-- **Main invariant** for rose descendants of `root`, by induction on
the actual path. -/
theorem descends_invariant {root : Shape}
    (hdroot : W k ^ root.level ∣ root.pref) :
    ∀ {h : ℕ} {child : Shape}, Descends k root h child →
      W k ^ h * count (A k) child = count (A k) root ∧
      child.w = root.w ∧
      W k ^ child.level ∣ child.pref ∧
      child.level + h = root.level := by
  intro h child hc
  induction hc with
  | refl =>
    exact ⟨by simp, rfl, hdroot, by simp⟩
  | step hs hl v hv ih =>
    rename_i hh ss
    obtain ⟨ihvol, ihw, ihd, ihlev⟩ := ih
    have hstep := visitShape_split' hl ihd v
    have hsdvd := visitShape_dvd hl ihd v
    refine ⟨?_, (visitShape_w _ v).trans ihw, hsdvd, ?_⟩
    · have e1 : W k ^ (hh + 1) * count (A k) (visitShape ss v) =
          W k ^ hh * (W k * count (A k) (visitShape ss v)) := by rw [pow_succ]; ring
      rw [e1, hstep]
      exact ihvol
    · have hlev : (visitShape ss v).level = ss.level - 1 := visitShape_level _ v
      omega

/-- Level cap inherited by every rose descendant:
`child.level ≤ root.level ≤ 2 ^ root.level`, and in particular
`child.level < 2 ^ child.level`. -/
theorem descends_level_cap {root : Shape}
    (hdroot : W k ^ root.level ∣ root.pref) {h : ℕ} {child : Shape}
    (hc : Descends k root h child) :
    child.level ≤ 2 ^ root.level ∧ child.level < 2 ^ child.level := by
  have hlev := (descends_invariant hdroot hc).2.2.2
  refine ⟨?_, Nat.lt_two_pow_self⟩
  exact (by omega : child.level ≤ root.level).trans Nat.lt_two_pow_self.le

/-- Pure arithmetic core of the lower bound: from
`2 ^ k ≤ W ^ h * c` and `W ^ h ≤ 2 ^ (k - k / 2)` conclude
`2 ^ (k / 2) ≤ c`. -/
theorem count_ge_of_budget {Wh c : ℕ} (_hWh : 0 < Wh)
    (h1 : 2 ^ k ≤ Wh * c) (h2 : Wh ≤ 2 ^ (k - k / 2)) :
    2 ^ (k / 2) ≤ c := by
  have hsplit : 2 ^ (k - k / 2) * 2 ^ (k / 2) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hle : 2 ^ (k - k / 2) * 2 ^ (k / 2) ≤ 2 ^ (k - k / 2) * c := by
    rw [hsplit]
    exact h1.trans (Nat.mul_le_mul_right c h2)
  exact Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos _)

/-- **Lower bound along a rose path.** If the root count is at least
`2 ^ k` and the depth/batch budget `W k ^ h ≤ 2 ^ (k / 2)` holds
(which implies `W k ^ h ≤ 2 ^ (k - k / 2)`), then the descendant still
has count at least `2 ^ (k / 2)`. -/
theorem descends_count_ge {root child : Shape} {h : ℕ}
    (hdroot : W k ^ root.level ∣ root.pref)
    (hc : Descends k root h child)
    (hroot : 2 ^ k ≤ count (A k) root)
    (hbudget : W k ^ h ≤ 2 ^ (k / 2)) :
    2 ^ (k / 2) ≤ count (A k) child := by
  have hinv := (descends_invariant hdroot hc).1
  have hWh : W k ^ h ≤ 2 ^ (k - k / 2) :=
    hbudget.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : 2 ^ k ≤ W k ^ h * count (A k) child := hinv ▸ hroot
  exact count_ge_of_budget (Nat.pow_pos (walshW_pos k)) h1 hWh

/-- Dyadic batch-log form of the budget: `W k = 2 ^ b` (as in
`AdaptiveTape.walshBatchWidth_dyadic`) and `h * b ≤ k / 2` imply
`W k ^ h ≤ 2 ^ (k / 2)`, hence `2 ^ (k / 2) ≤ count (A k) child`
under `2 ^ k ≤ count (A k) root`. -/
theorem count_ge_of_dyadic_budget {root child : Shape} {h b : ℕ}
    (hdroot : W k ^ root.level ∣ root.pref)
    (hc : Descends k root h child)
    (hroot : 2 ^ k ≤ count (A k) root)
    (hW : W k = 2 ^ b) (hbudget : h * b ≤ k / 2) :
    2 ^ (k / 2) ≤ count (A k) child := by
  refine descends_count_ge hdroot hc hroot ?_
  rw [hW, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hbudget)

#print axioms descends_invariant
#print axioms descends_count_ge
#print axioms count_ge_of_dyadic_budget
#print axioms descends_level_cap

end
end AdaptiveTape.SharedExecution.VisitDescent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

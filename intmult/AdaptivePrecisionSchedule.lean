/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePrecision

set_option maxHeartbeats 1000000

/-! Interval gains and instruction counts for a nested execution. A whole
certified child is contracted; only the entry and exit paths pay partial gains. -/
namespace AdaptiveTape

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (op : ℕ → E →L[ℝ] E)

/-- The profile separates a whole interval from its two one-ended cuts and
from its arbitrary two-ended subintervals. `c` charges ordinary local work,
while `H` charges a path into or out of a nested child. -/
structure IntervalProfile (start len : ℕ) (c H : ℝ) : Prop where
  whole : ‖exactInterval op start len‖ ≤ c
  pre : ∀ j ≤ len, ‖exactInterval op start j‖ ≤ c * H
  suf : ∀ i ≤ len, ‖exactInterval op (start+i) (len-i)‖ ≤ c * H
  mid : ∀ i j, i ≤ j → j ≤ len → ‖exactInterval op (start+i) (j-i)‖ ≤ c * H ^ 2

private theorem interval_comp_bound (start m n : ℕ) {a b : ℝ}
    (h₁ : ‖exactInterval op start m‖ ≤ a)
    (h₂ : ‖exactInterval op (start+m) n‖ ≤ b) :
    ‖exactInterval op start (m+n)‖ ≤ a*b := by
  calc
    ‖exactInterval op start (m+n)‖ =
        ‖(exactInterval op (start+m) n).comp (exactInterval op start m)‖ := by
          rw [exactInterval_append]
    _ ≤ ‖exactInterval op (start+m) n‖ * ‖exactInterval op start m‖ :=
      ContinuousLinearMap.opNorm_comp_le
        (exactInterval op (start+m) n) (exactInterval op start m)
    _ ≤ b*a := mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂)
    _ = a*b := mul_comm _ _

private theorem IntervalProfile.join {s m n : ℕ} {a b H : ℝ}
    (h₁ : IntervalProfile op s m a H) (h₂ : IntervalProfile op (s+m) n b H)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : 1 ≤ H) :
    IntervalProfile op s (m+n) (a*b) H := by
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  have pH : 0 ≤ H := by linarith
  have la : a ≤ a*b := le_mul_of_one_le_right pa hb
  have lb : b ≤ a*b := le_mul_of_one_le_left pb ha
  refine ⟨interval_comp_bound op s m n h₁.whole h₂.whole, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j ≤ m
    · exact (h₁.pre j h).trans (mul_le_mul_of_nonneg_right la pH)
    · have hright := h₂.pre (j-m) (by omega)
      have h := interval_comp_bound op s m (j-m) h₁.whole hright
      rwa [show m+(j-m)=j by omega, ← mul_assoc] at h
  · intro i hi
    by_cases h : i ≤ m
    · have hleft := h₁.suf i h
      have right : s+i+(m-i)=s+m := by omega
      have h := interval_comp_bound op (s+i) (m-i) n hleft (right ▸ h₂.whole)
      rwa [show m-i+n=m+n-i by omega, mul_right_comm] at h
    · have h := h₂.suf (i-m) (by omega)
      rw [show s+m+(i-m)=s+i by omega, show n-(i-m)=m+n-i by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right lb pH)
  · intro i j hij hj
    by_cases h : j ≤ m
    · exact (h₁.mid i j hij h).trans (mul_le_mul_of_nonneg_right la (sq_nonneg H))
    · by_cases hi : m ≤ i
      · have h := h₂.mid (i-m) (j-m) (by omega) (by omega)
        rw [show s+m+(i-m)=s+i by omega, show j-m-(i-m)=j-i by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right lb (sq_nonneg H))
      · have hleft := h₁.suf i (by omega)
        have hright := h₂.pre (j-m) (by omega)
        have eq : s+i+(m-i)=s+m := by omega
        have h := interval_comp_bound op (s+i) (m-i) (j-m) hleft (eq ▸ hright)
        rw [show m-i+(j-m)=j-i by omega] at h
        exact h.trans (by ring_nf; rfl)

private theorem IntervalProfile.empty (s : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    IntervalProfile op s 0 1 H := by
  have hp : 1 ≤ H^2 := one_le_pow₀ hH
  have hid (i : ℕ) : ‖exactInterval op i 0‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨hid s, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact (hid s).trans (by nlinarith)
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    exact (hid s).trans (by nlinarith)
  · intro i j hij hj
    have : j = 0 := by omega
    subst j
    have : i = 0 := by omega
    subst i
    simpa using (hid s).trans hp

private theorem IntervalProfile.single (s : ℕ) {A H : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H)
    (h : ‖op s‖ ≤ A) : IntervalProfile op s 1 A H := by
  have hn : ‖exactInterval op s 1‖ ≤ A := by
    simpa [exactInterval] using h
  have hz (i : ℕ) : ‖exactInterval op i 0‖ ≤ A := ContinuousLinearMap.norm_id_le.trans hA
  have hb : A ≤ A*H := le_mul_of_one_le_right (by linarith) hH
  have hc : A ≤ A*H^2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hH)
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro j hj; interval_cases j <;> first | exact (hz s).trans hb | exact hn.trans hb
  · intro i hi; interval_cases i <;> first | exact hn.trans hb | exact (hz _).trans hb
  · intro i j hij hj
    have hi : i ≤ 1 := hij.trans hj
    interval_cases j <;> interval_cases i <;> first | exact hn.trans hc | exact (hz _).trans hc

/-- A flattened contiguous list of child intervals. The list itself is proof
data; its spans refer to the same numbered instruction stream. -/
inductive IntervalBlocks (P : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | nil (s) : IntervalBlocks P s 0 0
  | cons {s m n q} : P s m → IntervalBlocks P (s+m) n q → IntervalBlocks P s (m+n) (q+1)

/-- A rank-zero node has only ordinary steps. A successor node may contain
already certified children, whose whole action on the live state is a
contraction. `B` bounds the number of immediate actions (including children). -/
def NestedInterval (A : ℝ) (B : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, s, n => ∃ q ≤ B, IntervalBlocks (fun i l => l = 1 ∧ ‖op i‖ ≤ A) s n q
  | d+1, s, n => ∃ q ≤ B, IntervalBlocks (fun i l => (l = 1 ∧ ‖op i‖ ≤ A) ∨
      (NestedInterval A B d i l ∧ ‖exactInterval op i l‖ ≤ 1)) s n q

private theorem profile_of_blocks {P : ℕ → ℕ → Prop} {s n q : ℕ} {A H : ℝ}
    {L : ℕ} (hA : 1 ≤ A) (hH : 1 ≤ H) (blocks : IntervalBlocks P s n q)
    (one : ∀ i l, P i l → IntervalProfile op i l A H ∧ l ≤ L) :
    IntervalProfile op s n (A^q) H ∧ n ≤ q*L := by
  induction blocks with
  | nil s => simpa using IntervalProfile.empty op s hH
  | @cons s m n q hd tl ih =>
    have join := IntervalProfile.join op (one s m hd).1 ih.1 hA (one_le_pow₀ hA) hH
    rw [mul_comm A, ← pow_succ] at join
    refine ⟨join, ?_⟩
    rw [Nat.succ_mul]
    have hm : m ≤ L := (one s m hd).2
    have ht := ih.2
    omega

/-- Each boundary path pays `A^B` per rank, and the instruction count grows
by at most `B` per rank. This is uniform in the branching structure and allows
short children to be certified at a larger available rank. -/
theorem nestedInterval_bounds {A : ℝ} {B d s n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : NestedInterval op A B d s n) :
    let H := (A^B)^(d+1)
    n ≤ B^(d+1) ∧
      (∀ j ≤ n, ‖exactInterval op s j‖ ≤ H) ∧
      (∀ i ≤ n, ‖exactInterval op (s+i) (n-i)‖ ≤ H) ∧
      (∀ i j, i ≤ j → j ≤ n → ‖exactInterval op (s+i) (j-i)‖ ≤ H^2) := by
  induction d generalizing s n with
  | zero =>
    obtain ⟨q, hq, blocks⟩ := h
    obtain ⟨p, hn⟩ := profile_of_blocks op hA (le_refl 1) blocks (L := 1) (fun i l hl => by
      obtain ⟨rfl, ho⟩ := hl
      exact ⟨IntervalProfile.single op i hA le_rfl ho, le_rfl⟩)
    have hqA : A^q ≤ A^B := pow_le_pow_right₀ hA hq
    have hm : A^q ≤ (A^B)^2 := hqA.trans (le_self_pow₀ (one_le_pow₀ hA) (by decide))
    simpa using And.intro (by simpa using hn.trans (Nat.mul_le_mul_right 1 hq) : n ≤ B)
      (And.intro (fun j hj => (by simpa using p.pre j hj : ‖exactInterval op s j‖ ≤ A^q).trans hqA)
        (And.intro (fun i hi => (by simpa using p.suf i hi : ‖exactInterval op (s+i) (n-i)‖ ≤ A^q).trans hqA)
          (fun i j hij hj => (by simpa using p.mid i j hij hj : ‖exactInterval op (s+i) (j-i)‖ ≤ A^q).trans hm)))
  | succ d ih =>
    obtain ⟨q, hq, blocks⟩ := h
    let H : ℝ := (A^B)^(d+1)
    have hH : 1 ≤ H := one_le_pow₀ (one_le_pow₀ hA)
    have hPos : 0 ≤ H := by linarith
    have hL : 1 ≤ B^(d+1) := one_le_pow₀ hB
    obtain ⟨p, hn⟩ := profile_of_blocks op hA hH blocks (L := B^(d+1)) (fun i l hl => by
      rcases hl with ⟨rfl, ho⟩ | ⟨child, whole⟩
      · exact ⟨IntervalProfile.single op i hA hH ho, hL⟩
      · obtain ⟨count, pre, suf, mid⟩ := ih child
        have h₁ : H ≤ A * H := le_mul_of_one_le_left hPos hA
        have h₂ : H^2 ≤ A * H^2 := le_mul_of_one_le_left (sq_nonneg _) hA
        exact ⟨⟨whole.trans hA, fun j hj => (pre j hj).trans h₁,
          fun j hj => (suf j hj).trans h₁, fun i j hij hj => (mid i j hij hj).trans h₂⟩, count⟩)
    have hqA : A^q ≤ A^B := pow_le_pow_right₀ hA hq
    have hbig : A^B * H^2 ≤ (H * A^B)^2 := by
      rw [mul_pow, mul_comm (H^2)]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ hA) (by decide)) (sq_nonneg H)
    change n ≤ B^(d+1+1) ∧ _
    rw [pow_succ B (d+1)]
    refine ⟨hn.trans (by simpa [mul_comm] using Nat.mul_le_mul_right (B^(d+1)) hq), ?_⟩
    rw [pow_succ (A^B) (d+1)]
    change (∀ j ≤ n, ‖exactInterval op s j‖ ≤ H * A^B) ∧
      (∀ i ≤ n, ‖exactInterval op (s+i) (n-i)‖ ≤ H * A^B) ∧ _
    have hedge : A^q * H ≤ H * A^B := by rw [mul_comm H]; exact mul_le_mul_of_nonneg_right hqA hPos
    exact ⟨fun j hj => (p.pre j hj).trans hedge, fun i hi => (p.suf i hi).trans hedge,
      fun i j hij hj => (p.mid i j hij hj).trans ((mul_le_mul_of_nonneg_right hqA (sq_nonneg H)).trans hbig)⟩

end

#print axioms nestedInterval_bounds

/-- Precision consequence of a concrete nested instruction-span certificate.
The remaining numeric hypotheses select a parameter regime; unlike the gain
hypothesis of `guardedWalsh_grid_precision`, interval gains are derived here
from the rank/depth structure of the schedule. -/
theorem nestedWalsh_grid_precision {ι : Type*} [Fintype ι]
    (op : ℕ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (traj : ℕ → EuclideanSpace ℂ ι) (N k : ℕ) {A : ℝ} {B d : ℕ}
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : NestedInterval op A B d 0 N)
    (countBound : ((B^(d+1) : ℕ) : ℝ) ≤ 2^k)
    (gainBound : ((A^B)^(d+1))^2 ≤ 2^k)
    (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (input : ‖traj 0‖ ≤ (2 : ℝ)^(13*k))
    (localFault : ∀ i < N, ‖traj i‖ ≤ (2 : ℝ)^(16*k) → ∀ a : ι,
      ‖(traj (i+1) - op i (traj i)) a‖ ≤ (1 + ‖traj i‖) / (2 : ℝ)^(100*k)) :
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  have bounds := nestedInterval_bounds op hA hB h
  have count : (N : ℝ) ≤ 2^k := by
    exact (Nat.cast_le.mpr bounds.1).trans countBound
  have gain : ∀ j ≤ N, ∀ i ≤ j, ‖exactInterval op i (j-i)‖ ≤ (2 : ℝ)^k := by
    intro j hj i hij
    have g := bounds.2.2.2 i j hij hj
    have bound : ‖exactInterval op (0+i) (j-i)‖ ≤ ((A^B)^(d+1))^2 := by
      simpa using g
    simpa [Nat.zero_add] using bound.trans gainBound
  exact guardedWalsh_grid_precision op traj N k hk count volume input gain localFault

#print axioms nestedWalsh_grid_precision

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

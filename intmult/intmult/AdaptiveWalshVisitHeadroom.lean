/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTie

/-! # Headroom at a level-zero visit node, from an explicit grain bound

`Node.BaseReady` asks for two arithmetic guards: `SeqFitsAtLevelZero` (every
terminal fiber's exact lo/hi butterfly cells fit in `componentBits k` bits)
and `baseGuard` (every two-bit group fits at the shape width).  Both follow
from a single explicit numeric bound on every input grain component: every
`Grid.aspect` component of every record is at most `2 ^ (96 * k - 5)` in
absolute value.  Since `componentBits k = 96 * k + 4`, the lo stage costs at
most `2B`, the hi stage at most `4B`, and `4B < 2 ^ componentBits k`, so both
guards hold.  No assumption restates a guard. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open AdaptiveTape.WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

namespace Node

/-- Explicit component bound `B = 2^(96k-5)` on every grain aspect component
of every input record of this node. -/
def InputBound (n : Node) : Prop :=
  ∀ i, |(Grid.aspect (n.x i)).re| ≤ ((2 ^ (96 * n.k - 5) : ℕ) : ℤ) ∧
    |(Grid.aspect (n.x i)).im| ≤ ((2 ^ (96 * n.k - 5) : ℕ) : ℤ)

private theorem pow_bound_lt (k : ℕ) :
    (4 : ℕ) * 2 ^ (96 * k - 5) < 2 ^ componentBits k := by
  unfold componentBits
  have hle : (96 * k - 5) + 2 < 96 * k + 4 := by omega
  have e : (4 : ℕ) * 2 ^ (96 * k - 5) = 2 ^ ((96 * k - 5) + 2) := by
    rw [pow_add]; ring
  rw [e]
  exact Nat.pow_lt_pow_right (by decide) hle

private theorem abs_loSign (j : Fin 4) : |AdaptiveTape.EndpointAssembly.loSign j| = 1 := by
  unfold AdaptiveTape.EndpointAssembly.loSign; split <;> simp

private theorem abs_hiSign (j : Fin 4) : |AdaptiveTape.EndpointAssembly.hiSign j| = 1 := by
  unfold AdaptiveTape.EndpointAssembly.hiSign; split <;> simp

private theorem abs_sign_add_le (s : ℤ) (hs : |s| = 1) (a b : ℤ) :
    |s * a + b| ≤ |a| + |b| := by
  calc |s * a + b| ≤ |s * a| + |b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_mul, hs, one_mul]

/-- Lo-stage components are at most `2B`. -/
private theorem lo_le {k : ℕ} (x : Fin 4 → Record k)
    (hb : ∀ j, |(Grid.aspect (x j)).re| ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ) ∧
      |(Grid.aspect (x j)).im| ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ)) (j : Fin 4) :
    |(AdaptiveTape.EndpointAssembly.loCell x j).re| ≤
        (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) ∧
      |(AdaptiveTape.EndpointAssembly.loCell x j).im| ≤
        (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by
  have hre : (AdaptiveTape.EndpointAssembly.loCell x j).re =
      AdaptiveTape.EndpointAssembly.loSign j *
          (Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).re +
        (Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).re := rfl
  have him : (AdaptiveTape.EndpointAssembly.loCell x j).im =
      AdaptiveTape.EndpointAssembly.loSign j *
          (Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).im +
        (Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).im := rfl
  rw [hre, him]
  constructor
  · calc |AdaptiveTape.EndpointAssembly.loSign j *
            (Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).re +
          (Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).re|
        ≤ |(Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).re| +
            |(Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).re| :=
        abs_sign_add_le _ (abs_loSign j) _ _
      _ ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ) + ((2 ^ (96 * k - 5) : ℕ) : ℤ) :=
        add_le_add (hb _).1 (hb _).1
      _ = (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by ring
  · calc |AdaptiveTape.EndpointAssembly.loSign j *
            (Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).im +
          (Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).im|
        ≤ |(Grid.aspect (x ⟨2 * (j.val / 2) + 1, by omega⟩)).im| +
            |(Grid.aspect (x ⟨2 * (j.val / 2), by omega⟩)).im| :=
        abs_sign_add_le _ (abs_loSign j) _ _
      _ ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ) + ((2 ^ (96 * k - 5) : ℕ) : ℤ) :=
        add_le_add (hb _).2 (hb _).2
      _ = (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by ring

/-- Every terminal fiber's lo/hi cells fit in `componentBits k` bits. -/
private theorem seqFits_of_bound {k : ℕ} (x : Fin 4 → Record k)
    (hb : ∀ j, |(Grid.aspect (x j)).re| ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ) ∧
      |(Grid.aspect (x j)).im| ≤ ((2 ^ (96 * k - 5) : ℕ) : ℤ)) :
    AdaptiveTape.EndpointAssembly.SeqFits x := by
  have h4 : (4 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) < (2 : ℤ) ^ componentBits k := by
    have h := pow_bound_lt k
    exact_mod_cast h
  have h2 : (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) < (2 : ℤ) ^ componentBits k := by
    have hpos : (0 : ℤ) < ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by positivity
    linarith
  constructor
  · intro j
    exact ⟨(lo_le x hb j).1.trans_lt h2, (lo_le x hb j).2.trans_lt h2⟩
  · intro j
    have hre : (AdaptiveTape.EndpointAssembly.hiCell x j).re =
        AdaptiveTape.EndpointAssembly.hiSign j *
            (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).re +
          (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).re := rfl
    have him : (AdaptiveTape.EndpointAssembly.hiCell x j).im =
        AdaptiveTape.EndpointAssembly.hiSign j *
            (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).im +
          (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).im := rfl
    rw [hre, him]
    constructor
    · calc |AdaptiveTape.EndpointAssembly.hiSign j *
              (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).re +
            (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).re|
          ≤ |(AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).re| +
              |(AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).re| :=
          abs_sign_add_le _ (abs_hiSign j) _ _
        _ ≤ (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) +
              (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) :=
          add_le_add (lo_le x hb _).1 (lo_le x hb _).1
        _ = (4 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by ring
        _ < (2 : ℤ) ^ componentBits k := h4
    · calc |AdaptiveTape.EndpointAssembly.hiSign j *
              (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).im +
            (AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).im|
          ≤ |(AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2 + 2, by omega⟩).im| +
              |(AdaptiveTape.EndpointAssembly.loCell x ⟨j.val % 2, by omega⟩).im| :=
          abs_sign_add_le _ (abs_hiSign j) _ _
        _ ≤ (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) +
              (2 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) :=
          add_le_add (lo_le x hb _).2 (lo_le x hb _).2
        _ = (4 : ℤ) * ((2 ^ (96 * k - 5) : ℕ) : ℤ) := by ring
        _ < (2 : ℤ) ^ componentBits k := h4

private theorem coeff_denom (b : Fin 4) :
    KernelPassMix.denom (PhysicalWalshBase.coeff b) = 1 := by
  fin_cases b <;> decide

private theorem coeff_rowWeight (b : Fin 4) :
    KernelPassMix.rowWeight (PhysicalWalshBase.coeff b) = 4 := by
  fin_cases b <;> decide

private theorem norm_toC_lt_of_focus {w : ℕ} {z : Grid.Cell} (h : Grid.focus w z) :
    ‖Grid.toC z‖ < (2 : ℝ) ^ (w + 1) := by
  have hre : |(z.re : ℝ)| < (2 : ℝ) ^ w := by exact_mod_cast h.1
  have him : |(z.im : ℝ)| < (2 : ℝ) ^ w := by exact_mod_cast h.2
  have e : Grid.toC z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by simp [Grid.toC]
  rw [e]
  calc ‖(z.re : ℂ) + Complex.I * (z.im : ℂ)‖
      ≤ ‖(z.re : ℂ)‖ + ‖Complex.I * (z.im : ℂ)‖ := norm_add_le _ _
    _ = |(z.re : ℝ)| + |(z.im : ℝ)| := by simp
    _ < (2 : ℝ) ^ w + (2 : ℝ) ^ w := add_lt_add hre him
    _ = (2 : ℝ) ^ (w + 1) := by rw [pow_succ]; ring

private theorem aspect_cast_re {a b : ℕ} (h : a = b) (y : Dusk.Grain a) :
    (Grid.aspect (cast (congrArg Dusk.Grain h) y)).re = (Grid.aspect y).re := by
  cases h; rfl

private theorem aspect_cast_im {a b : ℕ} (h : a = b) (y : Dusk.Grain a) :
    (Grid.aspect (cast (congrArg Dusk.Grain h) y)).im = (Grid.aspect y).im := by
  cases h; rfl

/-- A level-zero node whose width is `componentBits k`, whose every input
grain component is at most `2^(96k-5)` in absolute value, and whose output is
the finished terminal bank, is `BaseReady`: both arithmetic guards
(`SeqFitsAtLevelZero` and `baseGuard`) follow from the component bound. -/
theorem baseReady_of_inputBound (n : Node) (hz : n.s.level = 0)
    (hw : n.s.w = componentBits n.k) (hb : n.InputBound)
    (hy : n.y = finished (stridedEquiv (A n.k) n.s hz) n.x) :
    n.BaseReady hz := by
  refine ⟨hw, ?_, ?_, hy⟩
  · intro g
    exact seqFits_of_bound _ (fun t => hb _)
  · -- baseGuard: every four-record group fits, via `focus_accum` with rowWeight 4.
    intro g b j
    have hcount : count (A n.k) n.s = n.s.pref * 4 * n.s.suff :=
      PhysicalWalshNode.count_base (A n.k) n.s hz
    have hlt : ∀ t : Fin 4, (g.val * 4 + t.val) * n.s.suff + b.val < count (A n.k) n.s := by
      intro t
      rw [hcount]
      have hg : g.val < n.s.pref := g.isLt
      have ht : t.val < 4 := t.isLt
      have hb' : b.val < n.s.suff := b.isLt
      have h1 : (g.val * 4 + t.val) * n.s.suff + b.val
          ≤ (g.val * 4 + t.val) * n.s.suff + (n.s.suff - 1) := by omega
      have h2 : (g.val * 4 + t.val + 1) * n.s.suff ≤ n.s.pref * 4 * n.s.suff := by
        apply Nat.mul_le_mul_right
        have h3 : (g.val + 1) * 4 ≤ n.s.pref * 4 :=
          Nat.mul_le_mul_right 4 hg
        omega
      have h4 : (g.val * 4 + t.val + 1) * n.s.suff
          = (g.val * 4 + t.val) * n.s.suff + n.s.suff := by ring
      omega
    have hcomp : ∀ t : Fin 4,
        |(Grid.aspect (bankToData hw n.x ((g.val * 4 + t.val) * n.s.suff + b.val))).re| ≤
            ((2 ^ (96 * n.k - 5) : ℕ) : ℤ) ∧
          |(Grid.aspect (bankToData hw n.x ((g.val * 4 + t.val) * n.s.suff + b.val))).im| ≤
            ((2 ^ (96 * n.k - 5) : ℕ) : ℤ) := by
      intro t
      have e := bankToData_val hw n.x ⟨(g.val * 4 + t.val) * n.s.suff + b.val, hlt t⟩
      rw [e, aspect_cast_re hw.symm, aspect_cast_im hw.symm]
      exact hb _
    have hrow : KernelPassMix.rowWeight (PhysicalWalshBase.coeff j) * 2 ^ (96 * n.k - 5)
        < 2 ^ n.s.w := by
      rw [coeff_rowWeight, hw]
      exact pow_bound_lt n.k
    have hfocus := KernelPassMix.focus_accum (PhysicalWalshBase.coeff j)
      (Grid.aspect ∘ fun t => bankToData hw n.x
        ((g.val * 4 + t.val) * n.s.suff + b.val)) (2 ^ (96 * n.k - 5)) n.s.w
      (fun t => hcomp t) hrow
    have hnorm := norm_toC_lt_of_focus hfocus
    have hden : KernelPassMix.denom (PhysicalWalshBase.coeff j) = 1 := coeff_denom j
    show ‖Grid.toC (KernelPassMix.accum (PhysicalWalshBase.coeff j)
        (Grid.aspect ∘ fun t => bankToData hw n.x
          ((g.val * 4 + t.val) * n.s.suff + b.val))) /
        (2 : ℂ) ^ KernelPassMix.denom (PhysicalWalshBase.coeff j)‖ < (2 : ℝ) ^ n.s.w
    rw [hden, norm_div]
    have h2 : ‖(2 : ℂ) ^ (1 : ℕ)‖ = (2 : ℝ) := by simp
    rw [h2, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc ‖Grid.toC (KernelPassMix.accum (PhysicalWalshBase.coeff j)
            (Grid.aspect ∘ fun t => bankToData hw n.x
              ((g.val * 4 + t.val) * n.s.suff + b.val)))‖
        < (2 : ℝ) ^ (n.s.w + 1) := hnorm
      _ = (2 : ℝ) ^ n.s.w * 2 := by rw [pow_succ]

#print axioms baseReady_of_inputBound
end Node
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

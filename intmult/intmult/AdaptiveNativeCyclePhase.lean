/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.Algebra.CharP.Algebra

/-! Cyclotomic specialization of `AdaptiveTape.sumAdvance_of_scalar_cycles`
(chapter 03, §2): the phase is the root of `cyclotomic h (ZMod p)`,
a prime `p` coprime to `h`.  Proprimitivity is `cyclotomic_phase_unit`
and the root identity is `cyclotomic_phase_pow` from `ClockBinomial`;
the characteristic-`p` endomorphism ring instance is proved directly
from `Nontrivial M`. -/

namespace AdaptiveTape.NativeCycle

open Polynomial

/-- The cyclotomic coefficient ring `𝔽_p[q] / Φ_h(q)`. -/
abbrev CycloRing (h p : ℕ) := AdjoinRoot (cyclotomic h (ZMod p))

/-- The cyclotomic phase root. -/
noncomputable def cycloRoot (h p : ℕ) : CycloRing h p :=
  AdjoinRoot.root (cyclotomic h (ZMod p))

/-- Specialization of `sumAdvance_of_scalar_cycles` to the cyclotomic
phase ring `AdjoinRoot (cyclotomic h (ZMod p))`, with `p` prime,
`0 < h`, `gcd h p = 1` (so `(h : ZMod p) ≠ 0`), phase `q = root`,
`L V` commuting pointwise, and each child a scalar cycle
`cyclicProduct · (h * p ^ e) = scalar • 1` at every start.
Conclusion: the `h * p ^ e`-fold sum clock is `(a + c) • 1`. -/
theorem sumAdvance_cyclotomic {h p e : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hcop : Nat.Coprime h p)
    {M : Type} [AddCommGroup M] [Module (CycloRing h p) M] [Nontrivial M]
    (a c : CycloRing h p)
    (L V : ZMod (h * p ^ e) → Module.End (CycloRing h p) M)
    (hcomm : ∀ i j, Commute (V j) (L i))
    (left : ∀ i, AdaptiveTape.cyclicProduct L (h * p ^ e) i = a • 1)
    (right : ∀ j, AdaptiveTape.cyclicProduct V (h * p ^ e) j = c • 1) :
    (AdaptiveTape.leftAdvance L +
      AdaptiveTape.rightAdvance (cycloRoot h p) V) ^ (h * p ^ e) = (a + c) • 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (h * p ^ e) :=
    ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hh) (pow_ne_zero e hp.ne_zero)⟩
  haveI : NeZero (h : ZMod p) :=
    ⟨fun hz => by
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop.symm hz⟩
  haveI : Nontrivial (CycloRing h p) :=
    AdjoinRoot.nontrivial (f := cyclotomic h (ZMod p))
      (Polynomial.degree_cyclotomic_pos h (ZMod p) hh).ne'
  haveI : FaithfulSMul (ZMod p) (CycloRing h p) :=
    AdjoinRoot.faithfulSMul_of_monic_of_degree_pos
      (Polynomial.cyclotomic.monic h (ZMod p))
      (Polynomial.degree_cyclotomic_pos h (ZMod p) hh)
  haveI : CharP (CycloRing h p) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  -- Characteristic `p` of the endomorphism ring, from `Nontrivial M`:
  -- `(n • 1) = 0` evaluated at a constant nonzero row gives `n • m₀ = 0`;
  -- if `p ∤ n` then `(n : ZMod p)` is a unit, hence so is `(n : CycloRing h p)`,
  -- forcing `m₀ = 0`, contradiction.  Conversely `p ∣ n` kills the cast.
  haveI : CharP (Module.End (CycloRing h p)
      (AdaptiveTape.ClockRows (h * p ^ e) M)) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      by_contra hdvd
      obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
      have hnm : (n : CycloRing h p) • m₀ = 0 := by
        have happ := LinearMap.congr_fun hn (fun _ _ => m₀)
        have h2 := congrFun (congrFun happ 0) 0
        simpa [Nat.cast_smul_eq_nsmul] using h2
      have hnZ : (n : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hdvd
      obtain ⟨s, hs⟩ : ∃ s : CycloRing h p, s * (n : CycloRing h p) = 1 :=
        ⟨algebraMap (ZMod p) (CycloRing h p) (n : ZMod p)⁻¹, by
          rw [← map_natCast (algebraMap (ZMod p) (CycloRing h p)) n, ← map_mul,
            inv_mul_cancel₀ hnZ, map_one]⟩
      have hmk : s • ((n : CycloRing h p) • m₀) = m₀ := by
        rw [← mul_smul, hs, one_smul]
      rw [hnm, smul_zero] at hmk
      exact hm₀ hmk.symm
    · intro hdvd
      obtain ⟨k, rfl⟩ := hdvd
      rw [← map_natCast (algebraMap (CycloRing h p)
        (Module.End (CycloRing h p) (AdaptiveTape.ClockRows (h * p ^ e) M))) (p * k)]
      simp [Nat.cast_mul]
  haveI : ExpChar (Module.End (CycloRing h p)
      (AdaptiveTape.ClockRows (h * p ^ e) M)) p := ExpChar.prime hp
  exact AdaptiveTape.sumAdvance_of_scalar_cycles e (cycloRoot h p) a c hh
    (AdaptiveTape.cyclotomic_phase_pow h)
    (fun i hi0 hi1 => AdaptiveTape.cyclotomic_phase_unit hi0 hi1)
    L V hcomm left right

/-- The ABI `clockList` built from two stage lists of length `h * p ^ e`
is a `Cycles (a + c)` list in the cyclotomic phase ring: every rotation
of the replicated sum-clock operator has reverse product `(a + c) • 1`. -/
theorem cycles_clockList_cyclotomic {h p e : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hcop : Nat.Coprime h p)
    {M : Type} [AddCommGroup M] [Module (CycloRing h p) M] [Nontrivial M]
    (a c : CycloRing h p)
    (l r : List (Module.End (CycloRing h p) M))
    (hlen : l.length = h * p ^ e) (hrlen : r.length = h * p ^ e)
    (hcomm : ∀ x ∈ l, ∀ y ∈ r, Commute y x)
    (left : ∀ i, AdaptiveTape.cyclicProduct (stages (b := h * p ^ e) l)
      (h * p ^ e) i = a • 1)
    (right : ∀ j, AdaptiveTape.cyclicProduct (stages (b := h * p ^ e) r)
      (h * p ^ e) j = c • 1) :
    @Cycles (CycloRing h p) (ClockRows (h * p ^ e) M) _ _ _
      (clockList (b := h * p ^ e) (cycloRoot h p) l r) (a + c) := by
  intro u v huv
  set A : @Module.End (CycloRing h p) (ClockRows (h * p ^ e) M) _ _ _ :=
    AdaptiveTape.leftAdvance (stages (b := h * p ^ e) l) +
      AdaptiveTape.rightAdvance (cycloRoot h p) (stages (b := h * p ^ e) r) with hA
  have hlen' : (v ++ u).length = h * p ^ e := by
    have h1 := congrArg List.length huv
    simp only [clockList, List.length_replicate, List.length_append] at h1 ⊢
    omega
  have hmem : ∀ x ∈ v ++ u, x = A := by
    intro x hx
    have hx' : x ∈ clockList (b := h * p ^ e) (cycloRoot h p) l r := by
      rw [huv]
      rcases List.mem_append.1 hx with hh | hh
      · exact List.mem_append.2 (Or.inr hh)
      · exact List.mem_append.2 (Or.inl hh)
    simp only [clockList, List.mem_replicate] at hx'
    exact hx'.2
  have hrep : v ++ u = List.replicate (h * p ^ e) A :=
    List.eq_replicate_iff.mpr ⟨hlen', hmem⟩
  have hmemstage : ∀ (s : List (Module.End (CycloRing h p) M)) (i : ZMod (h * p ^ e)),
      stages (b := h * p ^ e) s i = 1 ∨ stages (b := h * p ^ e) s i ∈ s := by
    intro s i
    unfold stages
    cases h : s[i.val]? with
    | none => exact Or.inl rfl
    | some x => exact Or.inr (List.mem_of_getElem? h)
  have hcomm' : ∀ i j, Commute (stages (b := h * p ^ e) r j)
      (stages (b := h * p ^ e) l i) := by
    intro i j
    rcases hmemstage l i with hl | hl
    · rw [hl]; exact Commute.one_right _
    · rcases hmemstage r j with hr | hr
      · rw [hr]; exact Commute.one_left _
      · exact hcomm _ hl _ hr
  rw [hrep, List.reverse_replicate, List.prod_replicate, hA]
  exact sumAdvance_cyclotomic hp hh hcop a c _ _ hcomm' left right

#print axioms sumAdvance_cyclotomic
#print axioms cycles_clockList_cyclotomic

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

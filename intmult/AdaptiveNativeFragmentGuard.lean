/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFigureBatches
import AdaptiveNativeWideGuard

/-!
# Fragment guard: `W` fits `2 ^ n`, `slotFits`, and `fragment ≤ (2 + m) ^ 100000`

For realized `R, C` in `descRegime cutoff`, pointwise positive, with

  `Nat.clog 2 (R i * C i) ≤ (2 + m i) ^ 90000`   (`m i = interchangeArity parameter i.1.n`),

`cutoff ≥ 2 ^ 200010` and `parameter ≥ 40000`, and
`W = labelW parameter R C` (`AdaptiveNativeLabelHeader`:
`W i = stageLabelCount parameter i.1.n * (R i * C i)`), we prove for every
`i : WidePacket cutoff`:

* `W i ≤ 2 ^ i.1.n` (the dyadic fit needed to build a `NativeGeometry`);
* `Nat.clog 2 (W i) ≤ (2 + m i) ^ 100000` (the fragment bound);
* `slotFits`: `stageReserve parameter i.1.n + m i + stageReserve parameter i.1.n
    ≤ i.1.n - Nat.clog 2 (W i)`, in the exact shape consumed downstream
    (`reserve + interchangeArity parameter n + reserve ≤ n - fragment`;
    cf. `AdaptiveNativeHcostObtain` / `AdaptiveNativeEndpointHypsDischarge`).

and package the actual realized `labelGeometry` (hence `NativeGeometry`)
with that fragment.

Proof outline (no large exponent is ever evaluated):

* `stageLabelCount_poly_arity` (via `labelW_le`) gives
  `W i ≤ (2 + m i) ^ 9200 * (R i * C i)` (`stageArity = interchangeArity`
  definitionally).
* The hypothesis gives `R i * C i ≤ 2 ^ (2 + m i) ^ 90000` via
  `Nat.le_pow_clog`, and `(2 + m i) ^ 9200 ≤ 2 ^ (2 + m i) ^ 90000` since
  `2 + m i ≤ 2 ^ (2 + m i)` and `(2 + m i) * 9200 ≤ (2 + m i) ^ 90000`
  (as `9200 ≤ 4 ^ 7 ≤ (2 + m i) ^ 89999`, using `m i ≥ 2`).
  Hence `W i ≤ 2 ^ (2 * (2 + m i) ^ 90000) ≤ 2 ^ (2 + m i) ^ 100000`,
  i.e. `fragment i = Nat.clog 2 (W i) ≤ (2 + m i) ^ 100000` by
  `Nat.clog_le_of_le_pow`.
* `wideGuard_of_large` (`AdaptiveNativeWideGuard`, using
  `2 ^ 200010 ≤ cutoff < i.1.n` and `parameter ≥ 40000`) gives
  `stageReserve + m i + stageReserve + (2 + m i) ^ 100000 ≤ i.1.n`.
  Combined with the fragment bound this yields both
  `fragment i ≤ i.1.n` (so `W i ≤ 2 ^ fragment i ≤ 2 ^ i.1.n`) and
  `slotFits` by `omega`.
-/

namespace AdaptiveTape.InterchangeNativeFragmentGuard

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.InterchangeNativeLabelHeader
open AdaptiveTape.NativeWideGuard

noncomputable section

variable {cutoff parameter : ℕ} {R C : WidePacket cutoff → ℕ}

/-- **The fragment guard bundle.** Hypotheses: `cutoff ≥ 2 ^ 200010`,
`parameter ≥ 40000`, `R` and `C` realized in `descRegime cutoff` and
pointwise positive, and the smallness hypothesis
`Nat.clog 2 (R i * C i) ≤ (2 + interchangeArity parameter i.1.n) ^ 90000`
for every wide packet `i`. Conclusions, for every `i`:

1. `W i ≤ 2 ^ i.1.n` where `W = labelW parameter R C`;
2. `Nat.clog 2 (W i) ≤ (2 + interchangeArity parameter i.1.n) ^ 100000`;
3. `slotFits`: `stageReserve parameter i.1.n
      + interchangeArity parameter i.1.n + stageReserve parameter i.1.n
      ≤ i.1.n - Nat.clog 2 (W i)`;

and there is an actual `NativeGeometry cutoff parameter` (the label
geometry of `labelW`) whose fragment is `Nat.clog 2 (W i)`, realized in
`descRegime cutoff`, positive, and fitting. -/
theorem fragment_guard
    (hcutoff : 2 ^ 200010 ≤ cutoff)
    (hpar : 40000 ≤ parameter)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hsmall : ∀ i : WidePacket cutoff,
      Nat.clog 2 (R i * C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 90000) :
    (∀ i : WidePacket cutoff,
      labelW parameter R C i ≤ 2 ^ i.1.n) ∧
    (∀ i : WidePacket cutoff,
      Nat.clog 2 (labelW parameter R C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 100000) ∧
    (∀ i : WidePacket cutoff,
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
        i.1.n - Nat.clog 2 (labelW parameter R C i)) ∧
    ∃ G : NativeGeometry cutoff parameter,
      (∀ i : WidePacket cutoff,
        G.fragment i = Nat.clog 2 (labelW parameter R C i)) ∧
      Staff.Realizes (descRegime cutoff) G.fragment ∧
      (∀ i : WidePacket cutoff, 0 < G.fragment i) ∧
      (∀ i : WidePacket cutoff, G.fragment i ≤ i.1.n) := by
  -- Per-packet core: the three quantitative conclusions.
  have key : ∀ i : WidePacket cutoff,
      labelW parameter R C i ≤ 2 ^ i.1.n ∧
      Nat.clog 2 (labelW parameter R C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 100000 ∧
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
        i.1.n - Nat.clog 2 (labelW parameter R C i) := by
    intro i
    set n := i.1.n with hndef
    set m := interchangeArity parameter n with hmdef
    -- Width lower bound: `2 ^ 200010 ≤ cutoff < n`.
    have hn : 2 ^ 200010 ≤ n := le_trans hcutoff (le_of_lt i.2)
    -- `m ≥ 2`, since `m = 1 + 2 ^ e` definitionally.
    have hm2 : 2 ≤ m := by
      show 2 ≤ 1 + 2 ^ interchangeExponent parameter n
      have hpos : (1 : ℕ) ≤ 2 ^ interchangeExponent parameter n :=
        Nat.one_le_two_pow
      omega
    have ha4 : 4 ≤ 2 + m := by omega
    -- Wide guard: reserve + arity + reserve + (2 + m) ^ 100000 ≤ n.
    have hwide := wideGuard_of_large (parameter := parameter) (w := n) hpar hn
    rw [← hmdef] at hwide
    -- Label bound: `W ≤ (2 + m) ^ 9200 * (R * C)` (`stageArity = m` by `rfl`).
    have hWle : labelW parameter R C i ≤ (2 + m) ^ 9200 * (R i * C i) := by
      have h := labelW_le parameter R C i
      have hstage : stageArity parameter n = m := rfl
      rw [hstage] at h
      exact h
    -- `R * C ≤ 2 ^ (2 + m) ^ 90000` from the smallness hypothesis.
    have hRCle : R i * C i ≤ 2 ^ ((2 + m) ^ 90000) :=
      (Nat.le_pow_clog (by decide) (R i * C i)).trans
        (Nat.pow_le_pow_right (by norm_num) (hsmall i))
    -- `(2 + m) ^ 9200 ≤ 2 ^ (2 + m) ^ 90000`.
    have h9200 : 9200 ≤ (2 + m) ^ 89999 := by
      calc 9200 ≤ 4 ^ 7 := by norm_num
        _ ≤ (2 + m) ^ 7 := Nat.pow_le_pow_left ha4 7
        _ ≤ (2 + m) ^ 89999 :=
            Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp1 : (2 + m) * 9200 ≤ (2 + m) ^ 90000 := by
      calc (2 + m) * 9200 ≤ (2 + m) * (2 + m) ^ 89999 :=
            Nat.mul_le_mul_left _ h9200
        _ = (2 + m) ^ 90000 :=
            (Nat.mul_comm _ _).trans (pow_succ (2 + m) 89999).symm
    have hfactor : (2 + m) ^ 9200 ≤ 2 ^ ((2 + m) ^ 90000) := by
      calc (2 + m) ^ 9200 ≤ (2 ^ (2 + m)) ^ 9200 :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le 9200
        _ = 2 ^ ((2 + m) * 9200) := (pow_mul 2 (2 + m) 9200).symm
        _ ≤ 2 ^ ((2 + m) ^ 90000) :=
            Nat.pow_le_pow_right (by norm_num) hexp1
    -- `2 * (2 + m) ^ 90000 ≤ (2 + m) ^ 100000`.
    have h2le : 2 ≤ (2 + m) ^ 10000 := by
      calc (2 : ℕ) ≤ 2 + m := by omega
        _ = (2 + m) ^ 1 := (pow_one _).symm
        _ ≤ (2 + m) ^ 10000 :=
            Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp2 : 2 * (2 + m) ^ 90000 ≤ (2 + m) ^ 100000 := by
      calc 2 * (2 + m) ^ 90000 = (2 + m) ^ 90000 * 2 := Nat.mul_comm _ _
        _ ≤ (2 + m) ^ 90000 * (2 + m) ^ 10000 :=
            Nat.mul_le_mul_left _ h2le
        _ = (2 + m) ^ 100000 := (pow_add (2 + m) 90000 10000).symm
    -- Hence `W ≤ 2 ^ (2 + m) ^ 100000`, so the fragment bound holds.
    have hW100 : labelW parameter R C i ≤ 2 ^ ((2 + m) ^ 100000) := by
      calc labelW parameter R C i ≤ (2 + m) ^ 9200 * (R i * C i) := hWle
        _ ≤ 2 ^ ((2 + m) ^ 90000) * 2 ^ ((2 + m) ^ 90000) :=
            Nat.mul_le_mul hfactor hRCle
        _ = 2 ^ (2 * (2 + m) ^ 90000) :=
            (pow_add 2 _ _).symm.trans
              (congrArg (fun k : ℕ => 2 ^ k) (two_mul _).symm)
        _ ≤ 2 ^ ((2 + m) ^ 100000) :=
            Nat.pow_le_pow_right (by norm_num) hexp2
    have hfrag : Nat.clog 2 (labelW parameter R C i) ≤
        (2 + m) ^ 100000 :=
      Nat.clog_le_of_le_pow hW100
    -- `(2 + m) ^ 100000 ≤ n` from the wide guard, so the fragment fits.
    have hfragn : Nat.clog 2 (labelW parameter R C i) ≤ n := by omega
    have hfits : labelW parameter R C i ≤ 2 ^ n :=
      (Nat.le_pow_clog (by decide) _).trans
        (Nat.pow_le_pow_right (by norm_num) hfragn)
    have hslot : stageReserve parameter n + m + stageReserve parameter n ≤
        n - Nat.clog 2 (labelW parameter R C i) := by omega
    refine ⟨hfits, hfrag, hslot⟩
  refine ⟨fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2, ?_⟩
  -- Package the actual label geometry using the proved dyadic fit.
  have hr := AdaptiveTape.NativeFigureBatches.labelFragment_realizes_of_figures parameter hR hC
  let G : NativeGeometry cutoff parameter := ⟨_,hr, fun i => Nat.clog_le_of_le_pow (key i).1⟩
  exact ⟨G,fun _ => rfl,hr,fun i => Nat.clog_pos (by decide)
    (labelW_gt_one parameter R C hRpos hCpos i),G.fits⟩

/-- **Dyadic fit corollary:** under the hypotheses of `fragment_guard`,
`W i ≤ 2 ^ i.1.n` for every wide packet `i`. -/
theorem labelW_fits_two_pow
    (hcutoff : 2 ^ 200010 ≤ cutoff)
    (hpar : 40000 ≤ parameter)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hsmall : ∀ i : WidePacket cutoff,
      Nat.clog 2 (R i * C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 90000) :
    ∀ i : WidePacket cutoff, labelW parameter R C i ≤ 2 ^ i.1.n :=
  (fragment_guard hcutoff hpar hR hC hRpos hCpos hsmall).1

/-- **Fragment bound corollary:** under the hypotheses of
`fragment_guard`, `Nat.clog 2 (W i) ≤ (2 + interchangeArity parameter i.1.n) ^ 100000`. -/
theorem fragment_le
    (hcutoff : 2 ^ 200010 ≤ cutoff)
    (hpar : 40000 ≤ parameter)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hsmall : ∀ i : WidePacket cutoff,
      Nat.clog 2 (R i * C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 90000) :
    ∀ i : WidePacket cutoff,
      Nat.clog 2 (labelW parameter R C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 100000 :=
  (fragment_guard hcutoff hpar hR hC hRpos hCpos hsmall).2.1

/-- **`slotFits` corollary:** under the hypotheses of `fragment_guard`,
`stageReserve + interchangeArity + stageReserve ≤ n - fragment`. -/
theorem slotFits_of_fragment_guard
    (hcutoff : 2 ^ 200010 ≤ cutoff)
    (hpar : 40000 ≤ parameter)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hsmall : ∀ i : WidePacket cutoff,
      Nat.clog 2 (R i * C i) ≤
        (2 + interchangeArity parameter i.1.n) ^ 90000) :
    ∀ i : WidePacket cutoff,
      stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
        i.1.n - Nat.clog 2 (labelW parameter R C i) :=
  (fragment_guard hcutoff hpar hR hC hRpos hCpos hsmall).2.2.1

#print axioms fragment_guard
#print axioms labelW_fits_two_pow
#print axioms fragment_le
#print axioms slotFits_of_fragment_guard

end

end AdaptiveTape.InterchangeNativeFragmentGuard
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

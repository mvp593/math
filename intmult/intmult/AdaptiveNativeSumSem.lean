/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeTermStep
import AdaptiveNativeTermZero

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativeLiveFieldStep NativeFieldZmod

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- Legal controls underlying a typed path. -/
theorem legal_map_val {p : List {c // Legal l c}} :
    ∀ c ∈ p.map Subtype.val, Legal l c := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  exact d.2

/-- `ready` is preserved by `contribute` over a list of typed paths. -/
theorem ready_runStages_contribute (paths : List (List {c // Legal l c}))
    {s : Banks} (hs : ready l s) :
    ready l (runStages contribute (paths.map fun p => p.map Subtype.val) s) := by
  induction paths generalizing s with
  | nil => exact hs
  | cons p ps ih =>
      exact ih (ready_contribute hs legal_map_val)

/-- One typed path contributes its flat operator to the accumulator. -/
theorem contribute_readFlat (cs : List {c // Legal l c}) {s : Banks}
    (hs : ready l s) {x : Buffer} (hx : Full l x) (hsrc : s.2.1 = x)
    {t : ℕ} (ht : t < l.k) (hM : M = value l.p)
    (hout : (contribute (cs.map Subtype.val) s).2.2.length = l.n) :
    readFlat M (contribute (cs.map Subtype.val) s).2.2 hout t
      = readFlat M s.2.2 hs.2.2.1.len t
        + runOperators (M := M) t cs (readFlat M x hx.len t) := by
  have hP : 0 < M := (Fact.out : Nat.Prime M).pos
  have hs1 : s.1 = l.p := hs.1
  have haccFull : Full l s.2.2 := hs.2.2.1
  have hsweepFull : Full l (sweep (cs.map Subtype.val) s.2.1) :=
    sweep_full l _ _ legal_map_val hs.2.1
  have houtFull : Full l (contribute (cs.map Subtype.val) s).2.2 :=
    (ready_contribute hs legal_map_val).2.2.1
  -- The sweep reaches the typed ticks on `x`.
  have hsweepEq : sweep (cs.map Subtype.val) s.2.1 = runTicks cs x := by
    rw [sweep_typed, hsrc]
  -- Rewrite the contributed accumulator as the addition stream.
  have hcontrib : (contribute (cs.map Subtype.val) s).2.2
      = liveFieldStream (l.p, [true], s.2.2, sweep (cs.map Subtype.val) s.2.1, []) := by
    simp only [contribute, hs1]
  funext j
  have hzout0 : j.val < (contribute (cs.map Subtype.val) s).2.2.length := by
    rw [hout]; exact j.isLt
  have hiout0 : t < ((contribute (cs.map Subtype.val) s).2.2[j.val]'hzout0).length := by
    rw [houtFull.full _ (List.getElem_mem _)]; exact ht
  have hfullOut : Full l (liveFieldStream (l.p, [true], s.2.2,
      sweep (cs.map Subtype.val) s.2.1, [])) :=
    preserve_add l s.2.2 _ haccFull hsweepFull
  have hzout : j.val < (liveFieldStream (l.p, [true], s.2.2,
      sweep (cs.map Subtype.val) s.2.1, [])).length := by
    rw [hfullOut.len]; exact j.isLt
  have hiout : t < ((liveFieldStream (l.p, [true], s.2.2,
      sweep (cs.map Subtype.val) s.2.1, []))[j.val]'hzout).length := by
    rw [hfullOut.full _ (List.getElem_mem _)]; exact ht
  have hzacc : j.val < s.2.2.length := by rw [haccFull.len]; exact j.isLt
  have hiacc : t < (s.2.2[j.val]'hzacc).length := by
    rw [haccFull.full _ (List.getElem_mem _)]; exact ht
  have hzsw : j.val < (sweep (cs.map Subtype.val) s.2.1).length := by
    rw [hsweepFull.len]; exact j.isLt
  have hisw : t < ((sweep (cs.map Subtype.val) s.2.1)[j.val]'hzsw).length := by
    rw [hsweepFull.full _ (List.getElem_mem _)]; exact ht
  -- Pointwise readback of the addition.
  have hadd := add_readback l s.2.2 (sweep (cs.map Subtype.val) s.2.1) hP hM.symm
    j.val t hzout hiout
  -- The sweep term is the flat operator applied to the flat source.
  have hswflat : wordValZ M (((sweep (cs.map Subtype.val) s.2.1)[j.val]?.getD [])[t]?.getD [])
      = runOperators (M := M) t cs (readFlat M x hx.len t) j := by
    have h := congrFun (runTicks_flat (M := M) cs x hx ht hM) j
    rw [readFlat_apply] at h
    rw [hsweepEq]
    exact h
  rw [readFlat_apply, Pi.add_apply, readFlat_apply, hcontrib,
    List.getElem?_eq_getElem hzout]
  simp only [Option.getD_some]
  rw [List.getElem?_eq_getElem hiout]
  simp only [Option.getD_some]
  rw [hadd, hswflat]

/-- **Sum semantics over typed paths, general accumulator.**  Running
`contribute` over the mapped-down paths from any ready bank whose source
is `x` adds, in the flat read at word `t`, the sum over the paths of
their flat operators applied to the flat read of `x`, to the flat read
of the initial accumulator. -/
theorem runStages_contribute_readFlat (paths : List (List {c // Legal l c}))
    {s : Banks} (hs : ready l s) {x : Buffer} (hx : Full l x) (hsrc : s.2.1 = x)
    {t : ℕ} (ht : t < l.k) (hM : M = value l.p)
    (hout : (runStages contribute (paths.map fun p => p.map Subtype.val) s).2.2.length
      = l.n) :
    readFlat M (runStages contribute (paths.map fun p => p.map Subtype.val) s).2.2 hout t
      = readFlat M s.2.2 hs.2.2.1.len t
        + (paths.map fun p => runOperators (M := M) t p (readFlat M x hx.len t)).sum := by
  induction paths generalizing s with
  | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero]
      funext j
      rw [readFlat_apply, readFlat_apply]
      rfl
  | cons p ps ih =>
      have hsrc' : (contribute (p.map Subtype.val) s).2.1 = x := hsrc
      have h1 := contribute_readFlat p hs hx hsrc ht hM
        ((ready_contribute hs legal_map_val).2.2.1).len
      have h2 := ih (ready_contribute hs legal_map_val) hsrc' hout
      exact h2.trans (by rw [h1]; simp only [List.map_cons, List.sum_cons]; rw [add_assoc])

/-- **Sum semantics from the zero accumulator.**  Starting from
`(l.p, x, zeroLike x)`, the flat read at word `t < l.k` of the final
accumulator equals the sum over all typed paths of their flat operators
applied to the flat read of `x`. -/
theorem runStages_contribute_readFlat_zeroLike (paths : List (List {c // Legal l c}))
    {x : Buffer} (hx : Full l x) (hw : 1 ≤ l.w)
    {t : ℕ} (ht : t < l.k) (hM : M = value l.p)
    (hout : (runStages contribute (paths.map fun p => p.map Subtype.val)
      (l.p, x, zeroLike x)).2.2.length = l.n) :
    readFlat M
        (runStages contribute (paths.map fun p => p.map Subtype.val)
          (l.p, x, zeroLike x)).2.2 hout t
      = (paths.map fun p => runOperators (M := M) t p (readFlat M x hx.len t)).sum := by
  have hs : ready l (l.p, x, zeroLike x) := ⟨rfl, hx, full_zeroLike hx, hw⟩
  rw [runStages_contribute_readFlat paths hs hx rfl ht hM hout,
    readFlat_zeroLike M x hx.len t]
  simp

#print axioms ready_runStages_contribute
#print axioms contribute_readFlat
#print axioms runStages_contribute_readFlat
#print axioms runStages_contribute_readFlat_zeroLike

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.Count.LedgerContent

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 100000

namespace CatalanMeasure.GenD.Signed.Count.ContentSharper

open CatalanMeasure.Parametric OAI.InternalCatalan Filter CatalanMeasure.GenD
  CatalanMeasure.GenD.Uniform.Arithmetic CatalanMeasure.GenD.Uniform.LedgerW
  CatalanMeasure.GenD.Uniform.Bank540.Ledger CatalanMeasure.GenD.Uniform.Bank540.Ledger3
  CatalanMeasure.GenD.Uniform.Bank540.Ledger4
  CatalanMeasure.GenD.Uniform.Bank535.Ledger10 CatalanMeasure.GenD.Uniform.Bank532
  CatalanMeasure.GenD.Signed.Count.NullityConstructor
  CatalanMeasure.GenD.Signed.Count.PrefixSource CatalanMeasure.GenD.Signed.Count.ChartSource
  CatalanMeasure.GenD.Signed.Count.WinCertGlue CatalanMeasure.GenD.Signed.Count.ContentAssembly
  CatalanMeasure.GenD.Signed.Count.Ledger CatalanMeasure.GenD.Signed.Count.LedgerContent D58

noncomputable section

/-- The ledger construction supports any certified lower bound on its total area. -/
theorem content_of_ledger_bound (bound : ℚ) (cs : List (Spec × Cnt))
    (h : ∀ c ∈ cs, c.1.P = design ∧ c.1.Check = true ∧ c.2.ok c.1 = true)
    (fams0 : List (NullityLB design)) (old rows : List Row)
    (hold : ∀ o ∈ old, ∃ lb ∈ fams0, WinCert lb o.win)
    (hok : ledgerOK (cs.map cntRow) old rows = true)
    (hgain : bound ≤ (rows.map Row.area).sum) :
    ∃ (lbC : NullityLB design) (gain : ℝ), (bound : ℝ) ≤ gain ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        Real.log ((canonicalNormalizer Signed.dc58.toParameters Signed.dc58.admissible
          (famLB (lbC :: fams0)) 79 Signed.RouteI.dc58_normalizer_cut).D N : ℝ) ≤
          (gDg gain + ε) * (N : ℝ) ^ 2 := by
  simp only [ledgerOK, Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true] at hok
  obtain ⟨⟨⟨hb, hgood⟩, hchain⟩, hsub⟩ := hok
  obtain ⟨lbC, hC⟩ := exists_cert cs h hb
  have hg : ∀ r ∈ rows, 2 ≤ r.a ∧ r.a < r.b ∧ r.b ≤ 78 := fun r hr => by
    have := hgood r hr
    simp only [Row.good, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨lbC, (((rows.map Row.area).sum : ℚ) : ℝ), ?_, ?_⟩
  · have h2 := (Rat.cast_le (K := ℝ)).mpr hgain
    exact h2
  refine hcontent_terminal lbC (rows.map Row.win) _ (sum_area rows) ?_
    (chain_pairwise rows (fun r hr => (hg r hr).2.1.le) hchain) ?_ fams0 ?_
  · intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    obtain ⟨h1, h2, h3⟩ := hg r hr
    simp only [Row.win, cw]
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : ℚ) < r.a := by linarith
      exact_mod_cast this
    · exact_mod_cast h2
    · exact_mod_cast h3
  · intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    right
    simp only [Row.win, cw]
    exact_mod_cast (hg r hr).1
  · intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    rcases hsub r hr with ⟨o, ho, hin⟩ | ⟨o, ho, hin⟩
    · left
      obtain ⟨c, hc, rfl⟩ := ho
      exact Row.within_cert hin (hC c hc)
    · right
      obtain ⟨lb, hl, hcert⟩ := hold o ho
      exact ⟨lb, hl, Row.within_cert hin hcert⟩


/-- A sharper rational lower bound for the same certified ledger. -/
theorem ledger_gain_sharper : (22060765688 / 1000000000 : ℚ) ≤ (ledgerRows.map Row.area).sum := by
  decide +kernel

/-- The original denominator construction with its sharper ledger gain. -/
theorem content : ∃ (lbC : NullityLB design) (gain : ℝ), (22060765688 / 1000000000 : ℝ) ≤ gain ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.log ((canonicalNormalizer Signed.dc58.toParameters Signed.dc58.admissible
        (famLB (lbC :: fams13)) 79 Signed.RouteI.dc58_normalizer_cut).D N : ℝ) ≤
        (gDg gain + ε) * (N : ℝ) ^ 2 := by
  have hold : ∀ o ∈ baseRows, ∃ lb ∈ fams13, WinCert lb o.win := by
    intro o ho
    exact W13_cert _ (W13_rows ▸ List.mem_map_of_mem ho)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    content_of_ledger_bound (22060765688 / 1000000000) pieces pieces_ok
      fams13 baseRows ledgerRows hold ledger_ok ledger_gain_sharper

end
end CatalanMeasure.GenD.Signed.Count.ContentSharper
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

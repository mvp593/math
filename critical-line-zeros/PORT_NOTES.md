# titan20 port to Lean 4.33.0-rc2 — PORT_NOTES

## Success metric (exact)
`lake env lean Submission/PublicKnausgard.lean` under
`PATH=/opt/elan/toolchains/leanprover--lean4---v4.33.0-rc2/bin:$PATH`
in `titan20-pkg/` (seeded `Submission.*` oleans reflink-copied from
`improved-pkg/.lake/build`, no clean build, `.lake/packages` untouched):

**FAIL (exit 1), but far progress: the packed-source unpacker itself works.**
Elapsed 1147.9 s, child max RSS 27,764,168 KB (~27.8 GB) for the full file.
`maxErrors` (100) reached at chunk 25:5431, so chunks 26–29 and the trailing
`candidate_*` theorems were never elaborated in this run. No `native_decide`
used. Seeded oleans were used; improved-pkg untouched; nothing published.

Pre-compat baseline (`/tmp/full.log`, 1262.7 s, RSS 27.4 GB, exit 1) had
102 error-lines including 27 unknown-identifier errors. After the compat
shims below those 27 are gone (0 unknown identifiers in `/tmp/full3.log`);
the remaining 100 errors are deeper 4.35→4.33 semantic/simp/decide drift.

## What was adapted (file: `Submission/PublicKnausgard.lean`, 2.0 MB, packed payload byte-identical)
Only edits OUTSIDE the compressed payload (checksums `#board_tables/#board_text/#board_run`
unchanged, so no mathematical content / `candidateKappa` / statements altered):

1. Import remap (header only):
   - `ChallengeDeps.CandidateSpec` → `Submission.CriticalLineZerosStatement`
   - `Zeta23.*` → `Submission.Zeta23.*` (Statement.SeamClosed, Final, Poisson.PaperFT,
     FromPNTPlus.{Fourier,ZetaBounds,ZetaConj,StrongPNTPrefix,ResidueCalcOnRectangles},
     Hypotheses, Defs.Counting, ZetaReflect, RvM.ZetaGrowth)
   - `Main` → `Submission.GRH.Main` (provides root `riemannHypothesis`, which the
     packed tail references as `_root_.riemannHypothesis` — resolves fine)
   - All Mathlib imports kept verbatim.

2. PORT COMPAT block inserted immediately after imports, before any
   `section`/`namespace` (root level, lines ~53–73) — verified in isolation
   (`lake env lean` on header+compat: all `#check`s pass):
   - `open MeasureTheory in theorem Measurable.of_eval … := measurable_pi_iff.mpr h`
     (verbatim from improved Part1; in 4.33 Mathlib this name does not exist).
   - `theorem Finset.prod_le_one₀ … := Finset.prod_le_one h0 h1`
     (4.35 name; 4.33 name is `Finset.prod_le_one`, same hypotheses — see
     Mathlib/Algebra/Order/BigOperators/GroupWithZero/Finset.lean:78).
   - `theorem Finsupp.mapDomain_apply_of_injective … := Finsupp.mapDomain_apply hf x a`
     (4.33 renamed it `mapDomain_apply`, `@[simp]`, Mathlib/Data/Finsupp/Basic.lean:272).
   - `abbrev QuasiMeasurePreserving … := MeasureTheory.Measure.QuasiMeasurePreserving f μa μb`
     (4.33 fully-qualified name; chunks use it unqualified).

   Note on scope hypothesis: shims were already at root before `section` in both
   runs; the packed chunks share the main environment via
   `PackedSource.runCommands`, so root names resolve. Run 1's unknown-identifier
   errors were simply because the shims did not exist yet in run 1.

3. Unpacker test: header only (imports + PackedSource/BoardSource defs, no
   `#board_*` payload) elaborates clean under 4.33.0-rc2 in 91.6 s
   (RSS 8.2 GB): exit 0, no errors. So the `Lean.Elab` internals used
   (`Parser.parseCommand`, `elabCommandTopLevel`, `getResetInfoTrees`,
   `Language.Snapshot.Diagnostics.ofMessageLog`, `addDecl` with `mkStrLit`,
   etc.) are compatible with 4.33 — **no unpacker adaptation needed**.
   `#board_tables`/`#board_text` decode + chunk checksums also pass (chunks
   0–25 elaborate, errors are inside chunk bodies, not transport).

## Remaining errors after compat fix (first ~5, then categories)
Log: `/tmp/full3.log`. All are **API drift (4.35→4.33)**, none import/remap,
none packed-source transport. 100-error cap hit in chunk 25, so later chunks unseen.

1. `PublicKnausgard.lean (chunk 17):2705:9` — unsolved goals (case zero):
   `⊢ ∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊X⌋₊, Λ x * Real.log ↑x / ↑x ^ 2 ≤ 0` with `1 ≤ X`.
   Empty interval; presumably `simp [Finset.Ioc_self]` closed it in 4.35 but
   simp normal forms changed. (Improved 71338 Part11 uses `simp [Finset.Ioc_self]`.)
2. `(chunk 21):6922:13` — `` `simp` made no progress ``; then
   `(chunk 21):7060:4` unsolved goals `⊢ 1 = ∏ i, un T (p i)` with `p : Fin 0 → ℕ`.
   This is the empty-product case — likely needs the `[simp] fin0_prod_eq_one`
   helper that improved Part1 defines at lines 56–62 (verbatim available;
   titan20 packed Part1 apparently relied on 4.35 simp doing it natively).
   Similarly `(chunk 22):4059` (Fin 0 sum/Tendsto) and `(chunk 25):607`
   (`1 = ∏ x, [][↑x] (u x)` over `Fin [].length`).
3. `(chunk 22):4711:8` — Function expected at `eLpNorm_one_eq_lintegral_enorm`:
   in 4.33 it is an equation (no measurability argument applied as function);
   the 4.35 form took an argument. Signature drift in MeasureTheory Lp norms.
4. `(chunk 22):6822` and `:8321` — Type mismatch after simplification:
   term has type `@Eq ℝ (star (Z x y)) (Z y x)`, expected `@Eq ℝ (Z x y) (Z y x)`
   (and Z0 analogue). `star` on ℝ no longer simplifies away (`star` for real
   matrices / `Complex.star_def` in 4.35 simp set vs 4.33). Cascades to
   `(chunk 22):6865` unsolved `∑ c, v c p * star (v c q) = ∑ k, v k p * v k q`
   and linarith failures at `:8421`.
5. `(chunk 22):8417,8418` + chunk 25 (79×) — `decide` failed, stuck at
   `Classical.choice` / `Classical.decEq` / `Classical.propDecidable`:
   e.g. `(1 = 0) = False`, `{1,3}ᶜ = {0,2}`, `(Equiv.swap 0 1) 2 = 2`,
   `1 0 = 0 ∧ 1 1 = 1 ∧ …`. Hint in log: "due to `open scoped Classical`".
   In 4.35 these `decide`s reduced; in 4.33 the Decidable instances chosen
   (Classical) block reduction. Not `native_decide` — plain `decide`,
   just instance drift. Also one `(kernel) application type mismatch` at
   `(chunk 25):3948`: `eq_false_of_decide (Eq.refl false)` vs
   `decide (2 = 0) = false → …` — same family.
   Errors at chunk 25:587 (`rewrite` pattern `Finset.univ` not found in
   `∑ π, ∏ i, M (π i) i = …`, determinant/cofactor expansion) and :905
   (pattern `jfun 27` not found) are simp/rw normal-form drift, possibly
   cascades from the `decide`/`fin0` failures upstream in the same chunk.

Category counts (full3, 102 error lines incl. cap message):
decide-failed 79, unsolved goals 11, linarith 2, simp-no-progress 2,
type-mismatch-after-simp 2, rewrite-failed 2, function-expected 1,
kernel-type-mismatch 1. Unknown identifiers: **0** (compat shims worked).

## Suggested next steps for parent (not done here, per instructions)
- Add the two `[simp] fin0_*` helpers verbatim from improved Part1:56–62 in the
  compat block (likely fixes chunk 21:7060, chunk 22:4059, chunk 25:607 families).
- For `decide` failures: chunks use `decide` under `open scoped Classical`;
  in 4.33 prefer replacing with `decide +kernel`? — NO, that changes proof
  terms/checksums of packed text, impossible without unpacking. Real fix is
  unpacking chunks (as improved-pkg did: split into Part*.lean) and editing
  bodies, or finding an option/instance shim (e.g. local instance priority)
  that restores reducible Decidable instances without touching payload.
  A global `set_option`/`attribute` shim is worth one cheap experiment.
- `star` simplifications: a compat simp lemma `star` on ℝ (`Real.star_eq_self`?)
  may already exist in 4.33 under a different simp normal form.
- Re-run takes ~19 min and ~28 GB RSS; splitting into Part* files (improved
  pattern) would also let chunks 26–29 be checked independently.

## Files
- `Submission/PublicKnausgard.lean` — adapted, packed, fails as above.
- This `PORT_NOTES.md`.
- improved-pkg untouched; nothing published; `.lake` only seeded by reflink `cp -a`.

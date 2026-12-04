# Xu reuse on the handoff toolchain

The splitting source is not imported by `../check.sh`. The patch
`splitting-le-x.patch` widens Xu's splitting theorem from
`q ≤ exp((log x)^(3/10))` to `q ≤ x`, leaving the original theorem name as
a compatibility wrapper. `singleFieldEstimate_of_ncard_le_x` is the checked
adapter in `../PrimitiveRootPrimes.lean`; `SplittingBridge.lean` is the
conditional endpoint against the widened source. `ArchivedSieveSources.lean`
has been compiled independently and supplies a closed `Artin.AcceptedSieveSources`
with only `propext`, `Classical.choice`, and `Quot.sound`. The final endpoint,
`archived_sources_prove_target : PrimitiveRootPrimes.Target`, is in
`AcceptedSourcesBridge.lean`. The pinned Lean build of `VerifyTarget.lean`
checks both exact types and reports only those three axioms for the source
record, archived BV, the splitting result, the bridge, and the final theorem.
Use `VerifyTarget` as the build target to run the complete local audit.

Extract `../sources/xu-lean.tar.gz` into `XU` (strip one component) and apply
`patch -d "$XU" -p1 <splitting-le-x.patch`. Use OAI and the dependency revisions
from `XU/lake-manifest.json`, with the pinned OAI `lean/patches/*-lean4341.patch`
applied as in `XU/scripts/apply-oai-patches.sh`. In the command below `OAI` is
the extracted OAI `lean` directory, not its repository root. `PKG` is the
same pinned Mathlib package directory as in `../check.sh`.

The shared Batteries artifacts are for Lean 4.34.0, so do not put them on the
4.34.1 import path. Make a package view without Batteries and build its source
into the same output directory before the Xu closure:

```sh
PKG434="$BUILD/packages434"
mkdir -p "$PKG434"
for pkg in "$PKG"/*; do
  [ "$(basename "$pkg")" = batteries ] || ln -sfn "$pkg" "$PKG434/$(basename "$pkg")"
done
python3 build-closure.py --build --lean "$BIN/lean" --packages "$PKG434" --output "$BUILD" \
  --root "$PKG/batteries" Batteries
python3 build-closure.py --build --keep-going --lean-threads 1 \
  --lean "$BIN/lean" --packages "$PKG434" --output "$BUILD" \
  --root "$XU" --root "$OAI" --root "$PNT" --root "$TAUCETI" \
  --root "$CFT/Lean4" --root "$AINTLIB/projects/DedekindResidue" --root "$RELLICH" \
  --root "$PKG/batteries" ArtinPrimitiveRoots.TypeII.MarkedTransfer \
  ArtinPrimitiveRoots.TypeII.Rough ArtinPrimitiveRoots.Splitting
```

The builder defaults to a dry run; `--list` shows uncached modules and their
sources, `--explain MODULE` shows an import path from a target to that module,
and `--critical-path` shows the longest serial chain of uncached modules.
Workers prioritize that chain. Use the same output directory to resume. Existing `.olean` files are
never rebuilt, even if their sources have newer timestamps. Each Lean process
has a timeout of at most 60 seconds. An unchanged timed-out invocation is
skipped on later runs; use `--retry-timeouts` only when a fresh attempt is
warranted. With `--keep-going`, independent branches continue after a failure.
For an oversized file, use `build-incremental.py`
with cuts at command boundaries: it preserves the last checked snapshot and
publishes an `.olean` only after checking the complete source. Pass
`--defer MODULE` to the closure builder while a separate snapshot build
handles that module. To keep the closure builder running even when no module
is ready, pass `--await-build MODULE=PID` with the snapshot builder's live
PID instead. The closure builder resumes dependent work as soon as the
artifact is published and stops waiting if that producer exits. All modes
reuse the same output directory without recompiling existing `.olean` files.
Workers do not block on another builder's module lock: they build independent
ready modules and pick up that artifact once it is published.

For the splitting-only overlay, run `python3 split-counting.py "$XU" "$OVERLAY"`
after applying the patch, and put `--root "$OVERLAY"` before `--root "$XU"`.
After `split-hecke-boundary.py`, run `reuse-splitting-count.py "$XU" "$OVERLAY"
--compiled "$BUILD"` to instantiate the checked generalized field bounds and
count in `prop_splitting_le_x`, preserving both archived statements and the
existing target bridge. `TargetFromKummerZeroFree` independently checks the entire counting-to-target
reduction with only the uniform Kummer zero-free region as input. This is not
the unconditional endpoint; that is `AcceptedSourcesBridge`.

For the Xu zero-free dependency build, `split-cover.py` redirects local
cover consumers to the checked local module and isolates the global
constructor. Run `split-torus.py` after `split-cover.py` to split the long
local torus development. `split-dictionary.py`, `split-reduction-extra.py`,
`split-rellich-defs.py`, `split-rellich-bound.py`, `split-reindexing.py`,
`split-spec-energy.py`, `split-weighted-rescale.py`, and `split-log-bounds.py`
likewise split large proofs across smaller modules. `split-local-int.py`
separates the finite and complex Jacquet integrals and narrows their direct
consumers' imports. `split-xu-sections.py` partitions larger developments
at declaration boundaries; run it separately for `seed-e3`,
`spec-eisenstein-extra`, `spec-residue-combination`, `theta-eis`, `theta-res`,
`theta-assemble`, `analysis-s`, `local-whit`, `a2-zero-free-nodes`,
`reflection-nodes`, `reflection`, `a2-poisson`, `a2-zero-free`, `qs-p1-analytic`,
`qs-c3-helpers`, and `qs-c3-cancel`. Use `--compiled "$BUILD"` to preserve
existing checked parts. Run `split-local-int.py` before `local-whit`,
`split-spec-api.py` before `theta-eis`, and `split-qs-nq2.py` before
`reflection-nodes`. Generate `a2-zero-free-nodes`, `reflection-nodes`, and
`theta-assemble` before `reflection`; generate `reflection` before `a2-poisson`.
Run `a2-poisson` before `a2-zero-free` to enable early zero-free checks.
After `a2-poisson`, run `split-poisson-local.py "$OVERLAY" --compiled "$BUILD"`
to check the four local Euler table cases separately, and
`split-poisson-mellin.py "$OVERLAY" --compiled "$BUILD"` to separate the
Gaussian shear majorant from triple Mellin integrability. The local table
lane starts before Mellin inversion, and the two zero-free row-estimate lanes
rejoin at the tail bound.
After `reflection`, run `split-reflection-frequencies.py "$OVERLAY"`,
`split-reflection-sheets.py "$OVERLAY"`, `split-reflection-large.py "$OVERLAY" 19`,
and `split-reflection-arithmetic.py "$OVERLAY"`. Then run
`split-reflection-assembly.py "$OVERLAY"` and `split-reflection-majorant.py
"$OVERLAY"`. These separate the local ideal arithmetic, the majorants, and the
reflection moment from the forward-factor estimates. The retained and discarded
estimates share only the active-slice definitions and norm positivity; the
public `Reflection.Missing` still re-exports the original zeta majorant. Run
`bridge-euler-reflection.py "$XU_ROOT" "$OVERLAY"` after the arithmetic split
and `bridge-euler-local-sectors.py "$XU_ROOT" "$OVERLAY"` after the Poisson
local table split; the latter reuses the checked prime tables instead of
checking a second copy. Run `split-weight-existence.py "$XU_ROOT" "$OVERLAY"`
before `a2-poisson` and `split-qs-c3-tail.py "$OVERLAY"` after `qs-c3-cancel`.
After generating the Poisson and zero-free overlays, run
`split-endpoint-assembly.py "$XU_ROOT" "$OVERLAY"` to check the ray-class
Euler-factor deletion and narrow-strip Mellin proof independently of the
final Poisson estimates. Pass the same
`--compiled "$BUILD"` to reuse already published artifacts. These changes
preserve the archived public theorem statements.

If cold disk reads dominate, `build-closure.py --mathlib-cache-mirror "$MIRROR"`
can reuse a fast local copy of the pinned Mathlib cache. Copy the compiled
cache without building it, retaining `.olean` sidecars, `.ir`, and `.ir.sig`
files (the signatures are needed for tactics). The mirror is optional; the
normal pinned cache remains a fallback.
`split-qs-basics.py` separates the narrow-sieve theorem from the quadratic
Hecke-family structure, which the target does not use. The theta split lets
reflection estimates and exterior arithmetic build without waiting for the analytic
construction of `ReflectionSetup`. `split-projected-congruence.py` extracts
its finite-place congruence lift so each check fits the per-invocation limit.
`split-spec-api.py` moves the existing C2 continuation API ahead of the C3
residue proof without changing either theorem. `split-hecke-boundary.py`
separates the checked Kummer descent from the Hecke nonvanishing premise,
which is isolated end to end in `TargetFromHeckeZeroFree.lean`.
The Rellich
chart's named predicates retain the original field types up to definitional
equality and avoid expensive repeated structure elaboration. These generators
only write source overlays. If the local
prefix of one was already checked in a Lean snapshot, `emit-snapshot.sh`
can publish that prefix without replaying it (and will skip any existing
artifact).

In a splitting-only CFT overlay, the unrelated `section HilbertClassFields`
at the end of `MathlibFrobeniusHilbertComparison.lean` can be omitted along
with its `SmallHilbertPrincipalization` import. Keep the original closing
namespace. The declaration `arithmeticPrimeArtin_eq_arithmeticFrobeniusAt`
used by public reciprocity remains in the checked prefix. The trimmed module,
`PublicRayClassComparison`, and `FiniteAbelianGlobalReciprocity` all compile.

A dependency build alone is not an axiom audit or an exponent-one proof. The relevant declarations
are `ArtinPrimitiveRoots.TypeII.marked_coefficient_transfer`,
`ArtinPrimitiveRoots.TypeII.rough_type_ii`, and
`ArtinPrimitiveRoots.prop_splitting_le_x`. The scalar cancellation and
coefficient-family conventions must still be matched to the candidate route.

## Candidate count and progression

Run `./check-bhargava.sh` for the offline cross-archive check. The script
verifies the archive hash, applies the single Mathlib API port in
`bhargava-4341.patch`, extracts Xu's finite CRT construction from the hashed
archive, and compiles both on the handoff toolchain. Set `BUILD_DIR` to reuse
an existing compatible build directory. Set `LEAN_PACKAGES` to a
package root containing the pinned `mathlib` checkout and compatible prebuilt
package dependencies when the default cache contains oleans from another Lean
version; the closure builder checks the Mathlib revision and compiler version. `CandidateBridge.lean`
identifies the manuscript count exactly with the finite count in
`PrimitiveRootPrimes.lean`. `ProgressionBridge.lean` proves the manuscript's
`SourceLemma2_4` without extra assumptions. `WeightIdentity.lean` checks the
finite product normalization used in the marked transfer. `ReciprocalTotientBridge.lean` proves the squarefree divisor-count estimate, derives the harmonic
upper bound for the reciprocal-totient prefix, and constructs the exact
`Artin.ManuscriptDistribution.ReciprocalTotientSource` input. It is included in the offline
source-closure check. `DivisorMomentBridge.lean`
proves the rough-pair divisor-square moment using the local OAI harmonic-cube
proof copied under `OAI/NumberTheory/EgyptianFractions/DivisorSquareMean.lean`;
the bridge converts its `Ioc` bound to the manuscript's `Icc`/real-variable
formulation. `DensityPathContinuity.lean` proves continuity of the diagonal density, using
joint continuity on the strict region and the exact one-term density formula
near the upper endpoint. `DensityIntervalIntegrable.lean` then proves
interval-integrability using Xu's uniform finite cutoff and simplex-chart
lemmas. `BuchstabLogIdentity.lean` applies the exponential change of variables
to establish the manuscript's log-coordinate Buchstab integral identity.
`BuchstabJointContinuity.lean` extends Xu's density continuity to the full
positive quadrant by using the exact first-term formula on `w < 2γ`;
`ClassicalBuchstabFactsBridge.lean` assembles continuity, density
nonnegativity, and the integral identity into the exact manuscript structure.
`ReciprocalSquareTail.lean` proves the telescoping reciprocal-square tail
bound. `RoughDiscrepancyBridge.lean` proves exact equality of the manuscript's rough discrepancy and Xu's zero-frequency Type II coefficient, including the density, cutoff, and finite Euler-product conventions. `RoughCoefficientBoundBridge.lean` establishes the uniform pointwise coefficient bound from Xu's density regularity and Mertens input. `RoughCancellationBridge.lean` transfers Xu's low/high-frequency estimates to the source's arbitrary real-indexed scales and finite intervals, and combines both estimates to prove the complete `SourceProposition10_3` field. Both new results pass a standard-axiom audit. The checker applies `xu-rough-api.patch` to expose Xu's already proved general upper-scale high-frequency estimate (only visibility changes). `SourceLemma10_2Bridge.lean` develops the separate uniform marked-transfer bridge; its `selectedSourceCoefficientFamily` constructor turns a total `Option`-valued selection satisfying source Good conditions into a Xu coefficient family, with an empty square-root fallback; `selectedSourceCoefficientFamilyOfCompleteGood` builds the family from the full source selector predicate; `selectedSourceFamily_cancellation_of_completeGood` transfers source ScaleCancellation to Xu long cancellation, including the empty branch. `marked_transfer_for_selectedSourceFamily` packages the Xu marked bound; `marked_transfer_allFamilies` retains the threshold-before-family quantifier order. `selectedSourceAuxiliary_toXu` translates source beta support/bounds and selector invariance into Xu's hypotheses; `sourceBilinear_le_of_selectedTransfer` returns the source bilinear estimate for an encoded good selection, and `sourceBilinear_le_of_completeSelection` supplies the family-field identities from the selector construction. `selectedSourceScore`, `selectedSourceScore_le_of_sourceBound` (which proves normalization denominator positivity from the scale-product lower bound), and `uniformizeSelectedSourceScore` set up Xu's global selection-uniformization step for the normalized source estimate. Its checked `familyTerms_eq_Icc` lemma identifies Xu's filtered dyadic sum with a source interval represented by `Icc`; `source_interval_to_xu` supplies Xu's natural-interval and dyad-containment hypotheses; `scaleFamily_lower_exponent` converts source scale bounds to Xu's smaller-exponent family bounds; and `hasLongCoefficientCancellation_of_source` converts eventual manuscript cancellation into Xu's long-cancellation hypothesis for a selected family, including the empty-interval case. `xu_markedBilinear_eq_source` also equates Xu's marked sum with the source bilinear form after zero-extending the second coefficient to the full dyad. `no_active_eventually_of_scale_constants` and `source_marked_bound_vacuous_of_c1_gt_c2` handle the incompatible-constants case `c₁ > c₂`, proving the active family eventually empty and the exact marked-output bound vacuous. `MarkedDefinitionsBridge.archived_isRough_iff_roughAbove` identifies the source and Xu rough-support predicates exactly, while `archived_alpha_on_dyad` transfers the roughness and logarithmic size bounds through zero-extension of a selected source interval into Xu's dyadic coefficient interface. The bridge now completes and compiles the exact archived `SourceLemma10_2` proposition as `sourceLemma10_2_complete`. Its per-selector estimate comes from the common marked-transfer threshold, with the normalized score globalized via Xu's `familyUniformization`; both empty selections and `c₁ > c₂` are handled. The theorem's axiom audit reports only the standard Lean axioms. `CofactorLogMomentBridge.lean` proves the entire `Artin.ClassicalCofactorProducts`
input: the logarithmic prime-moment bound from the pinned PNT archive, the
square-factor estimate on the actual unmarked interval, and the Euler-product
lower bound from the ordinary Mertens upper and lower bounds. The theorem is
checked with warnings as errors and uses only standard Lean axioms. To include these
Xu/PNT-backed targets in the offline check, set `XU_ROOT` to the
extracted Xu source root and `OAI_ROOT`/`PNT_ROOT` to their extracted source
roots; without the optional roots, the check still runs the Bhargava/OAI
bridge targets. The exact target still requires the remaining analytic inputs of
`Artin.AcceptedSieveSources` and the conditional `SplittingBridge.lean` endpoint
against the widened splitting theorem; see the reproducible separate Batteries
build above.

`BlockBridge.lean` checks `SourceLemma11_1` with the actual archived finite
mass and remainder definitions. `MarkedDefinitionsBridge.lean` checks exact
agreement of the closed bands, their mass and weight, the rough cutoff, and
the selector invariance and dyad conventions. To reproduce, include the
extracted and patched Bhargava `artin_lean` directory and this `xu-port`
directory as additional `--root` arguments, and `BlockBridge`,
`MarkedDefinitionsBridge`, `ClassicalMertensBridge`, `BandMassBridge`, and
`PrimeDistributionBridge` and `RoughDensityBridge` as targets in the import-closure command. `ClassicalMertensBridge.lean`
proves the Euler product limit and both weak bounds, shifted prime Mertens,
and the uniform prime-block estimate; `BandMassBridge.lean` proves both
band-mass fields. `RoughDensityBridge.lean` identifies the exact simplex densities across the archives, and discharges density continuity, the rapid Buchstab bound, and density nonnegativity from Xu's proved rough-density lemmas.

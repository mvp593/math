#!/usr/bin/env bash
# Check the two cross-archive bridges on the handoff toolchain; no downloads.
set -euo pipefail
cd "$(dirname "$0")/.."
packages=${LEAN_PACKAGES:-/work/problems/catalan/candidate-269.78163755-434/.lake/packages}
bin=${LEAN_BIN:-/work/.math-state/lean-cache/elan/toolchains/leanprover--lean4---v4.34.1/bin}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
archive=sources/artin_positive_proportion_lean_checked_core.zip
printf '%s  %s\n' 64989cdf9e312e937d43ba8bf983481cafb0780e8022cd32ff024226cf545187 "$archive" | sha256sum -c
unzip -q "$archive" -d "$work"
patch -d "$work/artin_lean" -p1 <xu-port/bhargava-4341.patch
python3 xu-port/extract-progression.py > "$work/XuQuadraticProgression.lean"
roots=(--root . --root xu-port --root "$work" --root "$work/artin_lean")
targets=(CandidateBridge ProgressionBridge WeightIdentity DivisorMomentBridge ReciprocalTotientBridge MediumPNTLogSaving LogarithmicIntegralIncrementBound BVLiPointwiseTransfer)
if [[ -n "${XU_ROOT:-}" ]]; then
  rough_source="$XU_ROOT/ArtinPrimitiveRoots/TypeII/Rough.lean"
  if grep -q '^private theorem high_frequency_upper_scale' "$rough_source"; then
    patch -d "$XU_ROOT" -p1 <xu-port/xu-rough-api.patch
  fi
  if ! grep -q '^theorem high_frequency_upper_scale' "$rough_source"; then
    echo "Xu source lacks the expected high_frequency_upper_scale declaration" >&2
    exit 1
  fi
  roots+=(--root "$XU_ROOT")
  targets+=(DensityPathContinuity DensityIntervalIntegrable BuchstabLogIdentity BuchstabJointContinuity ClassicalBuchstabFactsBridge ReciprocalSquareTail CofactorLogMomentBridge FourierInversionBridge RoughDiscrepancyBridge RoughCoefficientBoundBridge RoughCancellationBridge SourceLemma10_2Bridge)
fi
if [[ -n "${OAI_ROOT:-}" ]]; then roots+=(--root "$OAI_ROOT"); fi
if [[ -n "${BV_ROOT:-}" ]]; then
  roots+=(--root "$BV_ROOT")
  if [[ -d "$BV_ROOT/.lake/packages/Robin1984" ]]; then
    roots+=(--root "$BV_ROOT/.lake/packages/Robin1984")
  fi
  targets+=(BVPrefixMaximal BVArchivePrefixBridge BVArchiveLiPointwise BVMaximalDiscrepancyAggregate BVArchiveSmallEndpoint)
fi
if [[ -n "${PNT_ROOT:-}" ]]; then
  roots+=(--root "$PNT_ROOT")
  # PrimeNumberTheoremAnd's public modules import Architect from this sibling.
  if [[ -d "$(dirname "$PNT_ROOT")/LeanArchitect" ]]; then
    roots+=(--root "$(dirname "$PNT_ROOT")/LeanArchitect")
  fi
  targets+=(MediumPNTQuantitative MediumPNTIntegralDecomposition MediumPNTLiIdentity MediumPNTArchivedLiBridge BVLiAggregation BVLiAggregateAbsorption BVLiAggregateEventual)
fi
if [[ -n "${BV_ROOT:-}" && -n "${PNT_ROOT:-}" ]]; then
  targets+=(BVArchiveErrorEnvelope BVArchiveEnvelopeAggregate BVArchiveSource)
  if [[ -n "${XU_ROOT:-}" ]]; then targets+=(ArchivedSieveSources); fi
fi
python3 xu-port/build-closure.py --build --lean "$bin/lean" --packages "$packages" \
  "${roots[@]}" --output "${BUILD_DIR:-$work/build}" --jobs "${JOBS:-4}" \
  --lean-threads 1 --timeout 55 --keep-going "${targets[@]}"

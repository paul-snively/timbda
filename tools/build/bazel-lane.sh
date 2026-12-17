#!/bin/sh
# bazel-lane.sh - the bazel half of the "bazel builds, nix checks consume as
# prebuilt" contract (docs/PLAN.md § 6; decision 9 § 5.0 item 4: the M1
# bazel-attestation lane).
#
# WHAT IT DOES.  Runs the bazel graph over the dialect - TableGen generation,
# the dialect + canonicalization libraries, and the dialect test - against the
# hermetic-llvm pin in MODULE.bazel, and records the exact result in
# tools/build/bazel-lane-status.txt (the artifact the flake check
# `checks.bazel-native-tests` consumes).  bazelisk itself comes from the
# flake: the intended invocation is
#     nix develop .#cpp -c tools/build/bazel-lane.sh
#
# WHY THE STATUS IS CONTENT-HASHED.  The nix-side check re-runs
# `sha256sum -c` over the source-hash block this script embeds, against its
# own copy of the tree, and refuses on any mismatch.  Prebuilt evidence is
# therefore bound to the exact dialect/pin content it claims to have built:
# a stale status against a changed dialect is a red gate, not an unchecked
# claim.  No timestamp is written - the content hashes are the freshness
# signal, and git already knows when the lane ran.
#
# On bazel failure nothing is rewritten: the last green status remains paired
# with the last tree it actually matches.
#
# COMMITTED EVIDENCE.  The green run also copies the generated
# dialect/TimbdaCanonicalization.cpp.inc into
# tools/build/bazel-evidence/, and its sha256 joins the source-hash block.
# That is the cross-graph text interface PLAN § 6 demands: the nix-side lit
# lane (checks.dialect-lit-tests) and the audit's populate check read the
# committed copy (bazel-out symlinks do not survive the nix tree copy -
# measured), and the attestation lane's `sha256sum -c` binds it to this run.
set -e
cd "$(dirname "$0")/../.."
OUT="tools/build/bazel-lane-status.txt"
LOG="$(mktemp)"

# The M1 lane target set (decision 9 item 4): generated rewriters, the
# canonicalization TU, the dialect ops library, and its test.  Extended
# 2026-12-16 by the executable canonicalizer pins (issue #4/#5 increment) and
# 2026-12-17 by the timbda-opt driver + its lit pins (T-006 acceptance b+c:
# canonicalize_lit_test runs prim-fold.mlir's RUN line with the hermetic
# driver and FileCheck - the result reaches the gate through this status).
#
# Memory discipline (2026-11-27, decision 20 run): this host may carry a large
# resident workload, so the lane can run under an explicit parallelism cap
# instead of bazel's core-count defaults.  TIMBDA_BAZEL_JOBS maps to --jobs.
# (TIMBDA_BAZEL_LOCAL_RAM_RESOURCES would map to bazel's --local_ram_resources,
# but that flag is measured unrecognized on bazel 9.3.2; --jobs is this
# bazel's envelope knob.  With the LLVM/MLIR link peaks, --jobs=4 fits a
# ~10 GiB footprint - the lane ran at that setting on the decision-20 day.)
BAZEL_MEM_FLAGS=""
if [ -n "${TIMBDA_BAZEL_JOBS:-}" ]; then BAZEL_MEM_FLAGS="$BAZEL_MEM_FLAGS --jobs=$TIMBDA_BAZEL_JOBS"; fi
if ! bazel --batch test $BAZEL_MEM_FLAGS \
      //dialect:timbda_dialect_test \
      //dialect:timbda_canonicalization_test \
      //dialect:canonicalize_lit_test \
      //dialect:TimbdaCanonicalization \
      //dialect:TimbdaCanonicalizationIncGen \
      //dialect:TimbdaDialect > "$LOG" 2>&1; then
  echo "bazel-lane: bazel FAILED - status NOT updated.  Log tail:" >&2
  tail -25 "$LOG" >&2
  exit 1
fi

COMPLETED=$(grep -m1 '^INFO: Build completed' "$LOG" || true)
[ -n "$COMPLETED" ] || { echo "bazel-lane: no 'Build completed' line - refusing" >&2; exit 1; }
TESTLINES=$(grep -E '^//dialect:[A-Za-z_]+ +.*(PASSED|FAILED|TIMEOUT)' "$LOG" || true)
case "$TESTLINES" in
  *FAILED*|*TIMEOUT*) echo "bazel-lane: test summary contains FAILED/TIMEOUT - refusing" >&2; exit 1;;
esac
[ -n "$TESTLINES" ] || { echo "bazel-lane: no dialect test summary line - refusing (vacuous run)" >&2; exit 1; }

# Materialize the generated rewriter text as committed, hash-bound evidence
# (the nix-side lit/audit lanes cannot see bazel-out symlinks - measured).
INC_SRC=bazel-out/k8-fastbuild/bin/dialect/TimbdaCanonicalization.cpp.inc
test -f "$INC_SRC" \
  || { echo "bazel-lane: bazel reported success but $INC_SRC is missing - refusing" >&2; exit 1; }
mkdir -p tools/build/bazel-evidence
cp "$INC_SRC" tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc
chmod 644 tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc

{
  echo '# timbda bazel-lane status - consumed by flake check checks.bazel-native-tests'
  echo '# Regenerate: nix develop .#cpp -c tools/build/bazel-lane.sh'
  echo 'lane=timbda-bazel-native-tests'
  echo "bazel_version=$(bazel --version 2>&1 | grep -m1 '^bazel ')"
  echo "bazelversion_file=$(cat .bazelversion)"
  echo "llvm_bazel_dep=$(grep -m1 'bazel_dep(name = "llvm"' MODULE.bazel)"
  echo 'build_targets=//dialect:timbda_dialect_test //dialect:timbda_canonicalization_test //dialect:canonicalize_lit_test //dialect:TimbdaCanonicalization //dialect:TimbdaCanonicalizationIncGen //dialect:TimbdaDialect'
  echo "build_completed=$COMPLETED"
  echo "test_summary=$(printf '%s' "$TESTLINES" | tr '\n' ';')"
  echo 'bazel_rc=0'
  echo '=== source hashes ==='
  sha256sum dialect/*.td dialect/*.cpp dialect/*.h dialect/*.sh dialect/BUILD.bazel \
    tests/lit/canonicalize/prim-fold.mlir tests/lit/canonicalize/BUILD.bazel \
    MODULE.bazel MODULE.bazel.lock .bazelversion tools/pins/pins.toml \
    tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc
} > "$OUT"

echo "bazel-lane: wrote $OUT ($(wc -l < "$OUT") lines); $COMPLETED"

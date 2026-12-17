#!/usr/bin/env bash
# canonicalize_lit_test.sh - bazel-side execution of the RUN line of
# tests/lit/canonicalize/prim-fold.mlir:
#     %timbda_opt %s --canonicalize | FileCheck %s
# (T-006 runner placement: the binary lives on the bazel side of the
# two-graph contract; the nix llvm-lane keeps its honest REQUIRES skip.  See
# the lit file's header.)
#
# args injected by the sh_test target: <timbda_opt> <FileCheck> <module .mlir>
set -euo pipefail
OPT="$1"
FC="$2"
MODULE="$3"
"$OPT" "$MODULE" --canonicalize | "$FC" "$MODULE"
echo "canonicalize-lit ok: prim-fold.mlir (14 pins, kernel-table verdicts)"

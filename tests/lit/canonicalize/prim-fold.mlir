// tests/lit/canonicalize/prim-fold.mlir - the timbda-opt canonicalization
// pins (docs/TOOLING.md T-006, scheduled into M3 by PLAN decision 23 (d)).
//
// M2-era history: this file was a skeleton whose timbda-opt feature
// requirement kept it UNSUPPORTED in checks.dialect-lit-tests - an honest
// skip, not a fake pass.  Amendment 2026-12-16 (issue #4/#5 increment): the
// blind spot the skip admitted was closed at the pattern level by
// //dialect:timbda_canonicalization_test (14 pins).  Amendment 2026-12-17
// (driver increment, T-006 acceptance items b+c): the skeleton body and the
// "TODO(M2): real IR + exact CHECKs pinned from evidence, not invented here"
// are now discharged.  The IR below and the expected VERDICTS are re-
// expressions of the 14 unit-lane pins, themselves verdict-for-verdict from
// the kernel `prim_total` table (coq/Syntax.v 352-357) and the gate-pinned
// Coq div quadrants (Compile.v c_prim_div_floor_negq/negp).  The PRINT
// spellings (`-4 : i64` etc. - signed decimal, and the vanished operand
// literals from the greedy driver's `Pure`-chain erasure) were observed from
// the driver binary itself on this build, not assumed.
//
// Runner note (measured design decision, T-006 dated amendment): the binary
// lives on the bazel side of the two-graph contract (bazel builds the
// dialect; nix must not build it - decision 9's separate trusted roots), so
// the RUN line below is executed hermetically by //dialect:canonicalize_lit_test
// in the bazel lane, and the status artifact carries the result to
// checks.bazel-native-tests.  In checks.dialect-lit-tests (nix llvm-lit) the
// REQUIRES below keeps the honest skip: no timbda-opt binary exists in that
// graph, and a nix-side binary would mean nix compiling the dialect against
// its own LLVM vintage - a second, different build of the very artifact the
// contract says nix only consumes.
//
// REQUIRES: timbda-opt
// RUN: %timbda_opt %s --canonicalize | FileCheck %s

// Each function is one kernel-table row inside the stable wrapper frame
// (func.func-return keeps the `Pure` chain live; `@f` is never rewritten -
// no generated rule mentions Glob).  After the fold, FileCheck reads the
// verdict OP: timbda.int (success; value + width pinned), timbda.fail (the
// row's PFail), and CHECK-NOT timbda.prim (no stuck prim survives these
// rows).  The operands vanish with the fold (trivially-dead `Pure` erasure).
//
// The explicit `module {` anchor is load-bearing (measured on the first
// driver run): at this pin, file parsing is strict - a source with 14
// top-level ops and no anchor fails with "source must contain a single
// top-level operation".

module {

// add[7,-2] at i8 -> 5 (Syntax.v 346; the #4 sign fix: pre-fix this folded
// to 2^64+5-style garbage via the zext sign loss).
// CHECK-LABEL: func @add_7_neg2_i8
// CHECK: timbda.int 5 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @add_7_neg2_i8() -> !timbda.value {
  %a = timbda.int 7 : i8
  %b = timbda.int -2 : i8
  %c = timbda.prim add[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// add[-1,-1] at i64 -> -2 (signed into the mirror, signed out).
// CHECK-LABEL: func @add_neg1_neg1_i64
// CHECK: timbda.int -2 : i64
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @add_neg1_neg1_i64() -> !timbda.value {
  %a = timbda.int -1 : i64
  %b = timbda.int -1 : i64
  %c = timbda.prim add[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// Floor division, both negative quadrants (Syntax.v 356 `a / b` = Coq Z.div;
// authority: Compile.v c_prim_div_floor_negq / c_prim_div_floor_negp, both
// pinned `VInt (-4)` by reflexivity in the gate corpus).
// CHECK-LABEL: func @div_7_neg2_floor
// CHECK: timbda.int -4 : i64
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @div_7_neg2_floor() -> !timbda.value {
  %a = timbda.int 7 : i64
  %b = timbda.int -2 : i64
  %c = timbda.prim div[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @div_neg7_2_floor
// CHECK: timbda.int -4 : i64
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @div_neg7_2_floor() -> !timbda.value {
  %a = timbda.int -7 : i64
  %b = timbda.int 2 : i64
  %c = timbda.prim div[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// PNeg (Syntax.v 350).
// CHECK-LABEL: func @neg_5_i8
// CHECK: timbda.int -5 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @neg_5_i8() -> !timbda.value {
  %a = timbda.int 5 : i8
  %c = timbda.prim neg[%a]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// The comparison rows, Syntax.v 354-357 (the #5 fix: Geq/Leq are direct
// transcriptions; success carries the FIRST operand; a false comparison is
// PFail via RewPrimFail).
// CHECK-LABEL: func @gt_3_2
// CHECK: timbda.int 3 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @gt_3_2() -> !timbda.value {
  %a = timbda.int 3 : i8
  %b = timbda.int 2 : i8
  %c = timbda.prim gt[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @geq_3_2
// CHECK: timbda.int 3 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_3_2() -> !timbda.value {
  %a = timbda.int 3 : i8
  %b = timbda.int 2 : i8
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @geq_2_3_fail
// CHECK: timbda.fail
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_2_3_fail() -> !timbda.value {
  %a = timbda.int 2 : i8
  %b = timbda.int 3 : i8
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @geq_2_2_eq
// CHECK: timbda.int 2 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_2_2_eq() -> !timbda.value {
  %a = timbda.int 2 : i8
  %b = timbda.int 2 : i8
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @leq_2_3
// CHECK: timbda.int 2 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @leq_2_3() -> !timbda.value {
  %a = timbda.int 2 : i8
  %b = timbda.int 3 : i8
  %c = timbda.prim leq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @leq_3_2_fail
// CHECK: timbda.fail
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @leq_3_2_fail() -> !timbda.value {
  %a = timbda.int 3 : i8
  %b = timbda.int 2 : i8
  %c = timbda.prim leq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// Same row at i64 (the #5 mis-swap measured at multiple widths; pinned at
// both).
// CHECK-LABEL: func @geq_3_2_i64
// CHECK: timbda.int 3 : i64
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_3_2_i64() -> !timbda.value {
  %a = timbda.int 3 : i64
  %b = timbda.int 2 : i64
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// The strict-pair flip witnesses, both directions (pre-fix the arms answered
// each other's relation: geq[2,1] failed and geq[1,2] succeeded; the kernel
// answers geq[2,1] = PRes 2 and geq[1,2] = PFail).
// CHECK-LABEL: func @geq_2_1
// CHECK: timbda.int 2 : i8
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_2_1() -> !timbda.value {
  %a = timbda.int 2 : i8
  %b = timbda.int 1 : i8
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

// CHECK-LABEL: func @geq_1_2_fail
// CHECK: timbda.fail
// CHECK: timbda.glob @f
// CHECK: timbda.app
// CHECK: return
// CHECK-NOT: timbda.prim
func.func @geq_1_2_fail() -> !timbda.value {
  %a = timbda.int 1 : i8
  %b = timbda.int 2 : i8
  %c = timbda.prim geq[%a, %b]
  %g = timbda.glob @f
  %w = timbda.app %g, %c
  return %w : !timbda.value
}

}

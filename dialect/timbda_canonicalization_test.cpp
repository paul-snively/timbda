//===- timbda_canonicalization_test.cpp - executable canonicalizer pins ---===//
//
// The executable-coverage increment for GitHub issues #4/#5 (probe
// docs/probes/p533/, 2026-12-16): the Z mirror over SIGNED literals and the
// Geq/Leq comparison rows, driven through the REAL generated pattern set
// (`populateTimbdaCanonicalization` = `populateWithGenerated`, the 23 DRR
// rewriters) and `applyPatternsGreedily` - the same pipeline the canonicalize
// pass drives - at i8/i64 widths, with the kernel table (coq/Syntax.v 352-357
// `prim_total`) as the single authority for every expected verdict.  This is
// the executable lane the lit file could not run (`tests/lit/canonicalize/
// prim-fold.mlir` REQUIRES: timbda-opt - the honest skip); the timbda-opt
// driver itself stays ledgered TOOLING work (docs/TOOLING.md T-005 family),
// and the pins below are its regression seed.
//
// Counterparty law (docs/probes/p533/p533_cxx.cpp, measured at `a6532be0`):
// at the pre-fix pin the same expectations FAILED - `zOf`'s `zext` misread
// every negative literal (add[7,-2] folded to 18446744073709551621, the
// 128-bit two's-complement reading of -2's bits), and the Geq/Leq arms each
// answered the OTHER relation (geq[3,2] failed where the kernel answers
// `PRes 3`).  Those mismatches are the defect record; the green pins below
// are its counterparty.
//
// Method.  Each pin is one prim row inside a stable `timbda.app @f, _`
// wrapper (no rule in the 23 mentions Glob, so the wrapper never rewrites and
// keeps the folded result as its argument).  After the greedy fold the test
// reads the wrapper's argument DEFINING OP semantically - IntOp (success,
// compared as `getSExtValue`), FailOp (the row's PFail answer), or a still-
// present PrimOp (stuck) - never a textual substring: APInt attribute
// PRINTING is sign-ambiguous (the probe printed 18446744073709551621), the
// value itself is not.
//===----------------------------------------------------------------------===//

#include <cstdint>
#include <cstdio>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/DialectRegistry.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Transforms/GreedyPatternRewriteDriver.h"

#include "TimbdaCanonicalization.h"
#include "TimbdaDialect.h"

using namespace mlir;
// The dialect's ops live in `timbda::` (TimbdaOps.h.inc); the test names them
// unqualified exactly as TimbdaCanonicalization.cpp does.
using namespace timbda;

namespace {

int failures = 0;

void fail(const char *name, const char *what) {
  std::fprintf(stderr, "FAIL %s: %s\n", name, what);
  ++failures;
}

enum class Want { Int, Fail, Stuck };

// Fold `src` with the full generated pattern set and classify the wrapper
// argument: the defining op that the RewPrim / RewPrimFail rewriters left
// behind.  `wantInt` is compared sign-extended (the kernel VInt is Z).
void runPin(const char *name, MLIRContext &context, const char *src,
            Want want, int64_t wantInt = 0) {
  // Measured at this MLIR pin (LLVM 23.1.0): the MLIRContext* overload of
  // parseSourceString yields OwningOpRef<Operation *> (the string anchor is
  // always a ModuleOp; the OwningModuleRef alias is gone).
  OwningOpRef<Operation *> module = parseSourceString(src, &context);
  if (!module) {
    fail(name, "parse");
    return;
  }
  RewritePatternSet patterns(&context);
  timbda::populateTimbdaCanonicalization(patterns);
  if (failed(applyPatternsGreedily(module.get(), std::move(patterns)))) {
    fail(name, "rewrite driver");
    return;
  }

  TimbdaAppOp app;
  module->walk([&](TimbdaAppOp op) {
    if (!app)
      app = op;
  });
  if (!app) {
    fail(name, "wrapper AppOp vanished or never matched");
    return;
  }

  Operation *arg = app.getArg().getDefiningOp();
  if (!arg) {
    fail(name, "wrapper argument has no defining op");
    return;
  }

  auto match = [&](bool ok) {
    if (ok)
      std::printf("ok %s\n", name);
    else
      fail(name, "verdict does not match the kernel table");
  };

  if (auto intOp = dyn_cast<TimbdaIntOp>(arg)) {
    match(want == Want::Int && intOp.getValue().getSExtValue() == wantInt);
    return;
  }
  if (isa<TimbdaFailOp>(arg)) {
    match(want == Want::Fail);
    return;
  }
  if (isa<TimbdaPrimOp>(arg)) {
    match(want == Want::Stuck);
    return;
  }
  fail(name, "unexpected defining op behind the wrapper");
}

std::string pin(const char *operandDefs, const char *primExpr) {
  // Assembly shapes pinned from the parser/printer round-trip measured on
  // this build: `prim <case>[operands]`, `glob @sym`, `app callee, arg` -
  // no SSA type annotations, because each op's single `!timbda.value` result
  // is ODS-inferrable and the custom formats do not parse one (a trailing
  // `: !timbda.value` is a parse error).  The enum attribute's full spelling
  // `#timbda<prim add>` parses as well (the generic-form route); the custom
  // format wants the bare case mnemonic.
  //
  // The `func.func @main ... return %w` frame is load-bearing: every timbda
  // value op carries the `Pure` trait (Timbda.td:120-123), and
  // applyPatternsGreedily erases trivially-dead op chains - a bare-module
  // wrapper whose result had no uses was measured vanishing root-to-leaf,
  // fold and all.  The return keeps the chain live to the verdict read.
  // Inside, `@f` stays a legal symbol reference; no generated rule mentions
  // Glob (measured against dialect/TimbdaPatterns.td), so the wrapper is
  // stable.
  return std::string("module {\n") +
         "  func.func @main() -> !timbda.value {\n" +
         operandDefs + "    %c = timbda.prim " + primExpr + "\n" +
         "    %g = timbda.glob @f\n" +
         "    %w = timbda.app %g, %c\n" +
         "    return %w : !timbda.value\n  }\n}\n";
}

} // namespace

int main() {
  DialectRegistry registry;
  registry.insert<timbda::TimbdaDialect, func::FuncDialect>();
  MLIRContext context(registry);

  // ---- issue #4: the Z mirror over SIGNED literals (Syntax.v 352-355). ----
  // The pre-fix zext made -2 the 128-bit 18446744073709551614 and poisoned
  // every row touching it; the pins below are exactly the p533 measurements,
  // answered the kernel way now.
  {
    auto m = pin("  %a = timbda.int 7 : i8\n  %b = timbda.int -2 : i8\n",
                 "add[%a, %b]");
    runPin("add_7_neg2_i8", context, m.c_str(), Want::Int, 5);
  }
  {
    auto m = pin("  %a = timbda.int -1 : i64\n  %b = timbda.int -1 : i64\n",
                 "add[%a, %b]");
    runPin("add_neg1_neg1_i64", context, m.c_str(), Want::Int, -2);
  }
  // Floor division, both negative quadrants (`Z.div`; mirrors Compile.v
  // c_prim_div_floor_negq/negp - the kernel answers -4 for both).  The
  // pre-fix mirror measured div[7,-2] = 0 and div[-7,2] = 9223372036854775804.
  {
    auto m = pin("  %a = timbda.int 7 : i64\n  %b = timbda.int -2 : i64\n",
                 "div[%a, %b]");
    runPin("div_7_neg2_floor", context, m.c_str(), Want::Int, -4);
  }
  {
    auto m = pin("  %a = timbda.int -7 : i64\n  %b = timbda.int 2 : i64\n",
                 "div[%a, %b]");
    runPin("div_neg7_2_floor", context, m.c_str(), Want::Int, -4);
  }
  {
    auto m = pin("  %a = timbda.int 5 : i8\n", "neg[%a]");
    runPin("neg_5_i8", context, m.c_str(), Want::Int, -5);
  }

  // ---- issue #5: the comparison arms, mirrored from Syntax.v 354-357. ----
  // PGt `Z.ltb b a`, PLt `Z.ltb a b`, PGEq `Z.ltb b a || Z.eqb a b`,
  // PLEq `Z.ltb a b || Z.eqb a b`; success carries the FIRST operand.
  // A failed comparison row is PFail (the RewPrimFail guard fires).
  {
    auto m = pin("  %a = timbda.int 3 : i8\n  %b = timbda.int 2 : i8\n",
                 "gt[%a, %b]");
    runPin("gt_3_2", context, m.c_str(), Want::Int, 3);
  }
  {
    auto m = pin("  %a = timbda.int 3 : i8\n  %b = timbda.int 2 : i8\n",
                 "geq[%a, %b]");
    runPin("geq_3_2", context, m.c_str(), Want::Int, 3);
  }
  {
    auto m = pin("  %a = timbda.int 2 : i8\n  %b = timbda.int 3 : i8\n",
                 "geq[%a, %b]");
    runPin("geq_2_3_fail", context, m.c_str(), Want::Fail);
  }
  {
    auto m = pin("  %a = timbda.int 2 : i8\n  %b = timbda.int 2 : i8\n",
                 "geq[%a, %b]");
    runPin("geq_2_2_eq", context, m.c_str(), Want::Int, 2);
  }
  {
    auto m = pin("  %a = timbda.int 2 : i8\n  %b = timbda.int 3 : i8\n",
                 "leq[%a, %b]");
    runPin("leq_2_3", context, m.c_str(), Want::Int, 2);
  }
  {
    auto m = pin("  %a = timbda.int 3 : i8\n  %b = timbda.int 2 : i8\n",
                 "leq[%a, %b]");
    runPin("leq_3_2_fail", context, m.c_str(), Want::Fail);
  }
  // i64 pair too (the p533 mirror measured the flips at multiple widths).
  {
    auto m = pin("  %a = timbda.int 3 : i64\n  %b = timbda.int 2 : i64\n",
                 "geq[%a, %b]");
    runPin("geq_3_2_i64", context, m.c_str(), Want::Int, 3);
  }
  // The strict-pair flip witness exactly as p533 recorded it: at the pin,
  // geq[2,1] measured Fail and geq[1,2] measured Res (the swap); the kernel
  // answers geq[2,1] = PRes 2 and geq[1,2] = PFail.  Both directions pinned.
  {
    auto m = pin("  %a = timbda.int 2 : i8\n  %b = timbda.int 1 : i8\n",
                 "geq[%a, %b]");
    runPin("geq_2_1", context, m.c_str(), Want::Int, 2);
  }
  {
    auto m = pin("  %a = timbda.int 1 : i8\n  %b = timbda.int 2 : i8\n",
                 "geq[%a, %b]");
    runPin("geq_1_2_fail", context, m.c_str(), Want::Fail);
  }

  if (failures) {
    std::fprintf(stderr, "timbda-canonicalization-test: %d FAIL(S)\n", failures);
    return 1;
  }
  std::printf("timbda-canonicalization-test ok\n");
  return 0;
}

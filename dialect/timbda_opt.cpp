//===- timbda_opt.cpp - timbda-aware opt driver (TOOLING T-006) ----------===//
//
// The `timbda-opt` binary: acceptance item (a) of docs/TOOLING.md T-006,
// ruled into M3 lane work by PLAN decision 23 (d).  A MINIMAL timbda-aware
// driver: register the timbda dialect (plus `func`, the wrapper dialect the
// canonicalization pins use), run `--canonicalize` - the full generated
// pattern set (`populateTimbdaCanonicalization` = the 23 DRR rewriters of
// dialect/TimbdaPatterns.td) to fixpoint under the greedy driver - and print
// the module.
//
// Deliberately NOT an mlir-opt clone: no `registerAllDialects`, no
// `registerAllPasses`, no unregistered-dialect tolerance.  A timbda tool
// exposes timbda's pipeline surface (`--canonicalize` today), and IR naming
// an unregistered dialect is a hard parse error.  (Measured against the pin:
// mlir-opt's catch-all flag surface comes from `registerAllPasses()` + the
// global PassRegistry pipeline parser wired inside MlirOptMain.cpp - a
// mechanism this driver does not import; the pinned MlirOptMain.cpp routes
// pipelines through `PassPipelineCLParser`, options registered only for
// whatever the tool pushed into the registry first.)
//===----------------------------------------------------------------------===//

#include <cstdlib>
#include <memory>
#include <string>

#include "llvm/Support/CommandLine.h"
#include "llvm/Support/InitLLVM.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/raw_ostream.h"

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/DialectRegistry.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/Verifier.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Support/FileUtilities.h"
#include "mlir/Transforms/GreedyPatternRewriteDriver.h"

#include "TimbdaCanonicalization.h"
#include "TimbdaDialect.h"

using namespace mlir;

namespace {

llvm::cl::opt<std::string>
    inputFile(llvm::cl::Positional, llvm::cl::Required,
              llvm::cl::desc("<input .mlir file>"));

// Measured collision at the pin: glibc's mathcalls.h declares a global
// function named `canonicalize` - with `using namespace mlir` in scope a
// variable of that name is ambiguous.  The cl::opt variable is therefore
// `runCanonicalize`; the CLI flag stays exactly `--canonicalize`.
llvm::cl::opt<bool> runCanonicalize(
    "canonicalize",
    llvm::cl::desc("Run the timbda canonicalization: the 23 generated DRR "
                   "patterns to fixpoint (kernel prim_total verdicts)"),
    llvm::cl::init(false));

llvm::cl::opt<std::string>
    outputFile("o", llvm::cl::desc("Output file (default: stdout)"),
               llvm::cl::value_desc("filename"), llvm::cl::init(""));

} // namespace

int main(int argc, char **argv) {
  llvm::InitLLVM y(argc, argv);
  llvm::cl::ParseCommandLineOptions(
      argc, argv,
      "timbda-opt - the Timbda-0 dialect driver (docs/TOOLING.md T-006).\n"
      "Pipeline surface today: --canonicalize (the whole generated set).\n");

  DialectRegistry registry;
  registry.insert<timbda::TimbdaDialect, func::FuncDialect>();
  MLIRContext context(registry);

  // parseSourceFile parses AND verifies (a module that fails its op verifier
  // never reaches the pipeline).
  // Measured at the pin (same wall as timbda_canonicalization_test.cpp): the
  // file overload of parseSourceFile yields OwningOpRef<Operation *> - the
  // string anchor is always a ModuleOp, the typed alias is gone.
  OwningOpRef<Operation *> module = parseSourceFile(inputFile, &context);
  if (!module) {
    llvm::errs() << "timbda-opt: parse/verify failed: " << inputFile << "\n";
    return EXIT_FAILURE;
  }

  if (runCanonicalize) {
    RewritePatternSet patterns(&context);
    timbda::populateTimbdaCanonicalization(patterns);
    // The same greedy driver the canonicalizer pass runs, fed exactly timbda's
    // pattern set.  Its measured semantics include trivially-dead erasure of
    // `Pure` op chains (Timbda.td:120-123 - the wall recorded in
    // timbda_canonicalization_test.cpp's frame note): folded-away operands and
    // any chain nothing returns vanish with the fold.
    if (failed(applyPatternsGreedily(module.get(), std::move(patterns)))) {
      llvm::errs() << "timbda-opt: canonicalization failed\n";
      return EXIT_FAILURE;
    }
    // Measured at the pin: the old `verifyModule` is gone; the verifier
    // surface is `mlir::verify(Operation *)` (mlir/IR/Verifier.h).
    if (failed(verify(module.get()))) {
      llvm::errs() << "timbda-opt: post-canonicalization verification failed\n";
      return EXIT_FAILURE;
    }
  }

  if (outputFile.empty()) {
    module->print(llvm::outs());
    llvm::outs() << "\n";
    return EXIT_SUCCESS;
  }
  std::string errorMessage;
  auto out = openOutputFile(outputFile, &errorMessage);
  if (!out) {
    llvm::errs() << "timbda-opt: " << errorMessage << "\n";
    return EXIT_FAILURE;
  }
  module->print(out->os());
  out->keep();
  return EXIT_SUCCESS;
}

# Timbda-0 Verified Compiler — Master Plan

Status: plan settled; per-milestone DoDs + statuses recorded at § 5.0 (M-1/M0 closed, M1 closed,
M2 closed 2026-11-27; M3 next). Last updated: 2026-12-17 (post-M2 hotfixes, M3 phrasing rulings, first M3 lane work; decisions 21-24).
Authoritative recapitulation. Supporting decision records are also stored in Strata memory
(tags: timbda, gallina-kernel, ctrees, certirocq, boost-context, nix, bazel, hermetic-llvm,
compcert, clight, tbaa) — recall via /recall or find_solutions with tag "timbda".

## 0. First committed action: M-1 build-infra skeleton

- Commit to starting with a TINY skeleton: flake.nix + MODULE.bazel + generated pin table +
  version-consistency CI check (~300 lines total), before any C++ or Rocq code exists.
  Add bones and flesh incrementally on top of it.
- Definition of done for M-1: both graphs "hello world" green — bazel builds a trivial dialect
  target under hermetic-llvm; rocq compiles a trivial kernel stub; Haskell side builds a trivial
  golden test; consistency check passes.
- Pre-M-1 probe (half-day): clone the DCont fork (github.com/CMUAbstract/mlir-wasm-dialect),
  identify which MLIR API vintage its conversion passes assume, check against the hermetic-llvm
  0.8.x llvm-project overlay. This sets the llvm-project commit pin (watch-out #1).

## 1. Scope and principles (stipulated)

- Timbda-0 only = Core Verse semantics. Source Verse and Essential Verse out of scope.
- Goal: a working Timbda implementation in C++, aggressive about proving it is (a) really a
  Timbda-0 implementation and (b) a non-naive one (out-of-order constant-expression reduction
  provably yields straight C with no unneeded boost::context calls - the *unneededness* is a
  theorem of determinacy, and the calls that ARE needed are semantic: decision 15 materializes
  choice nodes for multi-candidate programs).
- Principle: whenever there is a "prove" vs "runtime contract" choice, PROVE, even if harder
  upfront. Consequences: determinacy analysis lives in the Gallina kernel; strategy execution is
  a Gallina evaluator (search as data/work-queues, not stack switches); boost::context as the
  provably-mapped *semantic* layer for decision 15's materialized choice nodes (M4 implements
  it; decision 2a amends the original "optimization" wording).
- Formalization calibration "up to what the papers themselves formalize":
  - Tier 1 — papers define it => our definitions (unified expr/pat/type syntax, rewrite relation,
    denotation, M laws, partial types, ill-typed => empty).
  - Tier 2 — papers state/sketch it => mechanized theorems (rule soundness, M algebra, delta-primop
    agreement, strategy adequacy incl. match-first).
  - Tier 3 — papers leave open (full confluence, general strategy invariance) => faithfully stated
    conjectures, attempted opportunistically per fragment (beta/delta subsystem, determinate
    fragments), never milestone-blocking. Nuance (see sec. 11): VC (ICFP'23) *did* prove confluence
    for well-behaved terms — by hand, Appendix C — and *explicitly leaves evaluation strategies
    unformalized* (its sec. 3.7). Mechanized confluence and mechanized strategy adequacy remain open.
- No Isabelle/HOL, no Lean: Rocq is the sole prover. Practical framing; minimal open-research emphasis.

## 2. Architecture

    timbda dialect (ODS: Timbda-0 ops+types)              dcont (WAMI fork)
            |  rewrites = generated DRR patterns            |
            +----------------+                              |
            v                v                              v
    specialization / determinacy pass          two backend legs from dcont:
    (Gallina kernel)                             native: llvm.func externs with
            |  Gallina lowering to Clight           emitted attrs (convergent etc.)
            v                                       + C via CertiRocq + boost.context shim
    CertiRocq -> Clight -> clang (CompCert optional)   wasm: WAMI lowering -> SsaWasm -> Wasm
            |                                              |
            +----------> C objects <---- thin C++ driver; extern-region boundary;
                                        Alive2 validates clang-side IR

- Gallina kernel owns: determinacy analysis, lowering, and the strategy evaluator (explicit
  work-queue scheduler over the ctrees model — search realized as data, not stack switches).
- boost::context is the provably-mapped **semantic** runtime layer for materialized choice nodes
  (decision 15): programs whose candidate sets genuinely offer two or more candidates - the
  corpus's 7 candidate-bag cases among them - need re-enterable control to arbitrate them, so a
  native runtime without stack switching is not a complete implementation of their semantics. It
  enters only via a T12-style theorem, never as a bare runtime contract; determinate programs
  compile with zero context calls, by theorem. Performance/streaming/reactive use sits on the
  same layer, secondary. WASM equivalent = WebAssembly stack-switching (WASI 0.3 async ABI /
  WAMI pipeline).
- DCont = control-flow dialect from WAMI (Kang/Desai/Jia/Lucia, arXiv:2506.16048,
  github.com/CMUAbstract/mlir-wasm-dialect): shift/reset-style ops lowering to SsaWasm/Wasm via
  the Wasm stack-switching proposal. Not upstream yet; pinned managed fork (see sec. 6).
  Upstreaming in progress (llvm/llvm-project PR #149233, WasmSSA); fork retires when a
  DCont-equivalent lands in-tree.

### TableGen single source of truth (dialect/Timbda.td)

- Ops: timbda.bind, .or, .fail, .return, .get, .put, .select, .match (region-based),
  .typeof (partial; verifier rejection = denotation empty).
- TimbdaRule records: one per paper rewrite rule (lhs dag, rhs dag, side conditions,
  class in {eval, match, delta, unify}, semName).
- ContextExtern records: symbol name, C++ decl, wasm shape, LLVM function-attribute dict,
  VeriFFI spec name (generated into the `Ffi.v` carrier; monitors CI-lane only — § 4 boundary
  policy); fixed annotation string "timbda.context_switch".
- Each record generates FIVE artifacts:
  1. MLIR dialect C++ + DRR rewriter (stock mlir-tblgen backends);
  2. Rocq: AST ctor, Rew relation ctor, per-rule soundness-lemma skeleton (new TableGen backend
     -gen-rocq-ast / -gen-rocq-rules / -gen-rocq-checker / -gen-externs);
  3. pdll lit-test skeleton;
  4. Gallina checker/evaluator hook;
  5. extern declarations on BOTH sides: llvm.func with attributes AND C++ shim header decl with
     __attribute__((annotate("timbda.context_switch"))) __attribute__((nocf_check)).
     Annotations are emitted from MLIR/TableGen, never handwritten.
- Optional generated bridge: Haskell rules for the augustss verse-semantics REPL (differential oracle).
- Annotation mechanism (confirmed): clang __attribute__((annotate)) -> @llvm.global.annotations
  -> Annotation2Metadata -> !annotation metadata; MLIR has llvm.intr.annotation + attribute-based
  metadata. LLVM "convergent" function attribute is LangRef's documented encoding for
  setjmp/longjmp-like re-enterable control — the correct marker for boost.context bindings.
  Attribute dict for context externs: convergent, nobuiltin, nocf_check, deliberately NO willreturn.

### Repo layout

    timbda/
    |- dialect/          Timbda.td; DCont/ (pinned fork subtree + patches/); conversion passes;
    |                    tblgen-rocq/ backend
    |- coq/              the Gallina kernel
    |  |- Syntax.v       inductive Expr/Pat/Ty (generated + hand-glued)
    |  |- Semantics.v    denote : Expr -> nat -> ctree void1 B2 SResult  (ctrees; the events
    |  |                 Get/Put/Primop signature arrives with the M2/M3 block-slot layer)
    |  |- Denotation.v   candidate model = ctrees br2 branching; RewSound_* + the br2 algebra,
    |  |                 stated up to weak bisim (carrier decision: sec. 5 + DESIGN-NOTES § 7)
    |  |- Rewriting.v    Inductive Rew (one ctor per TimbdaRule record)
    |  |- Checks.v       determinacy checker + CompCert-style certified validator
    |  |- Eval.v         head-redex table + fuel-bounded norm (Gallina corner of the differential
    |  |                 triangle); the fair work-queue scheduler is the M2/M3 step
    |  |- Lower.v        determinate fragments -> Clight; general -> CPS calls back into Eval
    |  |- Ffi.v          extern specs: T12 proof carrier + CI monitor lane
    |  |- Compile.v      CertiRocq wiring; optional CompCert composition
    |- driver/           thin MLIR pass adapters (C++); M4 boost.context shim (generated)
    |- tests/            lit/ (pdll), coq-golden/, differential/ (shared generated corpus)
    |- wasm/             timbda -> DCont -> SsaWasm -> Wasm emission (WAMI pipeline)

## 3. Theorem targets

1. T1 Rule soundness (generated, one per TimbdaRule): Rew_r e e' -> Wbisim (sem e) (sem e')
   in the ctrees model. Licenses every DRR rewrite in MLIR.
2. T2 M-algebra: or commutative/idempotent/associative - scoped by decision 15 to contexts
   where no `all`/`for`/`if`/`one` observes the choice - fail as zero, monad laws
   (CTrees equational theory), mirroring the paper's candidate-set claims.
   2026-11-27 evidence note (issue #1 follow-up; probe docs/probes/p532/): the paper's M(·) carries
   BOTH choices - ordered ⧳m and unordered ⊍m (Fig. 22; unit laws only) - and SCHOICE (Fig. 26 line 1073)
   pins the source bar to the ORDERED one; the bag reading is the Fig. 19/24 "no choice" fragment's, i.e.
   Timbda-0 proper's.  decision 15's scoping stands, now anchored on the paper's own two-operator
   structure; the ordered-side obligations are M3's (see the M3 DoD below and RULES-AUDIT § 4's follow-up).
3. T3 delta-primop agreement: for each primop, Gallina primop_eval agrees with int63/Clight
   evaluation of the constant the delta-rule produces. The hinge of "straight C code" fidelity.
   One obligation is already open and unclosed, and it is recorded rather than assumed: integer
   division.  The kernel floors (`Z.div`, `(-7)/2 = -4`) and agrees there with the pinned Haskell
   oracle (`Red.hs:1346-1347`: `j /= 0` then `i \`div\` j`; `Core/Expr.hs:623`/`645-647` make
   "divisor nonzero" a *precondition* even though `primOpCanFail Div = False`), but the C++ side's
   rounding was never verified - no C++ runtime source (`Value.h`) exists in this repo, its bazel
   externals, or on this host - so the C++ lowering is a T3 obligation to be discharged against real
   upstream source, not a measured fact (`docs/VERSE-RULES.md` § 3 DEV-5, tools/corpus/README.md § 6).
4. T4 Determinacy soundness: det_check e = true -> exists v s', sem e = ret (v, s')
   (single candidate, total, no control effects). Checker lives in Gallina (decision), so no
   MLIR-side pass is trusted; CompCert-style certified validator on the MLIR side.
5. T5 Out-of-order lemma: for independent fragments, Wbisim (sem (seq e1 e2)) (sem (seq e2 e1))
   and fold/reassociate laws under det_check hypotheses; divergence handled by weak bisimulation.
   Machine-checked version of "constant expressions, even out-of-order".
   Measured 2026-11-24 (docs/DESIGN-NOTES.md § 13.4/§ 13.6): the naive reading is false in this
   kernel — the `Seq` arm discards the prefix value — so the delivered truth is
   `T5_swap_discarded` (swap at a discarded prefix position) + `T5_swap_assoc` (fold/reassociate)
   + `T5_swap_equal_values` (top swap under a shared value witness), with `T5_top_swap_needs_value`
   refuting the naive claim.
6. T6 Straight-line specialization: lower_det e = c -> Wbisim (sem e) (ClightSem c) against
   CompCert's Clight semantics (library dep — see sec. 4).  CertiRocq-cone rule
   (docs/DESIGN-NOTES.md § 13.5, measured 2026-11-24): the Gallina fed to CertiRocq is
   structurally recursive or fuel-indexed `Fixpoint` only - `lower_det` is written as a
   fuel-bounded function, which is exactly the shape CertiRocq lowers to plain `while` loops;
   no `CoFixpoint`, no ctrees cofix constructions (`bind`/`subst`, Denotation.v:77) enter the
   compiled cone.  Measured 2026-11-25: the landed T7 `lower` (docs/DESIGN-NOTES.md § 13.8) is
   the other legal shape — structurally recursive, fuel-free — and the two shapes meet on the
   straight-line fragment `app_node_ok` pins.  For checked terms the emitted fuel guard is provably never-false
   (`T4_sem` runs at every `e_fuel e + k`), so the while loop is the unbounded idealization
   over precisely the accepted fragment.  *Formulation settled 2026-11-25 (decision 10, probes
   p519):* T6 is the statement-level realization - `Clight1.exec_stmt` derivability of
   `clight_of (lower e)` from the empty context, observed at tempvar `lower_res` and composed
   with `T4_sem`'s value witness, under a computable `range_ok` 64-bit guard; the whole-program
   reading defers to the golden-test design (docs/DESIGN-NOTES.md § 13.14).
   *Increment B landed 2026-11-25 (probe p524):* `Realize.v`'s `T6_exec_ws`/`T6_exec` prove the
   statement-level part outright - every tree with `ws_expr d e = det_struct e = range_ok e = true`
   executes from `ge0`/`Clight.empty_env`/`Mem.empty`, and the final `lower_res` pin is
   characterized by the monadic fold `lower_final` (decision 11).  *Increment C landed
   2026-11-26 (probe p528, decision 12):* the Int64-to-kernel-Z bridges (repr-level arith,
   signed-level cmp, the `int64_eq_signed` route) and the three-way correspondence composition
   (`T6_T4_match_add` / `T6_T4_match_PGt` / `T6_T4_match_PDiv`: the exact corner denotation at
   fuel 6 glued to `T6_exec_ws`'s exec-and-pin witness), with the div semantics fork closed by a
   floor constant fold in `Lower.prim_expr`'s PDiv arm - the kernel floors, CompCert truncates,
   and the fold makes the lowering emit the floor (docs/DESIGN-NOTES.md § 13.15).
7. T7 No-context-call theorem: det_check e = true -> no_switch (lower e) — structural induction
   on the Gallina lowering function. The anti-naivety guarantee verbatim.
   Landed 2026-11-25 (docs/DESIGN-NOTES.md § 13.8): `no_switch` is `no_switch_l` over
   `coq/Lower.v`'s fuel-free structural `lower`; `T7_no_switch` proved through the
   depth-general `ws_expr` form, `Print Assumptions T7_no_switch` printing `Closed under the
   global context` in the build (coq/tests/LowerTest.v), so Flocq's pair (§ 13.7) stays on
   the T6 side only.
8. T8 Evaluator adequacy: candidate_set (eval_run e) = candidate_set (sem e), where the candidate
   model is ctrees `br2` branching and `=` is weak bisimilarity — i.e. Wbisim (denote (Eval.norm
   fuel e) f') (denote e f) under the uniform-fuel accounting of coq/Denotation.v.  The Gallina
   scheduler is strategy-complete (fair for select), incl. match-first as special case.
9. T9 End-to-end refinement: composition T6/T8 x CertiRocq (x optional CompCert): extracted C
   refines the Timbda-0 denotation; kernel ships as certified C linked into the thin C++ driver.
10. T10 Type discipline: MLIR verifier rejection <-> Rocq typing judgment;
    ill_typed e -> sem e = empty. Partial-type story mechanical on both sides.
11. T11 (Tier-3, opportunistic): beta/delta-subsystem confluence, determinate-fragment diamond.
    Faithfully stated conjectures; strengthens T5/T7 if proved; nothing gates on them.
12. T12 (M4, later): boost.context extern family implements its VeriFFI specification; generated
    dcont -> extern lowering is a refinement of shift/reset semantics in the model. By decision 15
    the family is the arbiter of the materialized choice nodes: for indeterminate programs it is a
    semantic obligation, not optional performance. The C++ path — fast path for determinacy-fused
    fragments, semantic arbiter for choice nodes — enters only as a theorem, never a contract.
    The proof is static; shipping carries no
    monitors (§ 4 boundary policy) — monitors police the CI build of the extern region.

## 4. Verification ledger (TCB)

- Proven span: Timbda-0 semantics -> Gallina kernel (rewrites, determinacy, lowering, evaluator)
  -> Clight. CertiRocq's Gallina->Clight proof is the last machine-checked link.
- Compiled-cone rule (measured 2026-11-24, docs/DESIGN-NOTES.md § 13.5): everything the CertiRocq
  leg compiles is structurally-recursive or fuel-indexed Gallina (the extraction cone today -
  tools/extract/extract.v's four `Eval.v` names - already is); coinduction and ctrees' cofix
  machinery live in the spec/proof side only and are erased before extraction.  CoFixpoint closures
  are not lowered; unbounded iteration is expressed as fuel-indexed loops.
- Trusted-but-observed span: Clight -> clang -> machine. Deliberate choice: Clight is valid C
  compiled routinely by gcc/clang (CertiRocq docs recommend gcc; CompCert listed as the optional
  alternative). Clight expressions are pure (calls only as statements, fixed order) and Clight is
  UB-free by construction, so clang's UB-driven transforms have nothing to grab onto.
  "Observed" = Alive2/alivecc-class IR-level translation validation over clang's pipeline +
  binary-level differential testing + hardening flags below.
- CompCert = nice-to-have (decision): stays as a BUILD-TIME LIBRARY dependency regardless
  (Clight definitions + PrintClight are CompCert code; nixpkgs builds it with -clightgen).
  That dep is in the toolchain since 2026-11-25: `.packages.x86_64-linux.timbda-compcert` =
  `pkgs.coqPackages_9_1.compcert` 3.17, in the flake's `rocqDeps`.  Measured trap: the
  top-level `pkgs.compcert` attribute is the `coqPackages_9_0` build of the same 3.17 -
  prover-9.0-locked .vo files, unusable on this 9.1.1 stack (docs/DESIGN-NOTES.md § 13.7).
  The nixpkgs import gates `compcert` alone through a scoped `allowUnfreePredicate`; the
  consumption is Coq-library only (Clight syntax+semantics, Smallstep, export.Clightdefs -
  nothing in coq/ imports them yet).  Invoking ccomp as a compiler remains an optional,
  license-gated CI lane (INRIA non-commercial license).
- Boundary hazard: TBAA/strict aliasing at Clight->clang (generated C + CertiRocq runtime: val
  tagging, gc_stack, boxed/unboxed floats, pointer punning — CompCert's memory model has no TBAA,
  clang's does). Mitigation: "Clight-boundary hardening" copts group (-fno-strict-aliasing first;
  review -fno-strict-prototypes etc. against emitted shapes) applied BY RULE in Bazel to the TU
  group: generated code + CertiRocq runtime + VeriFFI glue (CI-build TUs only — the shipped group
  carries no VeriFFI runtime, § 4 boundary policy). Order-sensitivity lives only at the extern
  region — governed by T12-class contracts (§ 4 boundary policy: the extern region carries no
  shipped monitors).
- Extern-monitor boundary policy (decision, 2026-11-21). VeriFFI's runtime monitors are not
  shipped. The distinction that decides it: VeriFFI's *specs* are load-bearing — they give externs
  denotations in the same universe as the kernel model, and they are the thing a T12-class proof
  proves *implementation* of; VeriFFI's *monitors* are enforcement, and enforcement is needed only
  where no proof reaches — hand-written C++. In this design the extern region is closed by
  construction: shims are generated (TableGen emits both sides' declarations and annotations), the
  only non-generated code in the region is pinned library code (`boost.context`, a pinned rev), and
  `Ffi.v` carries the specs. Coverage for the residual: the static layer (spec + T12-class proof +
  attribute machinery: `convergent`, `nobuiltin`, `nocf_check`, annotation chain), pinning, and CI
  empiricism — a monitor-enabled VeriFFI build of the extern region runs in the CI lane over the
  shared generated corpus. Shipping monitors fail the project's own runtime-cost bar on three
  counts: they police the only region where the proofs already reach (M4's context-switch family —
  the region T12's proof reaches, semantic for choice nodes per decision 15); they are the
  state-tracking class of monitor, not cheap argument checks; and they
  tax the very extern family whose "provably-mapped, never a bare contract" rule they sit under. The
  reversibility asymmetry decides the rest: re-enabling shipping monitors is one generated flag
  away if a named threat model ever appears (externs outside the pinned+generated+proven set);
  shipping them "just in case" is permanent cost with no named threat. The weighed-and-declined
  counter-case (third-party C misbehaving in the field): at a pinned rev that case is inside the
  T12 obligation's scope — a `boost.context` bug is a library-correctness failure upstream of this
  ledger's scope, and no named threat at this boundary justifies the cost. Shipping extern
  overhead: zero. CertiRocq's own runtime (gc_stack.o, link glue, malloc/free calls) remains the
  certified-baseline cost and is not part of this removal — the certified baseline is deliberately
  the naive-but-proved leg; the non-naive leg (T5/T7/T9) is where overhead must survive this bar.
- Differential triangle (always on): Gallina-extracted evaluator <-> MLIR canonicalizer <->
  augustss Haskell REPL tester, on shared generated corpus. A monitor-enabled VeriFFI build runs
  over the same corpus in CI: the extern boundary is checked by spec + proof + monitor +
  differential — the monitor living in CI, not in the shipped binary.

## 5. Milestones

### 5.0 Completion discipline (decision 9, 2026-11-25)

A milestone is DONE-DONE only when every item of its recorded Definition of Done has landed on
`main`, gate-attested, with no residue parked inside a later milestone's work; the next
milestone's work begins only after that declaration. An audit confirming that hand-built pieces
agree is not completion - completion is the pieces themselves. When execution lands a later
milestone's item before an earlier milestone closed, the deviation is recorded here with cause
and debt, not absorbed. Only M-1 ever had a written DoD (sec. 0); that gap caused the drift
recorded under M1 below. Decision 9 closes the gap: every milestone carries its DoD in this
section, written before its first commit lands against it.

Per-milestone DoD and status (this section is the source of record; the gate lanes carry the
attestations):

- **M-1 - CLOSED.** DoD as stipulated in sec. 0 (both graphs hello-world green + pin-table
  consistency). Standing witnesses: `checks.version-consistency`, `checks.golden-test` (still
  the trivial ghc test by design - M2's real golden test is an M2 item, not an M-1 residue),
  the bazel dialect seed.

- **M0 - CLOSED.** DoD (from the M0 line plus decision 6): Syntax/Semantics/Rewriting kernel;
  T1 at the core-rule scope (met: 15 named ctors + PrimSchema at both used arities,
  docs/RULES-AUDIT.md); T2 br2 algebra; extracted evaluator; differential harness as a BUILD
  GATE - the augustss `tester` corner was explicitly re-baselined to M3 (recorded amendment,
  not residue). Standing witnesses: `checks.corpus-differential` (64 cases / 7 candidate bags)
  and the kernel audit (zero `Admitted`, sole axiom `eq_rect_eq`).

- **M1 - CLOSED 2026-11-25.**  Closure condition (decision 9): every written DoD
  item of this block is DONE-DONE gate-attested on `main`; at closure the default
  eight-lane chain ran fully green with zero watchdog kills.  Landed: `Timbda.td`
  ODS + 72 `TimbdaRuleRecord` rows; DRR
  rewriters (`TimbdaPatterns.td` -> tblgen `.inc` -> `populateWithGenerated`); and the three
  verification lanes of decision 9 (all green 2026-11-25, now in the gate chain's default set):
  - *rules-audit lane*: `checks.rules-audit` runs `tools/rules-audit.py` in the gate - the
    coverage audit (35 ctor rows: coq ctor = audit tag = record = DRR pattern; 72/35/37/3 row
    arithmetic; 23-pattern DRR bijection; zero `Admitted`) is gate evidence, not a local ritual.
  - *bazel attestation lane*: `tools/build/bazel-lane.sh` runs the dialect graph
    (tblgen gen + canonicalization TU + dialect ops lib + `timbda_dialect_test`) under
    bazelisk + the MODULE.bazel-pinned hermetic-llvm (measured: the LLVM/MLIR 23.1.2 closure is
    fully cached on this host - dialect test PASSED with 2141 action-cache hits), and
    `checks.bazel-native-tests` consumes only the recorded status - refusing unless it carries
    rc=0, a PASSED dialect-test summary, the pinned bazel version, and a `sha256sum -c`-verified
    source-hash block matching the exact dialect/pin inputs nix evaluates. Stale prebuilt
    evidence fails the gate; the negative path was exercised before the first green run.
    Since 2026-11-25 the lane's bazel run also materializes the generated
    `TimbdaCanonicalization.cpp.inc` into `tools/build/bazel-evidence/`,
    sha256-bound by the same block - bazel-out symlinks do not survive the nix
    tree copy (measured), and that committed text is what `checks.rules-audit`
    and `checks.dialect-lit-tests` consume as the dialect-side evidence.
  - *lit lane*: `checks.dialect-lit-tests` (item 2's landing, DESIGN-NOTES sec.
    13.13) runs lit 18.1.8 + FileCheck over `tests/lit` against that evidence:
    23 generated pdll skeletons + the populate-shape test = 24 passes, the
    canonicalize skeleton registered UNSUPPORTED until a timbda-aware opt
    binary exists (M2), and the skeletons themselves byte-diffed against
    regeneration.
  Remaining, per decision 9's rulings:
  1. `dialect/tblgen-rocq/` backend per sec. 2 - `-gen-rocq-ast`, `-gen-rocq-rules`,
     `-gen-rocq-checker` generating into `coq/` for the rule-record family; hand-glued `Rew` /
     AST artifacts retire as generated files land. `-gen-rocq-externs` ships with the
     ContextExtern family at M4 (recorded binding). The rules-audit lane extends to assert
     generated-file provenance once this lands. **Rules half landed 2026-11-25**
     (DESIGN-NOTES sec. 13.11): `-gen-rocq-rules` emits the generated `Rew` surface -
     ctor coq* fields + emission groups transcribed into `TimbdaRules.td` by
     `tools/rules-coqctor.py`, `coq/RewRules.v` regenerated inside the dune unit, the
     hand-glued ctor block retired from `Rewriting.v`, `checks.tblgen-rocq-golden`
     byte-diffs regeneration (it also closes item 2's golden half early), and rules-audit
     sec. 1b asserts record-field provenance (35/35) plus the group partition.
     **AST + registry halves landed 2026-11-25** (DESIGN-NOTES sec. 13.12):
     `-gen-rocq-ast` emits `coq/RuleAst.v` - the eval-side `RuleID` from the ctor rows'
     distinct `kernelTag` fields in `TimbdaRuleAstOrder` group order, `selected_rows`
     derived from the records' `selected`/`rank` fields - retiring the hand-glued
     block from `Eval.v`, which now `Require`s the generated file; `-gen-rocq-checker`
     emits `coq/CheckerManifest.v`, a soundness REGISTRY (per-row `RewSound_*` lemma
     inventory as Coq data - deliberately not statements, measured against the
     discharged lemmas: statement text is proof-side design). The golden lane
     regenerates all three files, rules-audit sec. 1c asserts their provenance, and
     the kernel witnesses + `EXPECTED_VO` gained `RuleAst`/`CheckerManifest`.
     Item 1 is now closed for the rule-record family; the only registered mode left
     refusing is `-gen-rocq-externs`, bound to M4 above.
     Toolchain resolved 2026-11-25
     (DESIGN-NOTES sec. 13.10, probes p512/p513): the generator is the Nix-side half of sec. 6,
     built against the new `[formal.mlir_gen]` pin (nixpkgs llvmPackages_23 = 23.1.0, classic
     llvm TableGen API - parsed the real Timbda.td, 72 defs / 26 selected); binary prebuilts are
     not consumable by sandboxed checks, so generated *text* is the only cross-graph interface;
     generated files enter `coq/` outside the dune unit until their proofs make them
     kernel-compatible.
  2. pdll lit-test skeletons + flake checks `dialect-lit-tests` and `tblgen-rocq-golden`.
     **Landed 2026-11-25** (DESIGN-NOTES sec. 13.13): `-gen-pdll-tests` emits one
     FileCheck skeleton per DRR ctor row into `tests/lit/pdll/` (asserting exactly
     what the record derives of the rewriter text: struct name, root op
     `"timbda."+ops[0]`, populate entry - measured before choosing: the
     `100 - rank` benefit invariant holds 21/23, so benefit is not asserted);
     `checks.dialect-lit-tests` regenerates them twice, byte-diffs against the
     committed files, and runs lit 18.1.8 + FileCheck (the `[formal.mlir_gen]`
     pin) over `tests/lit` - 24 passes, 1 registered-UNSUPPORTED canonicalize
     skeleton (M2-bound, honest skip). The bazel lane now materializes
     `tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc` as sha256-bound
     committed text - bazel-out symlinks are invisible to nix-side checks, which
     had been silently SKIPping the audit's populate check in every gate run.
  Recorded deviation: T4 (2026-11-23), T5 (2026-11-24), the CompCert toolchain (2026-11-25) and
  T7 (2026-11-25) all landed while M1 stayed open - cause: no written DoD beyond M-1's, and
  M2's kernel path has no hard dependency on M1 artifacts. The debt was paid by ordering, not
  argument: T6, the CertiRocq wiring, and the real golden test start only after M1 items 1-2
  landed and M1 was declared closed here.
  Bound elsewhere (recorded so nothing floats): ContextExtern dual-side declarations +
  annotation chain (sec. 2 artifact 5) -> M4; vendored DCont fork subtree (sec. 6) -> M4/M5
  when the conversion passes start.

- **M2 - OPEN at lift; CLOSED 2026-11-27** (M1-closure pause LIFTED 2026-11-25, decision 9's
  ordering obligation met; the full close-out record is below at the end of this status block).
  Landed: T4 both legs +
  `T4_value_unique`, T5 for the accepted fragment, T7, the m2-det gate corpus (29/7), CompCert
  toolchain. Outstanding, in forced order: T6 (design obligations settled 2026-11-25 by probes
  p519 - decision 10, docs/DESIGN-NOTES.md § 13.14; the proof landed 2026-11-26, decisions 12
  and 13), then CertiRocq->C wiring (`Compile.v` - shape ruled by decision 14: a fold-specialized
  hylomorphism, probe docs/probes/p529/; carrier ruled by decision 15: scoped commutativity,
  materialized choice nodes; full strategy: docs/COMPILE-STRATEGY.md), then the real golden test.

- **M3 / M4 / M5 - NOT STARTED.** Per decision 9 each gets its DoD written into this section
  before its first commit lands. Inherited bindings: M3 carries the augustss third corner
  (decision 6); M4 carries the ContextExtern family, `-gen-rocq-externs`, and the DCont fork
  subtree; M5 carries the WAMI pipeline and wasmtime pins.

- M-1 (first action): build-infra skeleton, per sec. 0 + sec. 6.
- M0: semantics spike. Syntax.v, Semantics.v, Rewriting.v; T1 for ~12 core rules, T2; extracted
  evaluator + T8 draft; differential harness vs augustss REPL. Transcribe rules from the SPJ
  "Supporting Figures" paper (done: Figs. 6-18, lines 319-671, transcribed in docs/VERSE-RULES.md;
  the rewrite-rule pages 9-12 — unification, primops/delta, beta, iteration/choice — fed the
  M0 gate: 15 discharged T1 ctors + the br2 algebra, per-rule status in docs/RULES-AUDIT.md):
  cs.uoregon.edu/research/summerschool/summer26/_lectures/SPJ_Verse-figures.pdf.
  Timbda-0's ZF-flavored denotation ported predicatively in Rocq: the candidate-set model is the
  ctrees `br2` branching read up to weak bisimilarity — the free commutative-idempotent-monad
  reading of the paper's "or", all inside `Type` with no Set/Type jump.  The "stdpp gsets"
  formulation was probed and dropped on 2026-11-18: `gset` needs `Countable`/`EqDecision` for the
  kernel's own mutual Val/Expr (instance search fails out of the box) and drags Stdlib `Bool`,
  which clashes with the ctrees notation table.  Evidence: docs/DESIGN-NOTES.md § 7.
  The differential half of M0 is a build gate, not a plan (measured 2026-11-19): one spec file
  `tests/corpus/m0.texpr` — 64 cases, every expectation derived by hand from docs/VERSE-RULES.md
  *before* looking at what the evaluator produces, 7 of them also asserting a candidate bag — is read
  independently by two corners.  `tools/corpus/corpus.py` emits 135 Coq `reflexivity` assertions about
  Gallina `Eval.norm` / `head_redex` / `cand_bag` (one `head` and one `norm` per case plus one per
  candidate-bag claim, 421 lines of generated `.v`, all discharged by `rocq`); `tools/corpus/driver.ml`
  parses the same file a second time with its own reader and runs the OCaml that `Extraction` produced
  from those same Gallina functions (`tools/extract/extract.v` → 1465 lines, `Print Assumptions` =
  closed under the global context for all four extracted names).  `checks.corpus-differential`
  cross-checks them: both corners must accept every case, both must report the same case *and*
  candidate-bag counts, and anti-vacuity guards (non-empty corpus, non-trivial generated corner,
  non-truncated extraction, and each corner asserting its own recorded exit codes) keep a green build
  from meaning "nothing ran".  It paid for itself on the first run: `dotdot[1,3]` materialised as
  `⟨1,2⟩` because `Syntax.v`'s `seq_z` guarded on `Z.ltb`, while paper line 459 and the pinned oracle
  (`Red.hs:1384`, `i <- [l..h]`) are inclusive — the guard is now `Z.leb`, pinned by three
  `KernelTest.v` examples.  M0's closing step selected the Fig. 8 rows (`R_Subst`, `R_PromoteL`,
  `R_PromoteR` via `Eval.v`'s `body_walk`; `Gc1` deliberately not selected), which is what makes the
  decision-3 divergence reachable instead of latent (docs/RULES-AUDIT.md § 3 C1, docs/DESIGN-NOTES.md
  § 9).  All harness scaffolding stays in `tools/` + `tests/`, so the kernel gate (zero `Admitted`,
  exactly one axiom) is untouched by it.  Details: tools/corpus/README.md, docs/DESIGN-NOTES.md § 8.
  Build memory is a build-infrastructure fact, not an aside: `coq/dune-workspace` pins `(jobs 1)`
  (measured rationale, 2026-11-26: docs/DESIGN-NOTES.md § 4.2) and
  `tools/build/coq-build.sh` runs the build inside a verified cgroup envelope with an artifact check
  (docs/DESIGN-NOTES.md § 4.2).
- M1: dialect + generator. Timbda.td, DRR rewriters, tblgen-rocq backend, pdll tests, paper-rule
  coverage audit (every paper rule => a record + an MLIR pattern + a Rocq ctor — the audit IS the
  completeness claim).  *Open as of 2026-11-25: DoD, landed/remaining items, and the deviation
  record are at § 5.0; decision 9 orders its closure before further M2 work.*
- M2: the non-naive leg. Checks.v (T4), T5, Lower.v for determinate fragments (T6, T7),
  CertiRocq->C; golden test: out-of-order constant-expression programs compile to straight-line C
  with zero switch sites, proved.  *Status 2026-11-22:* M2's gate corpus `tests/corpus/m2-det.texpr`
  (29 claims, hand-derived 2026-11-21 per decision 6, wired to `checks.corpus-m2-differential`) has
  been executed through both corners: green at 29 cases / 7 candidate bags, with the m0 pair
  re-attested unchanged (64 / 7).  27 of the 29 claims held exactly as derived; the two that failed
  were Group D block-collapse claims, wrong on the claim side, and are amended from the rule text
  rather than from engine output (docs/DESIGN-NOTES.md § 11, tests/corpus/README.md § 8).  What the
  run fixed for the machinery ahead: T4's sem-side and eval-side legs are separately pinned (the
  evaluator's shape for a slot-independent closed block is a *partial* one), and T5's witnesses are
  the amended mirrored partial-shape pair.  *Status 2026-11-23:* both T4 legs are discharged -
  `T4_sem` in `coq/Checks.v` (`det_check e = true -> exists v, denote e (e_fuel e + k) ≈ sret (SOk v)`,
  the kernel's own `equ` witness transported to `≈`) and `T4_eval` in `coq/ChecksEval.v` (`det_check e
  = true -> cand_bag (norm fuel e) = norm fuel e :: nil`, assembled from `head_redex_det` /
  `norm_det` / `cand_bag_single`; the two modules are one theory, split for a measured build-cost
  reason - docs/DESIGN-NOTES.md § 12.1) - and `coq/tests/ChecksTest.v` mirrors all 29 corpus verdicts at the Gallina level
  (17 accept / 12 reject, the corpus's own tally, written from decision 8 and untouched by what the
  checker returned) together with the nine `norm` pins and all seven candidate bags, the five accepted
  ones proved *through* `T4_eval`.  `Print Assumptions T4_eval` is `Closed under the global context`;
  `T4_sem` inherits the single `eq_rect_eq` the ctrees machinery contributes (docs/DESIGN-NOTES.md § 12).
  The recorded M1-side build TODO (docs/DESIGN-NOTES.md § 4.3) is closed in the same step:
  `Denotation.v`'s `t1_norm`/`t1_fold` retactored to a root-peeling `rewrite` loop over a kernel-`sret`
  bridge lemma, cold compile 708 s / 11.2 GiB down to 181 s / 1.9 GiB, statements and axiom audit
  untouched (docs/DESIGN-NOTES.md § 12.2).
  *Status 2026-11-24:* M2's stability corollary `T4_value_unique` (`coq/Checks.v`, after `T4_sem`)
  pins what the fuel index does and does not buy: at a fixed fuel an accepted term has at most one
  value - with `T4_sem`'s existence, exactly one - while the cross-fuel statement needs the recorded
  `denE_total_pairwise` strengthening, not a setoid chain.  The T5 draft ran the same day and
  measured (docs/DESIGN-NOTES.md § 13.4): the naive out-of-order claim is refuted in the kernel
  (`T5_top_swap_needs_value` - the `Seq` arm discards the prefix's value, Semantics.v:218; the
  corpus had already pinned differing final components 9/6 in the amended Group D pair); the true
  lemma is the swap at a DISCARDED prefix position (`T5_swap_discarded`, proved at `≈` for checked
  terms; corpus witness `oo_swap_prefix_sem` discharges `e_oo_left` vs `e_oo_swap` through the
  theorem), a top-position swap needs a shared value witness (`T5_swap_equal_values`), and the
  fold/reassociate half waits for `denE_total_pairwise` - whose first consumer it now is.  No
  coinduction was needed for any of it; § 13.3 keeps the coinduction route (`coinduction S CIH`,
  up-to-bind `bind_chain_gen`) as machinery for the deferred claims - Iter-era M3 - not for T5.
  *Same-day follow-up:* the recorded `denE_total_pairwise` strengthening landed — totality at two
  budgets in one induction (`coq/Checks.v`, after `denE_total`; five of the ten arms close because
  the peeled prim/tuple/literal trees are fuel-free, only Seq and Block recurse) — and with it T5's
  fold/reassociate half (`T5_swap_assoc`, corpus witness `oo_assoc_sem` discharging Group D's own
  assoc pair; docs/DESIGN-NOTES.md § 13.6).  T5 is now fully discharged for the accepted fragment.
  What M2 still owes: T6 and the golden test.  T7 landed 2026-11-25: `coq/Lower.v`'s
  fuel-free structural `lower`/`no_switch_l` and `T7_no_switch`, build-audited by
  `coq/tests/LowerTest.v` (docs/DESIGN-NOTES.md § 13.8).  Its toolchain prep landed
  2026-11-25: CompCert 3.17 in `rocqDeps` (docs/DESIGN-NOTES.md
  § 13.7), consumption probed against the installed tree, and the T6-side surfaces measured
  - `Smallstep.forward_simulation` axiom-free, Clight's own semantics cone carrying Flocq's
  two `ClassicalDedekindReals` axioms.  The audit decision has half-resolved: T7 touches only
  Clight *syntax*, which is axiom-closed, so the kernel Print-Assumptions audit (hard-pinned
  to `eq_rect_eq` alone) survived the increment untouched; T6's statement will meet the
  semantics cone and must decide those two axioms explicitly - allowlist, separate audit
  scope, or a float-avoiding formulation for int-only fragments - BEFORE the first proof
  line, not discovered mid-proof.  *Resolved 2026-11-25 (decision 10, probes p519): separate
  audit scope, pinned - see decision 10a and docs/DESIGN-NOTES.md § 13.14.  T6 increment A
  landed the same day: `coq/Realize.v` (ge0/le0, clight_of, the `range_ok` guard, per-node
  realization lemmas, the add[2,3] / gt[3,2] / Ret corners) with the cone sweep wired into the
  `timbda-kernel` buildPhase (`rocq check -silent -o Timbda.Realize`, thirteen-axiom context
  pinned verbatim).  *Increment B landed the same day (probe p524):* `T6_exec_ws` - the full
  statement-level induction over the checked fragment, with the monadic `lower_final`
  value-characterization and the `prim_guard_ok`/`prim_guard_ok_canon` transfer of the kernel's
  div guards to CompCert's (decision 11) - plus `T6_exec` at `le0`.  *Increment C landed
  2026-11-26 (probe p528, decision 12):* the div semantics fork measured and closed at
  lowering time (kernel `Z.div` floors, CompCert `Int64.divs` truncates, the dialect `divZ`
  ladder mirrored and pinned to the floor), the Int64-to-kernel-Z bridges, and the
  `T4_sem`-side composition (`T6_T4_match_add`/`T6_T4_match_PGt`/`T6_T4_match_PDiv`), whose
  corner-denotation half first landed mis-stated as Leibniz equalities and is re-pinned at ctrees'
  structural equality `≅` (decision 12f, DESIGN-NOTES § 13.16);
  what remains of M2 is the CertiRocq->C wiring and the golden test.*
  *Increment D1 landed 2026-11-26 (COMPILE-STRATEGY § 8's sequence, corner 1):
  `coq/Compile.v` — an `iterF` fuel fold over `ctree void1 B2` with `h` the empty match
  and `g` the documented trap (decision 15: an uncertified choice has no defined emitted
  C; the `chint` field is the D4 scheduler-hint seam), the terminal write appended AFTER
  the fold at the landed `Sset lower_res (vconst v)` spelling, the budget law as
  first-class lemmas about THIS algebra (`fold_bridge` pins the library fold to a `cstep`
  observation mirror; `c_compile_frag_bound` states § 5's strength at exactness: `CDone`
  ⇒ fragment length 1, `CLoop`/`CTrap` ⇒ 0), the corners `c_ret`/`c_fail`/`c_seq`/
  `c_kernel_fuel_nest`/`c_compile_fuel`/`c_choice_traps` at Leibniz `=` (the two stucks
  kept distinct per p529 law 2: kernel fuel exhaustion is a `CDone` carrying `SStuck`,
  compile fuel exhaustion IS the `CLoop` verdict), and gluing that rides attested lemmas
  only (`c_terminal_exec` via `Realize.eval_vconst_val` + `exec_Sset`; `c_agrees_with_lower`
  against Lower.v:162 construct-for-construct). New test lane `coq/tests/CompileTest.v`
  (`Print Assumptions c_ret` is `Closed under the global context` — zero new axiom lines
  in build.log); the kernel lane's cone sweep gained root `Timbda.Compile` and printed the
  pinned 13 axioms verbatim — the fold path adds none. Measured deviations recorded as
  COMPILE-STRATEGY § 9 amendments A/B: the IFor rebound regime is a carrier gap (→ M3),
  and the 7-bag wording needs true multi-candidate golden programs at D4.
  What M2 now owes: Compile corners D2 (primops with guards)–D4 (choice nodes) and the
  golden test.*  *Increment D2 landed 2026-11-27:* primops through the fold are value-
  faithful straight-line - `compile` emits NO primop structure (the spine collapses inside
  one observation, p529 law 4), measured prim budget 5 (stuck-at-4 pinned), floor-`Z.div`
  values as constants (the truncation fork cannot bite an emitted division node there is
  none), guard test-shape (left operand carried), fail-as-zero, and the zero-divisor
  `PStuck` corner.  *Increment D3 landed 2026-11-27 (probe p530, decision 17):* the
  candidate-peek scheduler at the `chint` seam - a three-valued arm certificate
  (`AVVal`/`AVStuck`/`AVUndef`) run through the same compile algebra per arm, exactly-one-
  site scope, genuine pairs and multi-site programs stay trapped, vacuous (both-stuck)
  sites certified output-neutral; D1's trap pin survived as the measured delta, the budget
  law generalized untouched (`iterF`'s hint threading never moved).  What M2 now owes: D4
  (materialized choice nodes + arbiter spec + the golden test).*  *Increment D4a landed 2026-11-27:* the genuine
  VALUE pair materializes the choice node - `pair_result` emits the strategy sec. 4 shape
  verbatim (`Sset cand0 v1; Sset cand1 v2; Scall arbiter (cand0, cand1)` with the arbiter's
  M2 signature pinned), verdict = leftmost candidate; the arbiter SPEC (leftmost-present is
  the observed value, written to `lower_res`) is pinned in Compile.v sec. 3, its
  implementation stays the named M4/M5 obligation; a `Fail`-arm pair stays TRAPPED (an arm
  ending in `Sskip` has no constant to seat in a candidate slot - fail-as-carrier is named
  M3+ debt); `Pair` is root-site scoped (p531 measured context-carried mis-emits, four
  carriers now pinned as traps), and the budget law generalizes honestly to the dispatch: exact 1/0 on every
  `compile_h` path, `1 \/ 3` overall (a program holds at most one pair node under the
  exactly-one-site scope). All three D4a lemmas print `Closed under the global context` -
  zero axioms added, cone still the pinned 13.*
  *Increment D4b landed 2026-11-27 (decision 19): the golden test as gate lane
  `checks.golden-compile` (chain 9).  `coq/tests/GoldenCompile.v` is the golden record -
  13 programs (G1-G13 of `tests/golden-compile/README.md`), every verdict a fuel-pinned
  mirror of a landed corner lemma, including Amendment B's obligation: G11/G12 are TRUE
  multi-candidate programs (the value pair `Choice (Ret 1) (VInt 2)`) compiled to the named
  arbiter `Scall`, and G13 pins the same node complete at fuel 1.  The Coq-side C renderer
  emits the whole translation unit (`golden_lines`); the lane recomputes it from the
  installed kernel's `.vo` trees, requires byte-equality with `golden.c.expected`, compiles
  with `clang -std=c11 -Wall -Werror`, and requires the run's stdout to equal the pinned
  `golden.stdout` - triangulated: Coq says what compile emits, clang says the rendering is
  real C, the run says the C behaves as the corners promise.  Refusals (genuine Fail-pair,
  two-site, context-carried pairs) stay Coq-side record entries, not C programs.  The
  determinate golden programs - out-of-order constant expressions included (G3, G4, G5) -
  compile to straight-line C with ZERO switch sites: the DoD's sentence, measured.*
  *Ordering 2026-11-25 (decision 9): what remains of M2 and the order it must land in are
  pinned at § 5.0 - M1 closure first.*

- **M2 - CLOSED 2026-11-27** (deadline: Thanksgiving, met).  Closure condition (sec. 6,
  decision 8's rule): every item of the written DoD (§ 5.0 line "M2: the non-naive leg")
  landed on `main` gate-attested.
  - *Checks.v (T4) both legs + `T4_value_unique`; T5; the m2-det gate corpus (29/7) with its
    two corners; CompCert toolchain pinned* - landed 2026-11-21..24 (decisions 10-12 era).
  - *T6/T7 (`coq/Lower.v` determinate-fragment lowering)* - landed 2026-11-25, decision 10a's
    cone audit (13 pinned axioms, `expected_cone` in the kernel lane).
  - *CertiRocq->C wiring* - `coq/Compile.v`, landed corner by corner 2026-11-26/27 as
    increments D1 (`8a8f9a47`), D2 (`d00852ad`), D3 (`a4752619`, probe p530, decision 17),
    D4a (`2a858edf`, probes p530/p531, decision 18), D4b (this increment, decision 19):
    `compile` is the fold-specialized hylomorphism of decision 14 on the ruled carrier, its
    budget law a first-class lemma (`c_compile_frag_bound`), every nondeterminism either
    proved away (candidate-peek certificate, decision 17) or printed as a named, specified
    choice node (decision 18).  The cone re-attested to the same 13 axioms at every corner;
    the D4-family lemmas themselves print `Closed under the global context`.
  - *Golden test* - `checks.golden-compile` (D4b): 13-program golden table, Coq-rendered C
    byte-pinned, clang-compiled, stdout-pinned; determinate programs straight-line with zero
    switch sites; the two genuine two-candidate programs exercise the arbiter node; refusals
    pinned as refusals.  Gate chain now NINE lanes; this increment gate-attested with the
    full chain green (`nix failures: 0`, `watchdog kills: 0`).
  Named debts carried out of M2 (each already lives in a decision line, none invented at
  closure): the loop-fusion regime is unimplementable on `ctree void1 B2` and moves to M3
  with the carrier ruling (COMPILE-STRATEGY Amendment A); context-carried choice-node
  emission (three-valued hint inside the fold), the multi-site hint queue, and the
  fail-as-carrier ruling are M3's compile-side drawer (decision 18, probe p531); the arbiter
  IMPLEMENTATION (re-enterable control) is M4/M5, its SPEC pinned at the node (decision 18);
  the general vacuous-site argument stays a corner pin until a lane needs the lemma
  (decision 17); T6's Vint-1 guard-map spelling vs the value-faithful compile stays a
  golden-pins-take-values deviation (Amendment-era note).  M3's DoD stands as written above;
  nothing in M2 closure rewrites it.
- M3: closed certified runtime. Full Gallina evaluator (T8, T9 e2e). Complete usable Timbda-0
  implementation with zero boost.context dependency - a Coq-side statement: candidate sets run as
  data (work-queues) there, indeterminate programs included; native execution of those programs
  is M4's semantic layer.
  Owed BEFORE the first iter row (2026-11-27, issue #1 follow-up; probes p532 + the figure-PDF
  re-read): (i) the ordered-phrasing ruling - `RewIter*` statements and every ordered-tuple corpus
  claim written on the printed side (SCHOICE line 1073: source `|` = ⧳m; printed CHOICE juxtaposes forks,
  not the § 3.4 nesting), the bag algebra kept as decision 15's reading of ⊍m on unobserved contexts,
  and an ordered-side equivalence or carrier for the ordered claims (Amendment A drawer); (ii) the
  DEV-21 `dotdot` ruling - choice re-materialisation vs. named divergence with a lowering-boundary
  conversion (docs/VERSE-RULES.md § 3).
  *Ruled 2026-12-16 (decision 23): (i) phrasing split - kernel stays bool-certified bag algebra
  (decision 15's `⊍m` reading, unmodified), the printed juxtaposition canonical for SOURCE-side
  statements only, order-distinguishing claims kept as printed-side probe records, ordered-side
  machinery deferred to the first lane that needs it with the arbiter node (decision 18) as the
  extension point; (ii) named divergence + lowering-boundary conversion - re-materialisation
  refused against the `PRes : Val -> PrimResult` typing and the operator mismatch (bag br2 vs
  printed `⧳m`).  Residues pinned to their lanes: juxtaposed `RewIter*` statements at the first
  iter row; the boundary conversion at external IR; Verse-team questions Q-001/Q-002
  (docs/VERSE-QUESTIONS.md) before M3 lowering claims are called complete.  M3 additionally
  carries the timbda-opt driver (TOOLING T-006) with its pinned acceptance list (decision 23 (d)).*
- M4: the semantic runtime layer for materialized choice nodes (decision 15), carrying the
  performance/streaming path with it. dcont lowering + generated ContextExtern annotations + shim;
  T12 (static; shipping monitor-free per § 4 boundary policy). Skippable only for determinate-only
  programs: the corpus's 7 candidate-bag cases require stack-switch execution for complete native
  semantics.
- M5: WASM leg. timbda -> DCont -> SsaWasm -> Wasm (WAMI pipeline); optionally CertiRocq's
  WebAssembly target for the evaluator itself.

## 6. Build infrastructure (stipulated + confirmed)

Shape: one Nix flake, two graphs, one generated interface. Nix = provisioner + formalization build
+ checks; Bazel = C++ orchestrator. They meet only at generated artifacts (timbda.td -> dialect
C++/DRR on the Bazel side; -gen-rocq output on the Nix side) plus a version-consistency check.
Candidates for this section - tools and build-loop ideas evaluated but not yet stipulated - are
ledgered in docs/TOOLING.md (parking lot); adoption moves an entry here plus a decision log item,
never happens in the ledger.
Distinct trusted roots by design; do not make one graph build the other's artifacts.

### C++ side (Bazel + hermetic-llvm)

- Bazel from nixpkgs (8.5+ recommended; >=7.7 required by hermetic-llvm).
- hermetic-llvm via BCR: bazel_dep(name="llvm", version="0.8.27") (hermeticbuild/hermetic-llvm;
  zero-sysroot hermetic cross toolchains: linux gnu/musl x86_64/aarch64/riscv64/s390x/armv7,
  macOS, windows gnu/msvc, bpf, wasm32/wasm64-unknown-unknown; sanitizers; remote exec).
  Also provides "Bazeled LLVM targets" (compiler-rt, libc++, libc++abi, libunwind, sanitizers).
  Fallback: bazel-contrib/toolchains_llvm (has wasm32 platforms).
- LLVM/MLIR under Bazel via in-tree overlay llvm/utils/bazel (peripheral tier LP-0002 — actively
  patched through late 2026 incl. MLIR BUILD fixes; use HEAD pins, not release tags).
- Pin the llvm-project source commit to the DCont fork's expected MLIR API:
  git_override(module_name="llvm_project", commit="<pinned>").
- DCont git machinery (managed fork, 3 layers):
  1. dcont/ subtree from our own fork of CMUAbstract/mlir-wasm-dialect (we must fork: timbda->DCont
     conversion passes + a native lowering leg they don't have);
  2. patches/ kept tiny: bazel-ification patch (their include/WAMI, lib/WAMI, include/wasmstack
     layout is clean dialect+pass dirs; wrapping in BUILD.bazel against the llvm overlay is
     day-scale) + timbda hooks;
  3. nightly CI drift check reapplying the patch series onto their upstream main, non-blocking.
  Retirement: when Wasm/DCont dialects upstream (WasmSSA PR #149233), fork dissolves into a pinned
  llvm-project commit; only our conversion passes remain out-of-tree.
- boost.context: vendor the minimal context closure (context + dep set) as a pinned http_archive,
  not full Boost; select()-excluded on wasm targets (WASI libc supplies the C runtime there).
  Note: boost::context::continuation is move-only, no cheap cloning — shared/forked search trees
  need trampolining/CPS sharing/work queues (this is ALSO why the Gallina evaluator is primary).
- Target matrix: hermetic-llvm targets INTERSECT boost.context fcontext support
  (x86_64/aarch64/riscv64 on unix-likes). Certified-e2e checks on x86_64-linux-gnu +
  aarch64-linux-gnu first; musl is static-only in hermetic-llvm — probe boost.context there before
  promising it; wasm32 = bazel cross + pinned wasmtime (record WAMI stack-switching engine flags /
  Wizard-engine config in check scripts). Optional ccomp lane pinned to CompCert targets
  (x86_64/aarch64/riscv64-linux), license-gated.

### Formalization side (Nix-native Rocq; opam secondary)

- nixpkgs-provided formal deps (namespace `rocqPackages`, with legacy `coqPackages` for what has not
  merged yet) at the pinned nixpkgs `b349185b…`: `rocq-core` 9.1.1, `stdlib` 9.0.0,
  `relation-algebra` 1.8.0, `equations` 1.3.1+9.1 (legacy namespace only), `stdpp` 1.13.0,
  `compcert` 3.17 (license-gated, built only when the C leg starts).  `rocqPackages` provides no
  ctrees / interaction-trees / coq-ext-lib / paco at all, and coinduction's `master` branch needs
  rocq ≥ 9.2 — so the kernel's own dependency cone cannot come from nixpkgs alone.
- Built in the flake from the locked inputs, in `flake.nix`'s `coqStack`/`mkRocqLib` (each exported
  as `.#timbda-<lib>`, and each with a setup hook that mirrors rocq's ROCQPATH into dune's COQPATH):
  coq-ext-lib 0.13.0-dev, coq-paco 4.4-dev, rocq-coinduction 1.21 (tag `v1.21`; master needs rocq
  ≥ 9.2), coq-itree 5.2.1-dev, rocq-ctree 2.0-dev.  Two upstream quirks patched: extlib's
  dune-project declares `using coq 0.8` (retargeted to 0.7), paco's Makefile invokes the retired
  `coq_makefile` (`rocq makefile -f`).  CertiRocq remains unpinned-until-needed (M2/M3: ship its
  C runtime — gc_stack.o, link glue — as package outputs).  VeriFFI's runtime pieces (monitors and
  their link glue) enter the CI lane only — § 4 boundary policy; no shipped VeriFFI overhead, and
  M2/M3 shipping runtime contains no VeriFFI component (M3's certified runtime is CertiRocq +
  Gallina only, consistent with its zero-switch design; the amendment fixes an earlier mis-bundling
  of "VeriFFI glue" into the M2/M3 shipped-runtime list). Pins stay: the CI lane uses them.
- Coq-mode dune 3.21.1 also comes from nixpkgs.  `coq/dune-project` pins `using coq 0.7`, and CI
  keeps every Coq-mode stanza in the repo on that version (coq lang ≥ 0.8 compiles with `coqc -boot`,
  which drops the Stdlib package from the loadpath — DESIGN-NOTES § 5).
- `stdpp` 1.13.0 is pinned but deliberately **not** in `rocqDeps`: nothing in `coq/` imports it, and
  the pinned ctrees rev references `stdpp` zero times (`theories/` included).  It stays pinned
  because the M2/M3 candidate-bag layer may want a finite-set carrier, and because the carrier probe
  (DESIGN-NOTES § 7) measured exactly what importing stdpp would cost — `Countable` over the kernel's
  mutual Val/Expr, and a `Bool` × ctrees notation collision.  A pin no build consumes has to carry
  that reason in pins.toml, which it now does.
- DevShell (`nix develop .#rocq`, and `.#all` for the cross-stack shell): `rocqDeps` + coq-mode dune
  + the `rocq c`/`rocq dep`/`rocq doc` shims + ocaml/findlib (for the coinduction findlib plugin) +
  vsrocq-language-server, with `COQPATH` mirrored from `ROCQPATH`.
- Pin matrix (single table of record `tools/pins/pins.toml`; `tools/pins/pins.py check` asserts
  pins.toml == MODULE.bazel == .bazelversion == flake inputs == flake.lock, and
  `checks.version-consistency` asserts pins.toml == the nixpkgs attribute versions): rocq 9.1.1 x
  compcert 3.17 x stdpp 1.13.0 x equations 1.3.1+9.1 x stdlib 9.0.0 x relation-algebra 1.8.0 x
  ctrees/interaction-trees/coinduction/extlib/paco pinned revs x verse-semantics rev x llvm-project
  commit x hermetic-llvm BCR version x dcont fork rev x bazel 9.3.2 x ghc 9.12.3 x dune 3.21.1 x
  ocaml-for-rocq 4.14.4.
- OPAM: an opam switch available in the Rocq devShell for editor/ocaml-ecosystem convenience,
  generated FROM the same pin table, never the reverse. Nix is the source of truth.
  Host contract (clarified 2026-11-18, closed same day): the host provides **nix alone** — Rocq,
  Python 3, GHC, Bazel all come from the flake. The DEV-3 gap (docs/DESIGN-NOTES.md sec. 4) is shut:
  flake.nix builds extlib/paco/coinduction/interaction-trees/ctrees from the locked inputs, so
  `cd coq && dune build` runs inside `nix develop .#rocq` and no host opam switch is load-bearing.
  Any convenience switch an editor wants must be generated *inside* the devShell from pins.toml.

### Haskell side

- augustss/verse-semantics pinned via fetchFromGitHub; build with nixpkgs Haskell infra
  (cabal2nix or haskell-flake cabalProject). Expose the tester and repl binaries as flake packages.
- The golden triangle is a FLAKE CHECK, not a shell habit: tests/differential/<corpus> (generated
  from the .td records) runs against (a) the Gallina-extracted evaluator, (b) the bazel-built
  timbda-canonicalize binary, (c) the Haskell tester; assert candidate-set equality — a bag
  comparison on the harness side, whose Coq-side reading is Wbisim over br2 (sec. 3.8). It is the
  only place all three ecosystems touch at runtime — keep it small and paranoid.
- Two of those three legs already exist as `packages.timbda-corpus-coq-corner` +
  `packages.timbda-corpus-ocaml-corner`, gated by `checks.corpus-differential` (sec. 5 M0). The
  corpus lives at `tests/corpus/m0.texpr` and is deliberately *hand*-derived so that a corner
  disagreement is evidence about the kernel rather than about the harness. The augustss `tester`
  leg joins as the third corner at M3 rather than now: its cabal dependency set
  (megaparsec, mtl, optparse-applicative, scientific, containers, …) is a build-infra project of
  its own, and until it is in place the pinned oracle is consulted by hand, case by case — as it
  was for the `dotdot` range (Red.hs:1384 + its `tests.versetest` cases) and for `Div` rounding
  (Red.hs:1347).

### Flake outputs (sketch)

    inputs:    nixpkgs, haskell deps, dcont-fork, ctrees, certirocq, veriffi, verse-semantics
               (compcert/stdpp from nixpkgs)
    packages:  timbda-kernel(coq) | timbda-corpus-{coq,ocaml}-corner | certirocq+runtime |
               verse-semantics |
               bazel-built driver binaries (bazel builds, nix checks consume as prebuilt)
    devShells: cpp(bazel + repo tooling) | rocq(withPackages + lsp) | hs(ghc+cabal)
               | all(+wasmtime, llvm-lit, clang-format)
    checks:    coq-kernel-tests . corpus-differential . bazel-{native,wasm32-cross}-tests .
               tblgen-rocq-golden . dialect-lit-tests . differential-triangle .
               certirocq-e2e (Gallina->Clight->clang->run) .
               version-consistency (pin table <-> MODULE.bazel <-> flake.lock) .
               [license-gated] ccomp-lane rerun

- version-consistency check is mandatory: any PR touching a compiler-adjacent pin must touch the
  pin table; CI asserts table == MODULE.bazel == flake.lock.

## 7. Watch-outs (ranked)

1. MLIR API drift vs DCont fork: fork <-> our dialect <-> llvm-project commit must share ONE MLIR
   API vintage; hermetic-llvm moves fast (0.8.x weekly-ish). Pin aggressively; update in deliberate
   batches. (Resolves first: pre-M-1 probe.)
2. LLVM peripheral-tier Bazel upkeep (LP-0002): breakage lands on us first; budget maintenance.
3. TBAA at the Clight->clang boundary (see sec. 4 hardening copts).
4. wasmtime stack-switching version/flag pinning (record engine config per WAMI harness).
5. musl: static-only toolchain in hermetic-llvm; boost.context probe required before commitment.
6. CompCert: at the tail; optional license-gated lane only.
7. **Open question, measured but not ruled (2026-11-22): block-scope/freshness - the kernel is
   stricter than VC.**  `m2-det.texpr` Group G's four probes came back `head -> no row` in both
   corners: the kernel's `promote_ok` (coq/Rewriting.v ll. 224-226 - counts mentions of *any* slot
   of the block) rejects re-promotion of a slot VC's line-416 `R_PromoteL/R` freshness would allow
   (VERSE-RULES § 3.2, VC l. 416: a *fresh* declared slot may still be free in the substituted
   value).  Kernel-stricter means every kernel-derivable block is VC-derivable, never the reverse,
   which is the safe direction for T4/T6 but means the kernel can reject a flex fill VC endorses.
   **Status: queued, not decided** - the ruling (keep the stricter guard and state T4's sem-side
   with a VC-fresh-but-kernel-stuck witness, vs. relaxing `promote_ok` toward the line-416 reading)
   waits on the Sweeney/SPJ publication line, the same receipt decision 8 is owed.  Evidence:
   docs/DESIGN-NOTES.md § 11.2-11.3.  Related correction recorded with it, re-measured against the
   code on 2026-11-22: "freshness" is a property of the kernel's selected rows, not of any fuel -
   row *selection* is fuel-free (`head_redex` coq/Eval.v l. 234 and `cand_bag` l. 331 take no fuel
   argument), while the evaluator proper is fuel-bounded (`Fixpoint norm (fuel : nat) (e : Expr)`,
   coq/Eval.v l. 284) and the corpus harness's default fuel 24 (tools/corpus/corpus.py) is
   extraction-scaffold machinery driving that bounded walk (docs/DESIGN-NOTES.md § 8.3).  The
   first draft of this item said the evaluator "takes no fuel argument at all" and cited a
   non-existent DESIGN-NOTES § 12; both are wrong and are corrected here.

## 8. Decision log (also in Strata, tag "timbda")

1. Scope: Timbda-0 only; DCont control-flow (WAMI, git-only pinned fork); ultimate lowering to
   LLVM; WASI/WASM stack-switching as WASM-side equivalent of boost.context; Rocq + ctrees +
   extlib + stdpp semantics; CertiRocq-verified Gallina->C backing the C++; boost::context
   implements (later) native control flow; annotations emitted from MLIR/TableGen source, never
   handwritten; no Isabelle/Lean; practical framing, prove non-naive out-of-order reduction to
   straight C without unnecessary context switches.
   1a. (amended 2026-11-18) "stdpp semantics" narrowed: the candidate-set semantics is read through
   ctrees `br2` up to weak bisimilarity, not through stdpp `gset`; stdpp stays pinned and available
   but is not in the kernel's dependency cone (sec. 6, DESIGN-NOTES § 7).
2. "Prove over runtime contract" principle => determinacy analysis in the Gallina kernel; strategy
   execution = Gallina evaluator; boost.context demoted to provably-mapped M4 optimization;
   Tier-3 conjectures non-blocking; formalization calibrated to the papers (Tier 1/2/3).
   2a. (amended 2026-11-26, by decision 15) The word "optimization" in item 2 did not survive the
   carrier ruling. Decision 15's materialized choice nodes make re-enterable control (boost.context
   natively, WebAssembly stack-switching on the WASM leg) SEMANTIC for programs whose candidate
   sets genuinely offer two or more candidates - seven such cases are already pinned in the corpus
   - so M4 is no longer an optional improvement of the runtime; it is the layer without which the
   full corpus has no complete native semantics. What survives the amendment intact: "provably
   mapped, never a bare runtime contract" (T12/VeriFFI), and the determinacy-side theorem that
   determinate programs compile to straight-line C with zero context calls
   (docs/COMPILE-STRATEGY.md §§ 4-5). Same-day doc sweep applied the ruling to the surfaces:
   README stack-switching bullets and milestone sentence, PLAN § 1 goal/principle, § 2 overview,
   § 4 boundary-policy paragraph, the T12 item, and the § 5.0 M3/M4 milestone lines.
3. Build infra: one flake, two graphs; Bazel + hermetic-llvm (BCR "llvm" 0.8.x) + LLVM in-tree
   bazel overlay; DCont pinned fork + tiny patch series + drift CI; nixpkgs rocqPackages primary,
   local mkRocqDerivation for unpinned libs, opam secondary (generated from pin table); pinned
   Haskell verse-semantics; mandatory version-consistency check; target matrix
   hermetic-llvm INTERSECT boost.context.
4. CompCert demoted to nice-to-have: guarantee ledger = proven up to Clight, clang trusted-but-
   observed; TBAA hazard + hardening copts; CompCert remains a build-time library dep; ccomp lane
   optional and license-gated.
5. (This file) Commit to M-1 skeleton-first: flake.nix + MODULE.bazel + pin table + consistency CI,
   ~300 lines, both graphs green, before any C++/Rocq code.
6. (2026-11-18, closed 2026-11-19) Differential corpus shape: ONE hand-derived spec file
   (`tests/corpus/*.texpr`), read by two independent readers — generated Coq `reflexivity` assertions
   (native Gallina evaluator) and an OCaml driver over the `Extraction`'d evaluator — gated by
   `checks.corpus-differential`, which also requires the two corners to see the same case count *and*
   candidate-bag count and blocks vacuous passes (empty corpus, empty generated corner, truncated
   extraction, a corner ignoring its own recorded `rc`).  Harness scaffolding lives outside `coq/` so
   adding cases never touches the kernel's axiom/`Admitted` gate; the augustss `tester` becomes the
   third corner at M3.  Evidence: 64/64 green on both corners (7 candidate-bag groups), the `seq_z`
   inclusive-range kernel fix it produced, and the Fig. 8 row selection (`R_Subst`/`R_PromoteL`/
   `R_PromoteR`) that close-out added.  Docs: docs/DESIGN-NOTES.md § 8-9, tools/corpus/README.md § 6.
7. (2026-11-19) Build memory is infrastructure, not an aside, and it has two halves.  The **dev-shell**
   build is containable: `(jobs 2)` (`coq/dune-workspace`) plus a *verified* systemd cgroup envelope with
   a host watchdog (`tools/build/coq-build.sh`, which refuses to run uncapped, reads back its own
   `memory.max`, asserts its expected `.vo` set, and aborts the build when host `MemAvailable` or swap
   headroom collapses).  The **nix gate chain is not cappable from an unprivileged session**: the daemon
   runs builds as root in a cgroup with `MemoryMax=infinity` (Determinate Nix 3.24.2 / nix 2.35.3,
   `/nix/store` not
   user-writable) and `max-jobs = 20`, so a user-scope cap around `nix build` is a placebo; the guard
   there is a preflight refusal plus `--max-jobs 1` (`tools/build/nix-gate.sh`).  Measured reason this is
   not theoretical: an uncapped gate chain coincided with 30 `earlyoom` SIGTERMs in 10 minutes, 28 of
   them the model server at 41-47 GiB each.  Also measured: warm and cold builds are different numbers
   (647 MiB warm; `coq/Denotation.v` alone over 3.5 GiB cold, stalling rather than failing under a 3 GiB
   and a 3.6 GiB cap) - and the 53.9 GiB peak that started this was one unprovable `Example`
   (fuel-24 `vm_compute` over the ctrees denotation), not the kernel.  Follow-up, M1-side: bound the
   cost of `Ltac t1_norm` (`coq/Denotation.v:100`), whose `repeat (setoid_rewrite …; kernel_cbn)` loop
   is the candidate explanation for the cold cost.  (2026-11-19 addendum, verified live: the
   root-side envelope is **applied** - 16 GiB `/swapfile` + fstab, and `nix-daemon.service` carries
   `MemoryHigh=4G`/`MemoryMax=5G` confirmed at the cgroup; `max-jobs = 1` also applied
   **client-side** for the interactive account (`~/.config/nix/nix.conf`; a plain no-flag `nix build`
   measured 3 concurrent workers -> 1), while the daemon's own `max-jobs` still awaits root-side
   `/etc/nix/nix.custom.conf`; `earlyoom --avoid/--prefer` and the sysctl tuning remain unapplied.
   Statuses: `tools/build/README.md` § "Status after 2026-11-19".)  Docs: docs/DESIGN-NOTES.md § 4.2-4.3, tools/build/README.md.
8. (2026-11-21; M2 gate rulings, **accepted pending** - revision is owed to new Verse-team
   information (Sweeney/SPJ/publication line), and any revision must be recorded saying which
   limb moved and on what receipt.  (a) **M2's determinate fragment is closed blocks only**: every
   slot `Some`; open-block completion semantics stays the admitted Tier-2 M3/T1 obligation
   (`RewBetaL`/`RewBetaT`/`RewSubst`/`RewPromoteL` general forms, RULES-AUDIT C1), so T4/T5/T6/T7
   never face a `None` slot and the M0-reachable C1 divergence stays out of M2's scope.  (b) **T6
   is stated as conditional refinement**: the C behaviour refines the kernel where the kernel does
   not get stuck; `det_check` rejects obvious stuck shapes (literal `Div _ 0` - consistent with
   DEV-5 half 2's measured PStuck reading); the floor-vs-C-truncation correction ladder the
   dialect already carries (`divZ`, DEV-20) must be carried through `Lower.v` so T6's division
   claims match the kernel's `Z.div`; T3's C++-rounding half (DEV-5) is not in M2's scope - M2
   ends at Clight.  (c) **DEV-20's owed bound is verifier-side**: external literals wider than the
   128-bit mirror are rejected, plus a span bound on eager `DotDot` materialisation; fuel is not
   the mechanism.  (d) **Gc1 stays unselected through M2**: straight-line lowering has no dead-slot
   removal to do, and the `dropSlot`/`shrinkE` reindexing lemma has nothing to check against until
   slot shrinking actually runs.)  Corollary cleanups the same day: RULES-AUDIT's "no (M2)" on the
   Gc1 row resolves to M3/T1 (8d), and the "M2's T8 adequacy" phrasing at RULES-AUDIT ll. 57/159
   corrects to M3 (PLAN § 5 puts T8 at M3), giving the C3 fuel-rebudget lemma a consistent home.
   The M2 golden-test corpus follows decision 6's ritual: claims written by hand before either
   engine runs.
9. (2026-11-25) **Milestone discipline: done-done before moving on.**  A milestone closes only
   when every item of its written Definition of Done (§ 5.0) has landed on `main` gate-attested,
   with no residue parked inside a later milestone's work; later-milestone work does not begin
   against an open milestone; a deviation that happened anyway is recorded with cause and debt,
   not absorbed by an audit that merely confirms the hand-built pieces agree.  Scope rulings for
   the open case (M1): (a) the generator contract stands as written in sec. 2 - build the
   tblgen-rocq backends; audit+reconstruct may not substitute for generation; (b) M1's boundary
   is the § 5 line plus sec. 2's five-artifact contract for TimbdaRule *rule* records, with the
   ContextExtern artifacts explicitly bound to M4 and the DCont fork subtree to M4/M5 (recorded
   bindings, nothing floats).  Forced order now: M1 close-out (tblgen-rocq backend; pdll lit
   tests + `dialect-lit-tests`/`tblgen-rocq-golden` checks; `checks.rules-audit` gate lane; the
   bazel attestation lane) precedes T6, the CertiRocq leg, and the real golden test.  Decision 9
   reorders what remains; it does not re-litigate what landed - the M0/M2 status entries above
   stand.  M3/M4/M5 must have their DoDs written in § 5.0 before their first commit lands.
10. (2026-11-25) **T6's pre-pinned design obligations settled, by measurement (probes p519,
    docs/DESIGN-NOTES.md § 13.14, sources at docs/probes/p519/).**  (a) **Audit scope**: a
    statement-level `exec_stmt` derivation for even `add[2,3]` - built from CompCert's own
    constructor rules - already prints six axioms (Flocq's `sig_not_dec`/`sig_forall_dec`,
    `functional_extensionality_dep`, `classic`, `inline_assembly_sem`, `external_functions_sem`),
    because they sit in the *premise types* of `Clight.eval_expr`/`Values.sem_binary_operation`,
    not in any proof shortcut; no formulation inside CompCert's rules keeps T6 in the kernel's
    `eq_rect_eq`-only lane.  Ruling: a second, separately-pinned audit scope - the kernel lane's
    allow-list stays `eq_rect_eq` only for kernel-owned theorems; the CompCert-facing cone
    (T6, then the CertiRocq/golden-test theorems) is audited against the pinned six-axiom list
    as its own block; anything outside `eq_rect_eq` (kernel) plus the six (cone) reds the gate.
    Implementation (increment A, same day): the cone scope runs `rocq check -silent -o Timbda.Realize`
    - rocqchk re-checks the module and its whole transitive cone, and what is pinned verbatim is
    that CONTEXT SUMMARY: thirteen fully-qualified axioms, i.e. the six above plus the transitive
    CompCert surface (`Events.inline_assembly_properties`, `Events.external_functions_properties`,
    `ProofIrrelevance.proof_irrelevance`, `compcert.lib.Axioms.proof_irr`,
    `Ensembles.Extensionality_Ensembles`, `x86_64.Archi.win64`), with the type-in-type /
    unsafe-(co)fixpoint / positivity sections required to stay `<none>`.  A new axiom anywhere
    in the cone reds the gate and must be adjudicated here before landing.
    (b) **Formulation**: T6 is the statement-level realization - `Clight1.exec_stmt`
    derivability of `clight_of (lower e)` from the empty context (`ge0`, `Clight.empty_env`,
    `PTree.empty val`, `Mem.empty`), observed at tempvar `lower_res`, composing with
    `T4_sem`'s value witness; the whole-program reading (int32-pinned
    `bigstep_program_terminates`) defers to the golden-test design.  (c) **Range hypothesis**:
    a computable `range_ok e` guard (every `VInt` constant and every admitted prim
    application's kernel result inside the signed 64-bit window) is a T6 hypothesis;
    `det_check` is not touched - changing the accepted fragment is not licensed by decision 8.
    (d) **Placeholder arms**: the kernel's relational primops return their first argument on
    guard success (`prim_total`, Syntax.v l.344-357), so value claims split three ways: the
    arithmetic map {add,sub,mul,div,neg} - final `lower_res = Vlong (Int64.repr z)` for the
    kernel result; the guard map {gt,lt,geq,leq,neq} - final `lower_res = Vint 1` exactly when
    the kernel guard succeeds on the same in-range literals; everything else admitted
    (identity prims hitting the `Econst 0` placeholder, table prims with var operands, TupE,
    `None`/`VVar` slots, `Unify`) gets exec-existence only; a lowered TupE claims "last ret
    wins" in the final temp env.  These rulings bind T6's first proof line; changing any of
    them requires amending this decision.
 11. (2026-11-25) **T6 increment B: the statement-level induction lands (`T6_exec_ws` in
     `coq/Realize.v`); its formulation rulings.**  Probe p524 (sources at docs/probes/p524/),
     compiled against the increment-A store tree before touching `Realize.v`.  (a) **Value
     characterization** is the monadic computable fold `lower_final e o : option val` - the
     value `clight_of (lower e)` leaves in `lower_res` when started from an incoming value
     `o`: `Seq e1 e2` composes (`lower_final e2 (lower_final e1 o)`), Block's slot prelude
     passes `o` through (slot tempvars never name `lower_res` - `lower_res_ne_slot`), TupE
     claims "last ret wins" via `last_val`, and placeholder arms mirror `vconst`'s
     `Int64.repr 0`.  An earlier non-monadic draft (a `lower_final`/`lower_get` pair) was
     retired as unsound for Seq when the first half writes and the second half has no value
     claim.  (b) **Div-guard transfer**: `prim_guard_ok p vs` states, syntactically for the
     prim shape, exactly the guards `eval_bin64_Odiv` needs (nonzero divisor; not the
     `min_signed / -1` overflow pair); `prim_guard_ok_canon` discharges it from kernel facts
     - `prim_total_res` pins the operand shape to `VInt x :: VInt y :: nil`, `range_ok` of
     the operand list pins in-range-ness, `prim_node_range_ok` pins the result range (hence
     a nonzero divisor - `prim_total_res_PDiv_ne`), and the table/bare `app_node_ok_shape`
     paths are vacuous because `prim_args_ok`/`prim_bare_ok` reject PDiv.  (c) **Toolchain
     rulings measured during authoring**: Rocq 9.1 multi-goal `match goal`/`solve` silently
     under-covers after a multi-`destruct` (a skipped goal surfaces only at `Qed`), so the
     per-prim dispatch in `prim_expr_eval` is explicit 18-arm bullets with arity brackets;
     `destruct ... eqn:E` rewrites hypotheses containing the destructed term and can consume
     E itself; `discriminate` is purely syntactic (hidden implicit args break it) -
     rewrite-first instead.  (d) **Depth and env threading**: `T6_exec_ws` carries the
     ws_expr depth and the incoming temp env universally (Block checks its body at
     `length sl + d`, `%nat`-pinned; Seq threads `le` through `exec_seq_close`); `T6_exec`
     is the `d = 0`, `le = le0` corollary.  Increment C - the Int64-to-kernel-Z bridges and
     the `T4_sem` composition - stays owed per decision 10b; these rulings bind it.
 12. (2026-11-26) **T6 increment C: the div semantics fork measured and closed by a floor
     fold at lowering (`coq/Lower.v` and the realization fan-in - the `Realize` hub plus
     `RealizeBridges` / `RealizeDiv` / `RealizeCorners` / `RealizeCompose`).**  Probe p528 (sources at
     docs/probes/p528/), proven against the installed store tree before the `coq/` edits.
     (a) **The fork**: the kernel's `Z.div` is a true FLOOR (`Z.div 7 (-2) = -4`);
     CompCert's `Int64.divs = Int64.repr (Z.quot (signed .) (signed .))` TRUNCATES
     (`7 divs (-2) = -3`; `Int64.mods = Z.rem`, dividend-signed); the dialect's `divZ`
     (`TimbdaCanonicalization.cpp` 176-183) is truncation plus a ladder correction.  The Coq
     mirror `divZ_ladder` with `divZ_ladder_div` (five quadrant rungs) pins the ladder to
     `Z.div` exactly.  The earlier DESIGN-NOTES § 13.14 claim "`Z.div` truncates like
     CompCert's int64 division" is retracted as measured false.  (b) **The closure**:
     `Lower.prim_expr`'s PDiv arm constant-folds
     `Econst_long (Int64.repr (Z.div (vint_z a) (vint_z b))) tint64` and `prim_clight`
     mirrors it - no `Cop.Odiv` node is ever emitted, so CompCert's truncating runtime
     division and its guard ladder play no part in T6; `odiv_ready`/`sem_Odiv_long`/
     `eval_bin64_Odiv` stay as measured bridges the dispatch never reaches.  Soundness:
     `app_node_ok` pins operands literal, `vint_z_VInt` says the signed reading recovers the
     kernel Z for `int64_range` operands, and an out-of-range div result fails
     `prim_node_range_ok` and is outside T6's claim (`z64` + `vint_z` therefore move to
     `Lower.v`, the only direction the imports allow).  (c) **The composition**: the exact
     corner denotation (`denote (prim_corner p [..]) 6%nat = sret (SOk ..)` - `e_fuel` of a
     two-operand corner is 6) glued to `T6_exec_ws`'s exec-and-pin witness by
     `T6_T4_match_add` / `T6_T4_match_PGt` / `T6_T4_match_PDiv`, discharging decision 10d's
     three-way correspondence on the prim corners: arith results as
     `Vlong (Int64.repr of the kernel result)`, guard success as `Vint (Int.repr 1)`.
     (d) **Toolchain rulings measured**: `cbn` (even bare, even delta-listed) refuses to
     unfold an applied constant like `vint_z` under `Z.div` - `unfold` fires; an
     `Int64.repr`-based value claim without `int64_range` hypotheses is false, not merely
     unprovable; `Z_lt_dec` is a 3-way sumbool in 9.1 (`Z_lt_ge_dec` for binary splits);
     `rewrite` with a hypothesis-bearing lemma puts the main goal FIRST in the bullet
     sequence (`apply` last); `lia` refuses div/quot identities head-on - route through
     `Z.div_unique` with `Z.quot`/`Z.rem` shielded by `set ... in *`.  (e) **Build-unit policy
     (the fan-in split, same day)**: landed as one ~750-line `Realize.v` section the increment
     killed the box twice silently - `strata-host` measured 41.5-50 GiB RSS, the hub coqc unit
     ~15 GiB, `(jobs 2)` allowing exactly two such peaks - dune RC=1 then coqc RC=143, each with
     no Coq error and no `Realize.vo` (the sec. 4.1 kill signature).  The increment-C text moved
     *verbatim* into leaves - `RealizeBridges.v`, `RealizeDiv.v`, `RealizeCorners.v`,
     `RealizeCompose.v` - with `Realize.v` staying the CompCert-side hub they read;
     `coq/dune-workspace` went to `(jobs 1)`; the flake cone sweep checks the roots
     `Timbda.Realize` + `Timbda.RealizeCompose` (Compose pulls every leaf transitively), the
     thirteen-axiom pin re-attesting against both at the landing gate.  Every future increment -
     D (CertiRocq->C) next - lands in its own leaf, never by inflating the hub.  (f) **Corner
     denotations restated at ctrees' structural equality `≅` (the increment-C second half, same
     day)**: the fuel-6 corner goals spelled as Leibniz equalities are FALSE statements, not hard
     ones - `>>=` is ctrees' CoFixpoint `subst`, unstuck only under `observe`, so no delta list
     fires a bind chain and any strict normalization re-materializes the cofix tower per fuel
     layer (measured: `kernel_cbn` 1 s at fuel 4, 18 s at fuel 5, stall at fuel 6; the uncapped
     61 GiB `rocqworker` earlyoom shot was this shape).  The landed spelling is
     `denote corner 6%nat ≅ sret (SOk v)` proved by the arm-equation machine - one
     `reflexivity`-level `denE`/`denE_tup`/`apply_c` arm equation per rewrite, binds fired by
     `bind_sret_l`, closure by a negative-delta `cbn -[...]` pass that blocks every fixpoint
     (DESIGN-NOTES § 13.16).  `cbn`'s refusal-to-unfold-then-revert semantics (a delta-listed
     unfold whose subtree is stuck reverts the whole cascade) routes guard-bearing structure claims
     through one-line `prim_total_res_*_true` equations; `prim_args_ok` is the structural-prim
     arity check, so `det_struct` of a failed-guard corner is genuinely false.  The same probes
     re-measured the build-unit memory policy: a clean full-lane `dune build` peaks at 655 MiB
     (`Realize.v` 499 MiB, `KernelTest.v` 655 MiB) and the cone sweep at 515 MiB - decision 12e's
     ~15 GiB hub-unit figure belonged to the grinding Leibniz-`=` WIP, so `(jobs 1)` stays as
     concurrency policy and not as a per-unit budget (DESIGN-NOTES sec. 4.2, 13.16).  With this,
     M2's remaining items are the CertiRocq->C wiring and the golden test.
13. (2026-11-26) **Gate-chain ordering is memory policy, and a gate script's host facts are re-read,
    not inherited.**  Two rulings, both from the increment-C gate runs (DESIGN-NOTES sec. 4.3.1).
    (a) **Dependency-first exception to cheap-first.**  `checks.corpus-differential` drags the whole
    Coq kernel through the corpus corners' `buildInputs`, so with the kernel lane last the cold store
    compiled it inside the corpus target's poll window: 85 s, `MemAvailable` 6918 -> 5021 MiB, watchdog
    floor 5120 MiB crossed, `rc=124 … (target not attested)`.  Same target with the kernel derivation in
    the store: `rc=0`, never below 5799 MiB.  Kernel lane alone: `rc=0` in 270 s, host unmoved (7362 ->
    7393 MiB).  `tools/build/nix-gate.sh` now runs `.#packages.x86_64-linux.timbda-kernel` before the
    check lanes that consume it; with `--max-jobs 1` this does not lower the peak, it makes a kill and
    its evidence belong to the lane that costs the memory.  Re-attested 8/8, `nix failures: 0`,
    `watchdog kills: 0`.  (b) **The two remaining gate costs were store churn, and they are closed.**
    Determinate Nix's collector had eaten the morning's green kernel output (`error: path
    /nix/store/…-timbda-kernel-0.1.0 is not valid` at 15:02, full 4 min 30 s `buildPhase` paid twice in
    one day, rebuilt to the identical path), so the gate now registers a GC root for the Coq-side lanes
    it just attested (`nix-store --realise --add-root … --indirect`, the one rooting form a
    `trusted-users` account may use - `--profile /nix/var/nix/profiles/…` is `Permission denied`),
    rooted set = kernel + `corpus-differential`, not `golden-test`'s 3.3 GiB ghc, and lane builds pass
    `--no-link` so no `result` symlink lands in the repo.  On the flake side the corpus corners stopped
    taking `src = ./.`: they read `tools/corpus/corpus.py`, `tools/corpus/driver.ml`,
    `tools/extract/extract.v` and `tests/corpus/*.texpr`, and take a narrowed `cornerSrc` now, so a
    docs-only commit no longer rehashes a generated corner (`corpus-differential.outPath` measured
    identical across a `docs/` edit, lane green at 64 cases / 7 candidate bags).  Toolchain fact learned
    doing it: nix 2.35.3 passes a `cleanSourceWith` filter the **store path being copied**, not a path
    relative to `src` - a relative-equality filter kept every directory and no file, failing as `cp:
    cannot stat '…/source/tools/extract/extract.v'`; match suffixes/infixes, `cleanSourceFilter` first.  (c) **Stale host facts are defects.**  The gate's own header asserted
    `nix-daemon.service MemoryMax=infinity` and `nix show-config max-jobs = 20`; today the machine
    answers `MemoryHigh=4294967296`, `MemoryMax=5368709120`, `MemorySwapMax=infinity` (cgroup
    `memory.max = 5368709120`) and `max-jobs = 1` on both sides, while `earlyoom -h` (v1.7, run as
    `-r 3600` with no `-m`/`-s`) states its defaults as 10 % mem AND 10 % swap with SIGKILL at half.
    The conclusion the header draws is unchanged - an unprivileged scope around `nix build` is a
    placebo, the cap is root's and its `MemorySwapMax=infinity` is what turns pressure into swap - but a
    guard documented on facts that no longer hold is not a guard, so: when `nix-gate.sh` is touched, its
    host facts get a dated re-read in the same commit.  Consequence for planning: gate headroom is now
    the ~54.5 GiB model-server residency problem, not the proof units, which cost under 1 GiB.
14. (2026-11-26) **M2's compile increment is a fold-specialized hylomorphism; probe p529 measured
    the shape, the budget law, and an axiom cost of zero.**  Rulings (DESIGN-NOTES sec. 13.17,
    sources at docs/probes/p529/).  (a) **The shape.**  `coq/Compile.v` (its own leaf, hub
    untouched) is `compile := fold h g` over ctrees' `Interp.Fold.fold` specialized to an inline
    accumulator monad `M X := st -> MRes X` (`st := {fuel; ofrag}`,
    `MRes = MDone frag x | MLoopR frag | MTrap frag`) whose `iter` the *target* supplies as a
    fuel-decreasing `Fixpoint` with an exhausted case that emits an `i_loop` instruction and
    returns `MLoopR`: the resumption boundary is data in the emitted fragment, and the carrier is
    never demanded.  Per-arm fusion lemmas live in the `reflexivity` regime (17 goals across the
    probe, all `reflexivity`, 0.42 s/file at ~454 MiB); correctness is a `cog`-simulation composed
    with the existing `T6_T4_match_*` bridges, not an equality of normal forms.  Guard rails that
    keep the framing load-bearing, not vocabulary: no `bind` on the compile path (it survives only
    in the `Monad` dictionary), no whole-program normalization in any proof, fusion lemma stated
    and used.  (b) **The budget law.**  The fold spends one observation per arm, `RetF` included;
    emitted-fragment length is bounded by fuel by construction - sec. 4.2's "proportional to one
    instruction, never to one program" promoted from tactic hygiene to a property of the shape.
    (c) **Two stucks, permanently distinct.**  Kernel fuel exhaustion is a result (`SStuck`,
    propagating through `>>=`: `Seq (Choice (Ret 1) Fail) (Ret 2)` at kernel fuel 2 compiles to
    `MDone [i_branch_left] SStuck`, `Compute`-verified); compile fuel exhaustion is an emitted
    instruction plus `MLoopR`.  Decision 12f's category error stays guarded by keeping both goals
    adjacent in the leaf.  (d) **The branch algebra is the candidate decision.**
    `br2 t u = br branch2 (if b then t else u)` with `branch2 : B2 bool`; one `Choice` tree, two
    schedulers, the compiles differ only in the returned bool, and a polymorphic `g : B2 ~> M` must
    pattern-match the branch token before any value exists (the match forces `X = bool`).  The
    determinacy analysis licenses *which* bool; `FoldCTree.v`'s counterexample (branch-resolving
    folds need not preserve weak bisimilarity) is RULES-AUDIT sec. 4's horn restated.  The
    ordered-vs-bag carrier question is **open and now operationally sharp** - it is "which bool
    for which program, and is emitted order insensitive" - and must be ruled when `Compile.v` is
    written, not smuggled through `br2`.  (e) **Cone unchanged, verified from below.**  `Print
    Assumptions` on the probe's kernel-arm goals: `Closed under the global context` x4 - the hylo
    path adds no axioms; the 13-axiom pin stays the bisimilarity side's bill, and `Compile.v` must
    not grow it (the gate's cone sweep re-attests).  Ruled a distraction: `CTree/Interp/FoldStateT.v`
    (`fold_state := fold h g` over ExtLib `stateT`, `Typeclasses Opaque`, `iter` inherited from an
    inner monad); the inline state is where the resumption policy lives.
15. (2026-11-26) **The candidate-carrier question (RULES-AUDIT issue #1) is ruled by material
    compatibility: commutativity scoped, observation materialized.**  Decision 14(d) left three
    readings live - (A) ordered collapse at compile time (priority `g`), (B) bag algebra in the
    target (unrestricted T2, fusion modulo permutation), (C) split by determinacy: determinate
    `br2` sites fuse under a forced bool, indeterminate sites lower to explicit choice nodes whose
    arbitration lives in the runtime layer (DCont/WAMI M5, boost.context M4).  Ruled (C), because
    it is the only reading compatible with the materials' own text; the other two fail on named
    lines: (i) Fig. 13's `IterChoice` (docs/VERSE-RULES.md § 3.4) is the paper's
    **candidate-splitting** rule - `iter(ic){B[C[b1 b2]]}{e} ⟶
    iter(ic){B[C[block{b1}]]}{iter(ic){B[C[block{b2}]]}{e}}` - choice compiles into nested
    observable structure, the paper never collapses it: (A)'s collapse-at-indeterminate-sites is
    ruled out.  (ii) The paper's own iteration combs (`IAll | IIf | IFor`, Syntax.v:48) ARE scoped
    observation modes, and `iter(if)`'s first-candidate reading (issue #1) is priority defined
    only where an observer exists - VC walks the ordered route in print (`one` leftmost).
    (iii) The candidate set IS the program's meaning (T2 "mirroring the paper's candidate-set
    claims"; T8 `candidate_set (eval_run e) = candidate_set (sem e)`): a compile that resolves a
    genuine multi-candidate program to one priority run contradicts T8 - this kills (A) outright
    at indeterminate sites, and licenses collapse only where determinacy makes the set a
    singleton, which is exactly (C)'s fusion side.  (iv) (B) contradicts the ordered Fig. 13
    transcription that produced the conflict (`iter(all){1|2}{⟨⟩}` → `⟨1,2⟩` vs `⟨2,1⟩`) and needs
    permutation-invariance of the compiled output that `FoldCTree.v`'s counterexample says is not
    provable in general.  (v) The plan's runtime layers exist for the materialized nodes:
    re-enterable control (boost.context as the setjmp/longjmp-like marker, PLAN sec. 1; WAMI/DCont
    stack switching, M5) is where a choice node's arbitration lands - the layers graduate from
    optimization to semantic obligation.  Consequences: PLAN § 3's T2 sentence narrowed in place;
    the discharged `Br2_Commut_W`/`Br2_Idem_W` rows read as denotation-level (wbisim) facts only,
    never code-level rewrites; decision 14(d)'s `g` is fully specified - determinacy-forced bool
    at determinate sites (probe p529 `b_choice`), choice-node emission plus the fold's `inl`
    residual (probe A's `i_loop`/`MLoopR` mechanism) at indeterminate sites; decision 2's
    boost.context sentence ("which steps fuse into straight-line C and which materialize")
    becomes the stated fusion lemma about `g`, and T12/M4-M5 inherit it as their reason to exist;
    M3's owed iter ruling is pre-decided consistently - `RewSound_IterChoice` and `RewSound_IterAll`
    both pursued under the scoped law with the ordered transcription kept; the golden test pins
    fragments containing choice nodes for the corpus's 7 candidate-bag cases; `cand_bag` stays a
    collection order (Eval.v:330) whose bag claims remain true under the scoped law, corpus
    unchanged.  Audit trail: docs/DESIGN-NOTES.md sec. 13.18; probe-side mechanism:
    docs/probes/p529/.
16. (2026-11-26, landing fact + two rulings) **Compile.v D1 confirms decision 14's fold
    shape at first contact, and two rulings ride the increment.** The landed leaf is per-
    observation exactly as ruled: `iterF` over a `cstep` mirror of `observe` (`fold_bridge`
    holds by `reflexivity` — the library fold and the mirror ARE the same function on this
    carrier), the terminal write appended AFTER the fold rather than per-arm, and no primop
    unfolded during compilation. Ruling (a): the budget law is proved ABOUT this algebra —
    the lemma triple `iterF_frag_stable` → `c_frag_of_fold` → `c_compile_frag_bound` —
    never quoted from an arbitrary step function; a law that did not pin the actual fold
    would not be a footprint theorem. Ruling (b): the strategy's loop regime is amended to
    M3 (COMPILE-STRATEGY § 9A): on `ctree void1 B2` the fold cannot see an iteration head,
    so `Sloop` has no origin there; Iter was already outside M2, and the *why* is now a
    measured fact. Amendment § 9B pins the corpus-side obligation for D4 (true multi-
    candidate golden programs — only `wtn_choice_dup_two_entries` is genuinely 2-candidate
    in m2-det). Cone audit unchanged: `rocq check Timbda.Compile` prints exactly the 13
    pinned axioms, `Print Assumptions c_ret` is closed, and the kernel lane's strict
    single-axiom gate survived the CompCert-window test lane untouched.
17. (2026-11-27, probe p530 + increment D3) **The candidate-peek scheduler lands at the
    `chint` seam as a three-valued certificate over the compile algebra itself; its scope is
    exactly-one-site, and everything outside that scope stays trapped.** The five measured
    facts (docs/probes/p530/): (1) `true` = left arm, `false` = right at a resolved BrF -
    so the forcing bool decision 15 required is literally a direction; (2) `Choice Fail
    (Ret 1)` answers on BOTH arms (fail-as-zero IS a candidate) - the genuine pair, and the
    certificate REFUSES it: D1's trap pin `c_choice_traps` stands unchanged, now with a
    proof-shaped reason; (3) an arm whose test verdict is `CLoop`/`CTrap` is UNDECIDED, not
    "no candidate" - the three-valued `arm_verdict` is what keeps a shallow budget from
    certifying a wrong direction (measured boundary corner: certified left, fold too shallow
    - the verdict is `CLoop`, the budget law's own answer, never a wrong pick); (4) a hint
    handed to a multi-site program answers EVERY BrF - p530 measured the silent left-priority
    run the FoldCTree horn warns about - so the walker refuses two+-site programs and the
    materialized choice node (D4) is where multi-site gets its semantics; (5) both-stuck
    sites are vacuous (both answers identical, pinned as `c_choice_vacuous_agrees`).
    Ruling on shape: the certificate runs the SAME `compile` unhinted on each arm at the
    program budget - decision 15's kernel-side determinacy analysis with the guard rail
    intact (one bounded fold per arm, no whole-program normalization); the site walker is a
    depth-indexed pair run at `e_fuel p` (exact there, conservative below). `iterF`, the
    budget law, and the cone audit did not move. Remaining obligations named: per-site
    remaining-fuel peeks and multi-site hints move with D4's choice nodes; the general
    vacuous-site argument (arms terminating as the same SStuck data up to the fold verdict)
    stays a corner-level pin until a lane needs the lemma.
18. (2026-11-27, increment D4a) **The genuine value pair gets a CHOICE NODE, not a pick and
    not a trap - and the node's shape is the strategy's, verbatim, pinned where it is built.**
    `peek_result` gained a fourth ruling (`Pair`: both arms `AVVal`); `compile` dispatches it
    to `pair_result`, which runs the same unhinted fold on each arm, seats both values in
    fresh candidate temps (`xO xH`, `x1 xH` beside `lower_res = xH`), and emits the arbiter as
    the statement-level `Clight.Scall` with the pinned `Tfunction [tint64; tint64] Tvoid`
    signature (measured: Clight has no call EXPRESSION - `Evar` even carries its type
    argument). The ARBITER SPEC is stated at the node, not deferred: leftmost-candidate-present
    IS the observed value, written to `lower_res` - the `one`/`if` reading of the paper's combs -
    and pinned as measured deltas: `c_pair_node_shape`, `c_pair_node_flip` (flipping arms moves
    constants AND verdict together: the arbiter never reorders), `c_pair_node_lowfuel` (the
    pair materializes COMPLETE even at fuel 1, where the forced corner hit `CLoop` - the node
    IS the branch's compilation; the two arm folds are bounded, the node is O(1) per observer,
    exactly strategy sec. 5). Scope ruled by what the algebra can actually seat: BOTH ARMS
    END IN VALUE WRITES - a `Fail` arm ends `Sskip` (no constant for a candidate slot), so the
    fail-as-zero pair `Choice Fail (Ret 1)` REMAINS decision 15's trapped witness
    (`c_choice_traps` proof untouched) and its materialization waits for the fail-as-carrier
    ruling (named M3+ obligation). The same carrier question ruled the SITE's POSITION too
    (probe p531, docs/probes/p531/): the `Pair` dispatch is a whole-program replacement outside
    the fold — measured context-carried mis-emits (`Seq _ Fail` prefix at `SOk 1` where the
    kernel says `SFail`, `Seq _ (Ret 7)` where it says `SOk 7`, `TupE` losing tuple-building) —
    so `Pair` is a ROOT-SITE ruling: a non-root genuine pair TRAPS (four carriers pinned:
    Seq-fail, Seq-value, TupE, Block), the forced/vacuous rulings keep their context-carried
    fold-decided scope (the hint travels with the fold, terminal rule decides), and node
    emission INSIDE the fold joins the named M3 drawer with the multi-site hint queue. Budget
    law re-scoped honestly instead of quietly widened:
    the fold induction's exact 1/0 statement survives verbatim as `frag_bound_of_verdict` on
    every `compile_h` path; the citable `c_compile_frag_bound` becomes `1 \/ 3` because the
    peek's exactly-one-site scope admits at most ONE pair node per program - the counted-sum
    form for multi-observer programs is D4b/M3 territory. Every D3 corner re-pinned unchanged
    (forced value/flip, vacuous agreement, two-site refusal, low-fuel `CLoop`, Seq-nested).
    Cone: all three new lemmas print `Closed under the global context`; `Print Assumptions`
    sweep still the 13. Named debts unchanged from 17 plus: the Coq-side execution lemma for
    the node (arbiter extern entered into `ge0`, candidate temps in the env) is M4/M5 - in M2
    the node is observed through the clang leg (D4b golden pins).
19. (2026-11-27, increment D4b) **The golden test is a lane, and its evidence is triangulated:
    Coq pins what `compile` emits, clang says the rendering is real C, the run says the C behaves
    as the corners promise - and each leg can fail independently.** `coq/tests/GoldenCompile.v`
    holds the golden record (13 programs + 3 refusals, README table), the C renderer, and the
    whole translation unit as `golden_lines`; `checks.golden-compile` loads the record from the
    INSTALLED kernel (`Require Import TimbdaTests.GoldenCompile` - the driver re-checks the cone
    transitively), requires the rendered source byte-equal to `golden.c.expected`, compiles it
    `clang -std=c11 -Wall -Werror`, and pins the run's stdout.  Rulings: (a) the harness contract
    is part of the pin - globals for the binary-positive idents, `TIMBDA_NOTSET` sentinel because
    `SFail` and `SStuck` both emit `Sskip` (the C cannot distinguish them; the Coq verdicts do);
    the arbiter body in M2 IS the decision-18 spec (`res = c0`) and M4/M5 replaces the body, not
    the call sites; (b) Amendment B's obligation is met inside the golden table (G11/G12 true
    two-candidate programs, G13 the node complete at fuel 1) - the m2-det corpus stays the
    eval-side gate corpus it always was; (c) renderer facts measured on Rocq 9.1.1: string
    literals need `Open Scope string_scope`, quotes inside strings double (`""`), backslashes are
    literal, `Z.to_string`/`Nat.to_string` do not exist, `Z.to_nat` on a 64-bit value is an OOM
    (measured: killed at a 5 GiB scope), BinNums.Z has exactly Z0/Zpos/Zneg - the renderer works
    in binary `Z.leb/Z.div/Z.modulo/Z.eqb` with 20 fuel; (d) the gate chain is now NINE lanes
    (`golden-compile` joins; `coq-build.sh`'s artifact list catches up to 19, which also closes
    the unlogged D1 gap - Compile.vo/CompileTest.vo were gated in the kernel lane but missing
    from the tool's list); (e) **the display is part of the contract** - `golden_driver.v`
    must open `ListNotations` + `string_scope` IN THE DRIVER (measured: the Compute result
    prints through the notation scope of the file performing it; without the openings the
    same `golden_lines` dumped 323 KiB of raw `String.String`/`Ascii.Ascii` constructors and
    render.py correctly refused it - the first warm run FAILED CLOSED, no silent fallback;
    render.py's shape gates are the guard by design, and the drv now dumps its log evidence
    on every failure path).  **M2 closes with this increment** (sec. 5.0 closure block).
20. (2026-11-27) **One clang law: the pin table pins ONE LLVM/clang vintage across both
    toolchain corners - 23.1.0 - and CI asserts the EQUALITY, not just each side separately.**
    The wish that forced the measurement: "the Nix clang and the hermetic-llvm clang shall be
    the same version."  What the measurement found (all 2026-11-27): the project carried THREE
    clang vintages, one of them never logged - nixpkgs' default `llvmPackages` clang at the
    pinned rev is 21.1.8 (the D4b golden lane had been compiling with it), `llvmPackages_23`
    is 23.1.0 (`[formal.mlir_gen]`), and hermetic-llvm 0.8.27 pins 23.1.2.  Eliminations, not
    a menu:
    (a) align-at-23.1.2 is impossible: 23.1.2 never existed in nixpkgs - master bumped
    23.1.0 -> 23.1.3 (bac772ef57a2, 2026-10-06) and nixos-26.05 backported the same jump
    (d2ae523a695d); no rev evaluates clang 23.1.2, so no substitute exists.  Injecting the
    23.1.2 source into the pinned nixpkgs via its `llvmVersions` hook means building
    LLVM+clang from source inside a 5 GiB-guarded lane - refused by the memory regime
    (DESIGN-NOTES sec. 4.2 measure-and-refuse).  Vendor clang tarballs - refused by the
    provenance doctrine (every compiler here derives from a pinned source).
    (b) align-at-23.1.3-or-newer is impossible on the bazel side: the BCR `llvm` module tops
    out at 0.8.27 (measured: metadata.json version list), which pins 23.1.2.
    (c) align-at-22.x is refused by watch-out #1: the DCont fork vintage is 23.x-line MLIR.
    The 23.1-series intersection of the two registries is EXACTLY 23.1.0 - hermetic-llvm
    0.8.23's default (`bazel_compatibility >=7.7.0` covers the pinned bazel 9.3.2; 0.8.23's
    transitive pins are the versions our MODULE.bazel already declares).  So the BAZEL corner
    moves (0.8.27 -> 0.8.23; hermetic clang/MLIR rebuild at 23.1.0; the lane's committed,
    hash-bound evidence re-attested by one `bazel-lane.sh` run) and the NIX corner stays
    (llvmPackages_23 = 23.1.0 at the pinned nixpkgs rev, already substituted - the kernel
    lane's inputs are untouched, the 13-axiom cone untouched), while golden-compile drops
    `pkgs.clang` for `pkgs.llvmPackages_23.clang`: the 21.1.8 vintage leaves the chain
    entirely.  Enforcement joins the pin family: new pins entry [tooling.clang] =
    llvmPackages_23.clang 23.1.0 (auto-asserted by `checks.version-consistency` via
    `pinVersionEntries`) and pins.py's cross-entry check asserting
    [tooling.clang] == [hermetic_llvm].llvm_default_version == [formal.mlir_gen].  Named
    residual: at M-2, watch-out #1 moves the bazel MLIR to the DCont fork commit - a
    deliberate MLIR-only fork of the vintage, re-pinned by its own batch; the clang law then
    constrains the two CLANG corners (nix + hermetic toolchain), not the fork's MLIR APIs.
    The M-1..M2-era record stands: those increments ran 0.8.27/23.1.2, and sec. 13.10's
    "vintage pair" (23.1.0 vs 23.1.2) is closed by this batch.

21. (2026-12-16) **Coq-side hotfix increment for issues #2/#3 (measured by probe
    docs/probes/p533/): the choice-site scan carries THREE states, and every binder-walker
    slot callback uses the absolute cutoff the walker already computes.  Both fixed against
    the measurements, pinned in the gate corpus; the byte-pinned M2 evidence provably
    unmoved.**  Eliminations against measured facts:
    (a) #2, the carrier.  The defect is encoding: `option` gives "zero sites" and "refused
        (two collapsed)" and "truncated walk" the SAME value `None`, and `pick_site` then
        re-opens a collapsed refusal - three sites are the minimum that hides a `Many`
        (p533).  Two fix shapes measured against the probe: keep `option` and thread a
        collapse-flag through the walker - REFUSED: exactness stays a comment and a
        truncated walk stays inexpressible; a three-state carrier `NoSite | At | Many` with
        `Many` absorbing - ADOPTED: the walker's correctness becomes a lemma
        (`count_sites` + `scan_exact`: at depth `e_fuel p` the scan's verdict IS the site
        count), and refusal and truncation both answer `Many` - refusal, never a granted
        site.  `c_multi_site_peek_traps` states the unconditional refusal at the peek; the
        measured revival program is pinned green (`c_scan_three_sites_many`,
        `c_choice_three_sites_peek_traps`, `c_choice_three_sites_refused`: `compile p3 50
        = CTrap`, the verdict decision 17's contract demanded).  Decision 17's contract is
        unchanged - it was the spec the code failed; the fix makes the code answer to it.
    (b) #3, the arithmetic.  The documented convention (slot i at cutoff `d+i`,
        DESIGN-NOTES sec. 1) was RIGHT; four callbacks double-counted `d`, computing
        `2*d+i` at `d > 0`: `liftE`/`shrinkE` (Syntax.v), `closeE` (Semantics.v), `subE`
        (Rewriting.v - the FOURTH site, found by auditing every seeded walker, not from the
        issue report; it feeds `bodyToSlotV`/`promote_ok`).  The walkers are untouched:
        their counter IS the absolute cutoff - the convention `Checks.v`'s `allSlotsV`
        already implemented (which is why the checker, its G1 well-scopedness gate, and the
        `blocks_closed_*`/`slots_closed_*` attestations needed NO change).  Alternative
        REFUSED: re-seeding the walkers at 0 and keeping the callbacks' `+ d` - it would
        strand the walker's own argument (the entry cutoff IS what `d` carries), force every
        callback to rebuild `d` from its position, and leave the gate-pinned `allSlotsV`
        alone as the odd convention out.  Green pins: `coq/tests/KernelTest.v` family E -
        `closeE`/`liftE`/`shrinkE`/`subE` at `d=1`, the `d=0` control (the residue is
        CORRECTLY open - the reason the corpus missed the defect), the one-binder `closeV`
        capture, and the end-to-end denotations: `capture_program` evaluates to `SOk (VInt
        7)` and its `PAdd` wrapper to `SOk (VInt 15)`; at the pre-fix pin these measured
        the dangling `VVar 1` and `SStuck`.
    (c) Corpus honesty.  The M2 byte pins are unmoved, for a measured reason and not by
        hope: the golden-compile corpus contains no `Block` node at all (grep of
        GoldenCompile.v); at 0/1/2 choice sites the three-state scan agrees with the old
        verdicts arm-for-arm (the revival needs 3+ sites); and every corpus block walks at
        seed `d=0`, where old and new arithmetic compute the same function.  Verified by
        the full ten-lane chain re-run green on this increment (golden-compile,
        corpus-differential, kernel tests all unchanged verdicts).
    (d) Owned correction.  One counterparty pin of OURS (`p533_expected.v`'s `p533x_closeV`)
        pinned a two-lambda composition where the open residue is CORRECT behavior - the
        slot reference names a retained local binder; the draft never separated that shape
        from the defect.  Dated amendment in that file; the corrected one-binder claim is
        the family E pin.  The probe's defect confirmations stand unchanged - this is a
        correction of a counterparty expectation, not of a measurement.
    (e) Proof shape, a measured wall (rocq 9.1 at the kernel pin): neither the exactness
        lemmas nor the D4a pair bound may case-split the walker inline - `destruct` on the
        stuck Fixpoint APPLICATION `scan_sites (e_fuel p) p`, or on any name carrying its
        let-body even after `set`/`revert`, drills into the Fixpoint's structural argument:
        a 10-branch split on `p`, never the carrier's three constructors (a nested `[e1 e2]`
        intro pattern is separately rejected as a second disjunctive pattern).  The accepted
        shape quantifies the verdict as a hypothesis - `s = one_choice_site p ->`, unfold the
        consumer, `rewrite <- Hs in *`, pattern-free `destruct s` - and the main lemma
        consumes the helper at the raw verdict (`apply ... (one_choice_site p)`); a stuck
        MATCH-headed whnf (`peek_result`, `arm_sok_of`) is value-split-safe, which is why
        those destructs stayed inline.  `pair_result_frag_bound_of_site`'s header records
        the wall; the recipe was probe-verified against the pinned rocq end-to-end before
        transplant.  A second wall the same build measured: the ctrees `Eq` import
        transitively exports RelationAlgebra's KAT bracket `Notation "[ p ]" := (inj p)`
        (kat.v:26; its error carrier is `car (tst ?n)`, lattice.v:43), so an unpinned
        list literal at a transparent-Definition argument (`closeE 1 [VInt 7] ...`)
        elaborates as a KAT term, not a list - notation interpretation never unfolds
        `env` to see `list Val`; constructor positions (`TupE`, `Block`) resolve
        correctly, which is why no landed pin was affected.  Family E's env literals
        are scope-pinned `%list`; the KernelTest.v family header records the trap.
    Drawer note: the M3 hint/hint-queue ruling (decision 18) now starts from a scan that
    cannot re-open; the three-state carrier is also the shape the multi-observer (D4b/M3)
    "counted sum" generalization extends naturally - `count_sites` is already that count.
    #4/#5 (canonicalizer `zext`/Geq-Leq) stay open for the dialect-side increment, whose
    acceptance pins (`p533_expected`-style, C++) p533 already wrote.

23. (2026-12-16) **The M3 carrier + ordered-phrasing ruling (decision 21's drawer; M3 DoD's
    phrasing obligations (i)/(ii) land as rulings, with build residues pinned to their lanes):
    the three-state carrier IS the scan's truth and `count_sites` IS the count; the kernel stays
    bool-certified and bag-phrased with ordered claims on the printed side; `dotdot` is a named
    kernel-side divergence with a lowering-boundary conversion.**  Eliminations against measured
    facts:
    (a) Carrier (measured in the landed code, main@`73bdeabc`).  `site = NoSite | At | Many`;
        `count_sites` is a full additive counter (`Choice a b -> S (count_sites a + count_sites b)`);
        `scan_exact` already proves the carrier a three-way partition OF the count (`NoSite` <-> 0,
        `At` <-> 1, `Many` <-> >=2).  The D4b "counted sum" is therefore `count_sites` itself -
        no new carrier.  Alternative REFUSED: a saturating-nat carrier replacing the three states.
        It is a weaker duplicate of a pair `(site, count)` whose relation is already a landed
        lemma; `peek_result`'s measured arms consume only the partition (`NoSite`/`Many` -> Trap)
        and decision 17's contract needs nothing finer.  And at truncated depth it is not even a
        count: `Many` means ">= 2 within the walk to `e_fuel p`" - a whole-tree count under a
        depth bound is not what the walker computes, a subtlety already paid for in
        `scan_exact_aux`'s measured `S (sumE ...)` slack leg.
    (b) Ordered phrasing (M3 DoD (i)).  The kernel stays as measured: bool-certified
        determinacy (`peek_result` -> `arm_certify`; `compile_h` carries `hint : option bool`)
        and the bag algebra - decision 15's reading of the paper's own `⊍m` on unobserved
        contexts, unmodified.  The printed juxtaposition (CHOICE juxtaposes forks, lines
        517-518; SCHOICE line 1073 maps the source bar to the ORDERED `⧳m`) is ruled the canonical
        phrasing for SOURCE-side statements: when iter rows arrive, `RewIter*`/`RewSound_IterChoice`
        statements are written from the juxtaposed printed form (lane obligation, pinned at M3's
        first iter row; the ruling here decides which SIDE each claim lives on, not the proofs).
        The DoD's "ordered-side equivalence or carrier": ruled NOT-IN-THE-KERNEL today, eliminated
        against three measured facts.  (1) The vendored ctrees has no ordered machinery; its `≈`
        carries the collapse (`Br2_Commut_W` IS the collapse) and every M2 byte-pinned artifact
        passes through it (golden-compile).  (2) No kernel lane consumes an order-distinguishing
        claim today; the only measured order witnesses (`one{1|(1/0)}` = 1 vs `one{(1/0)|1}` =
        stuck, probe p532) are the ORACLE's match-first behavior - the kernel's own choice
        semantics is determinacy-certified (decision 17's pinned flips answer `1` at BOTH arm
        orders), a difference recorded by decision 17, not hidden.  (3) An ordered carrier built
        before a lane needs it unpins the M2 evidence for zero consumption.  Order-distinguishing
        claims stay printed-side probe/corner records.  If selection-boundary order is confirmed
        source semantics (Q-002, docs/VERSE-QUESTIONS.md), the extension point is the spec-pinned
        arbiter node (decision 18), and the ordered-side equivalence must be built or imported
        ctrees-side at the first lane that needs it.
    (c) DEV-21 (M3 DoD (ii)).  RULED: named kernel-side divergence.  The tuple stands - the
        kernel reads `PDotDot -> PRes (VTup (map VInt (seq_z a b)))`, inclusive on `hi` and empty
        when `lo > hi` (`seq_z_go`'s `Z.leb` guard; the corpus inclusivity pins), with
        span-sized fuel `|hi-lo| + 1` - and a lowering-boundary conversion obligation is pinned
        at M3's external-IR boundary: `dotdot` tuples convert to the printed-side enumeration
        where external programs arrive, not inside the kernel.  Re-materialisation as a
        kernel-side choice REFUSED, measured: `PRes : Val -> PrimResult` (Syntax.v:347) TYPES the
        whole prim table out of choice - a choice-valued prim retypes `PrimResult`, every
        `primTotalIsResult`/RewPrim guard, `Lower.v`'s value lowering, and `det_struct`'s
        determinate admission of `PDotDot` (corpus det pins `dotdot_zero_start`,
        `dotdot_negative_span` included); and even re-materialised the kernel's only choice node
        is the bagged br2 - the wrong operator against the printed bars (`⧳m`), so it would match
        neither the printed rule nor the oracle's flat enumeration: the arity divergence IS the
        measured defect, and re-materialisation changes the operator instead of answering it.
        The divergence's cost today is zero and measured: no golden or corpus program uses
        dotdot/iter syntax (checked 2026-11-27 at `GoldenCompile.v`, re-checked 2026-12-16).
        Questions owed to the Verse team, drafted at docs/VERSE-QUESTIONS.md: Q-001 (arity mode -
        flattened choice enumeration vs the single tuple; and whether a span/magnitude bound on
        eager enumeration is intended - this repo's standing answer: verifier-side span bound,
        DEV-20 family) and Q-002 (selection-boundary arm order: oracle match-first vs kernel
        determinacy certification - SCHOICE's `⧳m` mapping makes source-side order load-bearing).
    (d) Scheduling.  The `timbda-opt` driver (TOOLING T-006; its absence is why `prim-fold.mlir`
        skipped and why #4/#5 evaded every gate - decision 22) is ruled INTO M3 lane work with its
        pinned acceptance list (timbda-aware opt binary exposing `--canonicalize`, dialect +
        canonicalization patterns registered; gate lane sets `TIMBDA_OPT`; lit CHECKs pinned from
        corpus evidence; the 14 `timbda_canonicalization_test` pins re-expressed as FileCheck as
        the regression seed).
    Residues, each pinned to a lane so nothing falls: juxtaposed-shape `RewIter*` statements at
    the first iter row; the boundary conversion at external IR; Q-001/Q-002 answers before the
    M3 lowering claims are called complete.  M2 byte pins untouched by this ruling (Coq and
    dialect code unchanged; docs-only increment).

24. (2026-12-17) **The `timbda-opt` driver lands (T-006 acceptance list, item (b) amended with
    reasons): a minimal dialect-owned opt binary, and its lit pins run hermetically in the bazel
    lane - the last honest-skip of the canonicalizer now has a real execution home.**  Eliminations
    against measured facts:
    (a) Driver shape.  A hand-rolled minimal driver (`dialect/timbda_opt.cpp`, cc_binary
        `//dialect:timbda_opt`), not an mlir-opt clone: measured from the pinned `mlir-opt.cpp`/
        `MlirOptMain.cpp`, mlir-opt's whole-tool flag surface is `registerAllPasses()` +
        `registerAllDialects()` + the global PassRegistry pipeline parser - a timbda tool importing
        that would accept any dialect and advertise every pass.  What the binary does instead:
        register `timbda` + `func` only, parse-and-verify, run `--canonicalize` as exactly
        `populateTimbdaCanonicalization` (the 23 generated DRR rewriters) under the greedy driver to
        fixpoint, re-verify, print.  Unregistered dialect = parse error.  It exercises the same
        driver the canonicalizer pass runs - the identical fold the unit lane attests.
    (b) Lit-runner placement (the acceptance amendment).  The literal acceptance ("the gate lane
        sets TIMBDA_OPT; the REQUIRES stops skipping") lives on the nix llvm-lit side; the binary
        lives on the bazel side.  Two literal readings refused, both measured: nix-side compilation
        of the dialect would make nix build the very artifact decision 9 says nix consumes only
        prebuilt - against its own LLVM vintage (23.1.2 vs the hermetic 23.1.0 pin), an unattested
        second compiler pass; committing a ~100 MB static MLIR binary for llvm-lit to find is repo
        pollution the hash binding cannot launder.  ACCEPTED: `//dialect:canonicalize_lit_test`
        (rules_shell sh_test; `timbda_opt` + `@llvm-project//llvm:FileCheck` + the lit file as
        data - all hermetic-hermetic) executes prim-fold.mlir's RUN line inside `bazel-lane.sh`;
        `checks.bazel-native-tests` now requires both pin lanes PASSED by name (anti-vacuity) and
        the status hash block covers the lit file + the test script.  `checks.dialect-lit-tests`
        keeps its `REQUIRES: timbda-opt` skip - the file's header now points at where the verdicts
        actually run.
    (c) The lit pins (acceptance (c): the 14 unit pins as FileCheck).  `tests/lit/canonicalize/
        prim-fold.mlir` rewritten: 14 wrapped functions, verdicts re-expressed from the kernel
        table (unit-lane authority; the Coq-pinned floor-div quadrants included), print spellings
        OBSERVED from the driver (signed decimal at this pin; folded-away operand literals vanish -
        the `Pure`-chain erasure measured in landing 2 is the driver's real behavior), each section
        `CHECK-LABEL` + verdict op + `CHECK-NOT: timbda.prim`.  All 14 PASSED through the binary on
        this build.  The M2-era "pinned from evidence, not invented" TODO is discharged.
    (d) Walls measured (recorded at the code, all fixed in place): bazel 9.3.2 removed native
        `cc_binary`/`sh_test` (explicit `load()`s; `rules_shell` resolved from the existing module
        graph - MODULE.bazel untouched); glibc `mathcalls.h` declares `canonicalize` (variable
        renamed `runCanonicalize`; the CLI flag stays `--canonicalize`); `verifyModule` gone at this
        pin (`mlir::verify`); strict file anchor - 14 top-level funcs need an explicit `module {`.
    Net: the T-006 ledger entry is closed as LANDED; the dialect-side gate blind spot that let
    #4/#5 through (decision 22) now has three attested execution layers - unit test, driver+lit in
    the bazel lane, and the hash-bound status consumed by the nix gate.

22. (2026-12-16) **Dialect-side hotfix increment for issues #4/#5 (measured by probe
    docs/probes/p533/): the Z mirror reads SIGNED, the Geq/Leq arms are direct
    transcriptions, and the canonicalizer finally has an executable lane - which found a
    third defect the moment it ran.**  Eliminations against measured facts:
    (a) #4, the sign.  `zOf` was `zext`: an `APIntAttr` of width w < 128 carries two's-
        complement bits, and `zext` read them non-negative - p533 measured `add[7,-2]`
        misfold to 18446744073709551621 (= 2^64 + 5; the true sum 5 visible in the low
        bits).  Kernel `VInt` is Z, so `sext` is the Z reading - ADOPTED.  `sextOrTrunc`
        REFUSED: it answers a wider-than-mirror literal by silently truncating what
        DEV-20 records as a *refusal* (dated amendment in DESIGN-NOTES sec. 10; the
        materialisation-bound obligation there is owed, unchanged).
    (b) #5, the swap.  The Geq/Leq arms of `prim_total` carried a `!` on each `ltZ` leg -
        each arm answering the OTHER relation; strict pairs flipped (geq[3,2] failed where
        the kernel answers `PRes 3`), equal pairs survived only via the eqb leg.  Fix:
        delete both `!`, making the arms literal transcriptions of Syntax.v 354-357.  The
        Gt/Lt arms were already direct transcriptions and stand untouched - as the probe
        confirmed them - and the Fig. 10 `RewGt1/RewGt2` guards are Gt-pair row guards,
        not the fold's comparison arms; untouched too.  The defect was confined exactly as
        measured.
    (c) The executable lane.  `dialect/timbda_canonicalization_test.cpp` (cc_test
        `//dialect:timbda_canonicalization_test`, joined to `bazel-lane.sh`'s target list
        and status `build_targets`, so the bazel-native-tests gate lane runs it): 14 pins
        driving the REAL generated fold - `populateTimbdaCanonicalization` (= `populate-
        WithGenerated`, the 23 DRR rewriters) under `applyPatternsGreedily` - at i8/i64,
        verdict-for-verdict against the kernel table (`prim_total`, Syntax.v 352-357) up
        to and including the gate-pinned Coq div quadrants (`c_prim_div_floor_negq/
        negp`: `Z.div 7 (-2) = VInt (-4)` measured by Compile.v reflexivity - authority
        read from the kernel, not from arithmetic folklore).  Verdicts read from the
        defining OP behind a stable wrapper (IntOp/FailOp/stuck-PrimOp, `getSExtValue`),
        never from attribute PRINTING, which is sign-ambiguous (the probe printed the
        128-bit two's-complement).  Wrapper frame is load-bearing: every timbda value op
        is `Pure` (Timbda.td:120-123) and the greedy driver erases trivially-dead chains
        - a bare-module wrapper vanished root-to-leaf, fold and all (measured); the pins
        sit inside `func.func @main ... return %w`.
    (d) Running the fold found more (each fixed in place, each recorded where it bit).
        First fold, first crash: `makeIntValue`'s grow-don't-truncate ladder chose the
        type by value-fit but never resized the `APInt`, and this MLIR pin asserts
        APInt-width == type-width in `IntegerAttr::get` - a latent defect reachable only
        at runtime, and no lane had ever run the fold; that is decision 21's "why the
        gate misses #4/#5" proving itself.  Fix: exact `zextOrTrunc` under the ladder's
        own fit tests plus an explicit assert, keeping DEV-20's wider-than-mirror refusal
        a crash.  Three notation walls measured on the way (pinned in the test header):
        `parseSourceString` yields `OwningOpRef<Operation *>` (no `OwningModuleRef`);
        custom assembly formats take no SSA type annotation (the single `!timbda.value`
        result is ODS-inferrable; a trailing `: !timbda.value` is a parse error) and the
        prim enum wants its bare case mnemonic (`#timbda<prim add>` is the generic-form
        spelling); a failed expectation in OUR first draft (`add[7,-2] = 15` - the Coq-
        side `capture_add` wrapper value, not the kernel's answer `5`) was refused by the
        lane exactly as designed: the lane has teeth.
    (e) Ledger and honesty.  `timbda-opt` driver: TOOLING T-006, NOT declined, with the
        acceptance list pinned (opt binary exposing `--canonicalize`; lit CHECKs pinned
        from corpus evidence; FileCheck re-expression of these 14 pins as the regression
        seed).  `prim-fold.mlir` keeps its honest skip with a dated amendment pointing at
        the new lane.  Coq-side byte pins untouched: no `.td` changed, so the tblgen-
        golden artifacts are byte-identical by construction; the Coq tree untouched by
        this increment.  `p533_cxx.cpp` stays the defect record at `a6532be0`; the
        in-repo cc_test supersedes it as the live executable check.

25. (2026-12-17) **M3's first iter-row increment (probe docs/probes/p534/): the
    juxtaposed soundness statements compile, and the bind/br2 corner the M0-era note
    flagged for "up-to-bind coinduction" turns out to be a rewriting-machinery wall on
    the right-context rows - closed kernel-side by apply-based interchange lemmas.**
    Eliminations against measured facts:
    (a) The interchange `br2 t u >>= k ≅ br2 (t >>= k) (u >>= k)` proved on all three
        planes: raw transitions at `~`; at `≅` by ORDINARY equ coinduction (`coinduction
        S CIH; constructor; intros x; destruct x; cbn; reflexivity`) - SUPERSEDING the
        Denotation.v corner note's "needs ctrees' up-to-bind coinduction" claim: the note
        correctly measured that reflexivity cannot close the funext gap under the bool
        binder, but the equ gfp closes it; at `≈` by transport (`equ_wbisim_subrelation`).
        `Bind_Br2_Dist_E`/`Bind_Br2_Dist_W` land in Denotation.v; the axiom cost is the
        single `Eqdep.Eq_rect_eq.eq_rect_eq` the kernel already carried.
    (b) The DOUBLE-BIND form `br2 t u >>= k >>= l ≅ br2 (t >>= k >>= l) (u >>= k >>= l)`
        (`Bind_Br2_Dist2_E`, kept probe-side this increment) is the shape the juxtaposed
        RIGHT-context rows present after denE-normalization: a single `apply` discharges
        `k = HC_SeqR` and `k = HC_EqR` (fuel `S^4 f`/`S^5 f`, `e1`/`e2` fuel-aligned).
        The earlier "HC_EqR wall" (`setoid_rewrite bind_bind` -> UNDEFINED EVARS under the
        branch2 binder; plain `rewrite` finds no subterm there) was the REWRITING route's
        wall, not the row's: the pinned ctrees carries no br2 congruence at equ/≈ (Search:
        the `~`-algebra only), so no in-goal rewrite under a branch2 child works for ANY
        lemma - ≈-carrying ones included (c29) - and `apply`-based lemmas are the route.
    (c) Kernel landing: `RewSound_IterChoice` (hole row, `slots = nil`, fuel `S^3 f`/
        `S^4 f` measured) in Denotation.v.  Dialect IterChoice status `deferred` ->
        `partial` with `soundLemmas = ["RewSound_IterChoice"]`; the audit vocabulary gains
        the `partial` semantics (kernel lemma proven at the row's USED instantiations only;
        lemma count allowed {1,2}, enforced in tblgen-rocq, rules-audit, rules-coqctor) and
        the counts move to 15 discharged / 3 partial / 17 deferred.  DRR-obligation scope
        made explicit (RULES-AUDIT § 2): discharged/partial rows owe a stock-DRR pattern
        only if the lowering corpus fires them (`selected = 1`) or they lack the audit-only
        tag - IterChoice is exempt by scope (selected 0; its `leftChoiceFreeC` guard is
        outside the DRR-expressible pattern language, recorded as an observation).  The
        bazel-lane source-hash pin re-issued for the edited `TimbdaRules.td` (gate caught
        the stale pin, regenerate flow green); the DRR evidence `TimbdaCanonicalization.
        cpp.inc` stayed byte-identical, confirming the `.td` edit moved audit metadata
        only, not the pattern surface.
    (d) Walls recorded honestly (stated with `Abort`, nothing claimed): the VALUE-prefix
        left rows (`k = HC_SeqL/HC_EqL` with `c2`) flatten their LHS to the hole-row shape
        by ROOT rewrites in the measured order `probe_cbn; cbn [c2]; rewrite bind_bind;
        rewrite bind_sret_l` (reverse order is a no-op - c27), but the candidates re-run
        the prefix per branch with DIFFERENT continuations inside the branch2 children - a
        congruence wall.  The `Glob`-prefix row is the pull-up shape `X >>= (fun v => br2
        (a v) (b v)) ≈ br2 (X >>= a) (X >>= b)` with no peel at all; naive wbisim
        coinduction stalls on lag pairs.  General `slots`: Some arm closes, None arm is
        true at ≈ but FALSE at ≅ (Br head vs value head).  The corner (RULES-AUDIT § 4)
        stays open with candidate repair `bind_chain_gen` (WBisim.v:574 / SBisim.v:432).
    (e) Machine discipline: the blind `setoid_rewrite bind_sret_l` peel was killed at 75
        CPU-minutes / 3.7 GB (c21); the bounded rerun returns `Error: Timeout!` (c25,
        `Timeout 300`).  After that, wall probes were single-shot or Timeout-bounded with
        `Show` checkpoints - and the ordered peels (c30) showed the LHS half was closable
        all along.  M3 DoD (i)'s first iter-row landing stands; kernel-side iter work is
        unblocked; Q-001/Q-002 (docs/VERSE-QUESTIONS.md) remain owed by the Verse side
        before M3 lowering claims complete.

26. (2026-12-17) **T8 step 1 - the Fig. 13 rows join the evaluator (probe
    docs/probes/p535/): a CtxC decomposition matcher makes all five iter rows
    selectable; selection is recorded as strategy, not licensed as proof.**
    Chosen over the decision-18 hint-queue drawer because decision 25's juxtaposed
    statements pin the RHS forms this arm applies; the drawer stays queued.
    (a) Kernel: `decompCs`/`first_fail`/`first_choice`/`iter_direct`/`iter_redex` in
        Eval.v + one `Iter ic (Block slots body) cont` arm in `head_redex` before
        the catch-all.  Every contractum is the ctor's own RHS verbatim (RewRules.v);
        the draft wrapper measured landing-exact (14 cases, hand-verified against the
        installed kernel before landing).  Strategy facts, each measured (p535 c1-c13,
        pinned in KernelTest.v section D3): ctor-order decomposition (`Block` is not a
        leg); IterFail-before-IterChoice on `Seq (Choice ...) Fail` - output-neutral
        at `≈` because the candidates collapse by `Br2_Idem_W`; guard refusal ends
        the search at `HC_AppR`, a SeqL refusal falls through to the SeqR cut (guard
        *search*, no reopening of shallower cuts); the juxtaposed `block{b}` candidates
        do NOT re-fire at fuel 2 (loop re-entry belongs to the deferred iter
        semantics, not to a row sequence); `IIf` is comb-pinned while `IAll`/`IFor`
        read a delay body as a value.
    (b) Selection arithmetic (dialect flip, ranks 20-24, ctor order): `selected_rows`
        19 -> 24 of 27; never-selected tags 8 -> 3 (Gc1/HpAlpha/LamAlpha); selected
        ctor rows 26 -> 31; the five iter STATUS cells stay deferred (IterChoice
        partial) - the flip is selection-only, exactly the posture RULES-AUDIT § 1's
        "selected vs discharged" note already records for the Fig. 8 rows.
        `rules-audit.py`'s DRR-coverage scope was tightened the honest way in the same
        landing: a discharged/partial row selected but patternless is exempt only when
        its pdll lane is EXPLICITLY registered (`pattern = "pdll"`), which is the fact
        the 2026-12-17 IterChoice note already stated - the gate caught the gap before
        the scope edit, and the DRR evidence `TimbdaCanonicalization.cpp.inc` is
        untouched (pattern surface unchanged).
    (c) Corpus amendments (dated, expectations measured against the landed kernel,
        not from its output post hoc): m0 `iter_all_shape_fires` (was
        `..._matches_but_deferred` - `head r_iterall`, cons contractum pinned,
        singleton bag), `iter_rows_need_block_body` (was `iter_rows_never_selected` -
        survives on the structural reason: a bare-`ret` body matches no arm),
        `iter_ifor_fires` in m2 (was `iter_ifor_absent` - cons2 contractum with the
        ctor's fresh `None` slot; the M2-side claim survives on the checker plane:
        `det_check` still rejects the Iter node at G2, `iter_ifor_absent_det` still
        proves false).  ChecksTest.v mirrors the new pins (10 norm + 8 bag).
        `ChecksTest` Group F, `Checks.v` G2's note, `tools/corpus/README.md` sec. 5/8
        and `DESIGN-NOTES.md` sec. 8/9 carry dated amendments; the corpus-as-regression-
        net design worked as designed: the OLD pins contradict the flipped kernel
        (measured directly with the landed arms), and each stale claim was rewritten
        to its surviving reason rather than deleted.
    (d) Audit/toolchain: generated artifacts re-emitted (RuleAst.v `selected_rows` 24;
        RewRules.v/CheckerManifest.v byte-identical - selection rides the AST group,
        not the ctor emission); `rules-audit.py` counts 24/27/3 + 31 ctor rows;
        `rules-coqctor.py` rank-derived check agrees; the bazel-lane source-hash pin
        re-issued for the `.td` edit (audit-metadata + selection only; tags
        `never-fired:M3` -> `fired:M3`).  No extraction-surface change: the matcher
        adds functions, not constructors, so the `.mli` compile gate is untouched.
    (e) Queued next (unchanged queue, with two facts learned here): the work-queue
        scheduler (T8 step 2) needs to interleave with the iter arm - a `Choice` under
        the kernel still does NOT split under normalization, and `cand_bag` on the new
        normal forms is a singleton catch-all/open-leaf, so no candidate growth is
        claimed anywhere in this increment; `bind_chain_gen` (WBisim.v:574/SBisim.v:432)
        requires BOTH sides bind-headed with raw-wbisimilar heads, so the pull-up
        corner (decision 25(d)) needs its own chain closure; `RewSound_IterAll`/`IterFor`
        and the dotdot/iter-semantics re-entry remain M3 work.
27. (2026-12-18) **The four unproven iter rows go sound AT THEIR FIRING INSTANCES
    (probe docs/probes/p536/): eight instance lemmas in Denotation.v; the rows land
    partial, with two firing families ruled WALL - the soundness vocabulary narrows,
    the matcher does not gain a guard.**
    Measurement-first against the semantics the rows are checked with (`denE`'s Iter
    arm shares the Iter level's fuel with body AND continuation; `iter_step`: IAll
    conses once - `prim_total PCons [body-value; cont-value]`, a value only when the
    continuation value is a `VTup`; IFor applies the body value to `()` via
    `apply_c`; IIf reads the delay body with the replacement reading; a `None`-slot
    `Block` is `SStuck`, decision 3).  A 50-case fuel-pair sweep was run to WALL
    (each peel over an opaque continuation is expensive; the sweep timed out,
    recorded honestly), then end-state traces showed what the peel leaves on each
    side, and only measured closures were landed, at measured fuel pairs (never
    arithmetic):
    (a) `RewSound_IterFail` (HC_Hole, S^3/S^2), `_Seq` (HC_SeqR, S^4/S^3), `_Eq`
        (HC_EqL with a valued sibling, S^4/S^3) - comb general, slots nil,
        continuation general; `RewSound_IterAll` (`Ret w`, S^4/S^5), `_Glob`
        (S^4/S^5), `_Delay` (delay body + `Ret w`, S^4/S^5); `RewSound_IterIf` at a
        literal-delay body (`is_lit_val v`, S^3/S^3 - the pinned
        `iter_if_delay_shape` shape); `RewSound_IterFor` at a literal body (S^3/S^1,
        continuation general - sound VACUOUSLY: neither side ever reads the
        continuation).  Dialect: four rows deferred -> partial (audit split now
        15/7/13; `rules-audit.py`, `rules-coqctor.py` and the tblgen-rocq status
        rule each gained the dated 3-lemma-family allowance for partial rows;
        qualified instance suffixes map to their base ctor row in all three lanes).
    (b) Two firing families are measured NOT denotation-preserving and ruled as
        walls, not repairs (eliminations, each against a measured head):
        (i) IterFail at HC_EqL with an open-`None`-slot sibling - the body's
        denotation is `SStuck` (probe obs E1-E3), the HC_EqL leg is the ONLY
        decomposition and the matcher fires (KernelTest
        `iter_fail_stuck_sibling_wall`), the contractum is the continuation.
        Eliminated: a matcher guard (the evaluator would have to decide
        non-termination semantically, against decision 26's decomposition facts);
        dropping the firing (the valued-sibling instances are exactly what the
        discharged lemmas use).  Ruled: firing legal (legality = pattern-matching),
        soundness stated at the valued-sibling instance only.
        (ii) IterFor at a `VLam` body - lhs is the cons of the applied body
        (`Some (SOk (VTup [VInt 3]))`) vs the stuck `exists x{}` contractum
        (`Some SStuck`); firing pinned as `iter_for_lam_body_wall`.  Eliminated:
        changing `iter_step` (the apply-then-cons reading is the measured kernel
        semantics the corpus pins); claiming the row sound generally.  Ruled: the
        contractum is the LOWERING shape - only the dotdot/external-IR increment
        gives the x slot a value - so the row's vocabulary stays the literal body
        until then; this is exactly the C4/C1 boundary (decision 3) corner.
    (c) Measured WALLs that keep the rows partial (recorded in the probe README,
        none claimed): general `slots` everywhere; the opaque-continuation IterAll
        form (after peeling, the sides' `prim_total` pattern matrices merge against
        DIFFERENT stuck values - lhs the continuation value, rhs the whole pair
        tuple: structural, not fuel); IterIf at a non-literal delay body (`closeV`
        recurses into `VDelay`, so `iter_step` reads `closeE 0 rho e1` while the
        contractum reads `e1` - closing it needs the closure identity
        `closeE 0 nil e = e`, a mutual Val/Expr induction no generated `_ind`
        scheme supplies; probe measurements with an admitted helper show the goal
        closes WITH that identity: a plumbing gap, not an obstruction).
    (d) Facts banked for the queue: `denE rho e 0 = sret SStuck` and `iter_step`
        at fuel 0 make the minimum pairs structural (body chains must see
        S-headed fuel); the cons-at-tuple reading of `prim_total PCons` is what
        the dotdot lowering must agree with; the work-queue scheduler (T8 step 2)
        remains next in the queue, untouched by this increment.
28. (2026-12-18) **The work-queue scheduler lands at T8 step 2: `eval_run` runs the
    candidate set as data in `Eval.v` (probe docs/probes/p537/); the queue agrees
    with the pinned bags on every measured indeterminate shape and on the
    head-stuck corpus shapes.**
    (a) Shape: a list queue of lanes; every tick maps over every lane, so a live
        lane steps in every tick and no candidate starves - fairness by
        construction (pin `queue_fairness_keeps_stuck_lane`: the stuck `Glob`
        lane is kept while the live lane advances).  A fired Choice contractum
        joins the queue as two lanes; a lane with no reachable step closes
        through `cand_bag`, whose leaves carry the decision-3 readings
        (valued-slot blocks split through their heap - pin
        `queue_valued_block_carries_heap`).  After the closing pass the output
        has no top-level Choice node (`sched_is_leaf`, `eval_run_is_leaf` -
        Gallina-only, `Closed under the global context`).  At queue state k the
        lane-step descent budget is k: head-only at k = 1, a depth-d redex at
        k >= d + 1, uniform across lanes - the kernel's uniform-fuel idiom.
    (b) Recursion-shape fact (probe p537a): mutual Structural recursion with a
        nested list leg is rejected by the guard checker - the product guard
        answers "principal argument equal to x instead of xs" for the lane
        search, and a textbook tree/forest size function fails identically.
        `step_any_f`/`step_es_f` follow the kernel's fuel-shared mutual idiom
        (the `closeV`/`closeE` and `denE`/`iter_step`/`denE_tup` precedents,
        Semantics.v).
    (c) Measured relations (probes p537b/c; KernelTest family E pins):
        `eval_run fuel e = cand_bag (norm fuel e)` holds exactly at the HC_Hole
        IterChoice fork (2 candidates), at the guard-search SeqR nested fork (4 -
        the full candidate matrix), on `e_oo_blocks_fwd` and on the
        `iter_ifor_fires` term.  On determinate spine terms the queue collapses
        (`eval_run 24 e_oo_left = Ret 8`) where the corpus norm pins keep the
        `Seq` spine: the head is re-checked after every fire, and norm never
        re-checks a descended spine (its descent charges fuel).  The collapsed
        candidate is the T4_sem single-candidate shape
        `denote e (e_fuel e + k) ~ sret (SOk v)`; both readings are pinned and
        no corpus bag pin moved.
    (d) Decision 26(e)'s interleave fact measured: the queue fires each head
        table row at most once per lane visit - the head table has no loop row,
        and iter-loop re-entry stays the denotation's `iter_step` reading
        (measured since p535).  Decision 27's WALL instances survive the queue
        as retained candidates: the stuck-sibling IterFail firing lands on its
        continuation candidate; the IterFor `VLam` firing keeps its stuck
        `exists x{}` contractum.
    (e) T8's adequacy statement (candidate_set (eval_run e) = candidate_set
        (sem e), Wbisim against the ctrees denotation, sec. 3 item 8) remains
        open: the scheduler lands measurement-pinned, no general bridge lemma.
        Queue unchanged after: the dotdot external-IR boundary (DEV-21 residue;
        decision 27(d)'s cons-at-tuple reading), the decision-18 hint-queue
        drawer, the pull-up corner (`bind_chain_gen` needs both sides
        bind-headed), the `closeE_nil` closure-identity plumbing (`Function`
        mutual definitions as the candidate repair), and the ordered-choice
        obligations (RULES-AUDIT sec. 4 follow-up).
29. (2026-12-18) **T8 step 3 bridges `eval_run` to the ctrees denotation as
    candidate trees: `Denotation.v` `cand_tree` plus four MEASURED bridge
    instances (probe docs/probes/p538/); the general adequacy statement stays
    open.**
    (a) Queue-side decomposition (Eval.v): `sched_append` (the queue is
        homomorphic over append - every lane gets the same per-tick budget
        wherever it sits), `eval_run_ret` (value lanes are inert candidates at
        every fuel), `cand_bag_choice`, and the honest head-choice split
        `eval_run_choice_down : eval_run (S f) (Choice a b) = eval_run f a ++
        eval_run f b` - fuel-DECREASING, the exact mirror of `Denote_Choice`'s
        arms sitting one fuel below the Choice node.  The fuel-preserving
        variant is FALSE, pinned both directions
        (`choice_down_measured_left/right`: the fuel-1 head-choice run keeps a
        steppable lane un-stepped; `eval_run 1` of the same lane fires it).
    (b) Denotation-side reading: `cand_tree` folds a queue list into a ctrees
        candidate set - br2 nodes (the node `Denote_Choice` produces), leaves
        `denE nil e lf`, nil = `sret SFail` (fail-as-zero, T2).  Bridges, each
        with queue/denote/leaf fuels pinned by computation (vm_compute queues,
        Wbisim `≈` denotations, axiom = the corpus-wide Eqdep transport):
        `Bridge_Choice2` (general values, queue 2 / leaf 1), `Bridge_Fair6`
        (the p537 fairness witness: queue 4 / denote 6 / leaf 5 - at denote
        fuel 5 the add arm is still stuck), `Bridge_App5` (the determinate
        prim candidate at the exact S^5 budget), `Bridge_Seq6` (two-lane Seq,
        both arms exactly at 5; the arm normalization measured 146 s).
    (c) Machinery facts: ctrees registers no Proper instance for br2 at
        wbisim or equ (setoid rewriting under a br2 goal fails twice with
        UNDEFINED EVARS; searched `Proper (equ eq ==> ?r ==> ?r) br2`) - the
        gap closes with `br2_congr_r_E`, a final-chain coinduction whose
        related-arm obligation discharges through the Coinduction library's
        `sub_gfp_Chain` (every gfp is a subrelation of every chain element);
        arms normalize in isolated equ-level goals (`t1_eq`: the `t1_norm`
        peel loop without the transport).  Leibniz (`=`) rewrites need no
        Proper instances - only relation-level rewrites hit the wall.  The
        ctrees stack exports KAT bracket notations: an unconstrained
        `[ ... ]` under `ctree_scope` is hijacked ("Ret v expected car (tst
        ?n)"); pinned candidate lists spell `x :: @nil Expr` (KernelTest's
        singleton idiom).
    (d) The normalization budget wall (measured): `kernel_cbn` on a prim App
        explodes once the arm fuel exceeds the exact S^5 budget - arm at 5:
        16 s; arms at 6, 7, 8: no completion in 60-120 s, `prim_total`-folded
        variant included; the fuel-24 oo-spine ≈ normalization has no
        completion in 150 s.  That is the measured reason RewSound_Prim2
        demands exact-budget arms.  Consequences: the three-layer oo-spine
        bridge is open at its first aligning fuel (7 - the sub arm sits at 6,
        beyond the wall); at fuel 6 the two readings genuinely disagree (queue
        `[Ret (VInt 8)]` where the uniform-fuel denotation answers `sret
        SStuck` - pinned in the probe).  Mid-loop iter candidates stay the
        named wall: no fuel alignment found (carried from p537).
        (2026-12-19 dated amendment, decision 32: narrowed - the alignment
        exists on the pinned shapes; `Bridge_IterHC/HC6/IterLoop` land.)
    (e) Reading update for the open adequacy claim: `candidate_set (sem e)` on
        the ctrees side must mean the OBSERVATION candidates - the values a
        `Seq` discards are not queue candidates (the fuel-6 spine divergence
        is exactly that), so the eventual general bridge filters bag candidates
        at discarded positions; the fuel-transfer side condition now has a
        measured shape: per-instance budgets, exact prim budget per arm.
        Queue otherwise unchanged after decision 28(e).
    (f) (2026-12-19 dated amendment, probe docs/probes/p539/, decision 30.)
        The (d) wall is a normalization-budget artifact, not a structural
        fuel fact.  The plain equ peel of the arm at fuel 6 completes: 645 s
        measured 2026-12-18 (raw log lost in the 2026-12-19 server restart),
        re-established 2026-12-19 at 980 s under memory load (a 900 s
        attempt just missed).  Cost grows ~x4-5 per fuel unit (16 s at 5,
        146 s / 365 s at the seq2@6 net, 645 s / 980 s at the arm at 6);
        the mechanism is cbn match-duplication on concrete-fuel nets
        (delta-list bisection in the probe: `cbn [denE]` alone ~1 s on the
        fuel-6 arm goal, adding `denE_tup`/`apply_c` stops completing).  With
        the chain architecture of decision 30 the same fuel-6 arm fact and
        the fuel-7 spine bridge land in ms-class proofs: the open spine item
        of (d) is CLOSED by `Bridge_Spine7`; the fuel-6 queue/denotation
        divergence pinned in (d) stands unchanged; the general adequacy claim
        and the mid-loop iter wall stay open as stated.

30. (2026-12-19) **T8 step 3 closes at the three-layer oo-spine (`Bridge_
    Spine7`, fuel 7): bridges are assembled from rows, not fresh
    normalizations; the proof-cost budget rule is adopted.**
    (a) Architecture (probe docs/probes/p539/).  No bridge-layer fact closes
        by a fresh concrete-fuel normalization any more (decision 29(f)).
        The chain: `Denote_Seq_E` (symbolic-fuel step lemma, the
        `Denote_Choice` pattern, ms-class) peels the spine; every prim arm
        rewrites on `Denote_Prim2_E` - ONE equ companion of the landed
        `RewSound_Prim2` row, proved once at symbolic fuel and covering every
        2-ary prim including PAdd - at its exact budget (add/mul at S^5 0,
        sub at S^5 1); `prim_app` unfolds definitionally to the arm shape so
        `change` lands arms on the row's left side; `denE_ret_closeE` and the
        vm_compute prim pins (`prim_total_PAdd_5/PMul_20/PSub_8`) close the
        Ret heads and the arithmetic.  Interleaving law (measured): `rewrite`
        does not reach `denE` occurrences inside continuation lambdas
        ("Nothing to rewrite"), so each peel (`bind_sret_l` + beta/iota via
        `cbn [sret]`) must expose the next arm at the head before rewriting
        it; a naive arm-rewrite-then-normalize order was tried and died in
        the fuel-6 net wall (90 s kills, probe transcripts).
    (b) Landing: `coq/Denotation.v` fast block + `oo_spine`, `oo7_queue`
        (vm_compute: `[Ret (VInt 8)]`), `oo7_closeE`, `Bridge_Spine7`
        (denote 7 / queue 7 / leaf 7); audits print the corpus baseline
        axiom alone (`Eqdep.Eq_rect_eq.eq_rect_eq`), in Denotation.v and
        KernelTest.v.
    (c) Amendments (statements unchanged, proofs replaced, measured
        before/after): `seq2_closeE6` 146 s -> chain ms-class; `add5_closeE`
        16 s -> row instance ms-class; `ret20_closeE6` peel -> head pin.  New
        cost: `Denote_Prim2_E` ~25 s standalone (same cost class as every
        landed Fig. 10 row - they dominate the build together), the rest of
        the block <1 s.  Measured build effect (single-file A/B against the
        same installed kernel, 2026-12-19): `Denotation.v` 556 s (landing-9
        text) -> 405 s (landing text); the gate kernel-lane buildPhase for
        the landing tree: 8 min 58 s.  (Naming note: the chain row compiled
        in the probe as `RewSound_Prim2_E`; the rules-audit lane reserves the
        `RewSound_*` prefix for ctor rows, so the landed name is
        `Denote_Prim2_E`.)
    (d) Budget rule (user ruling 2026-12-19): proof machinery in this kernel
        must run ms-10 s class; no lemma exceeding ~10 s may land without a
        PLAN-justified exemption, and existing over-budget peels are amended
        into the chain architecture when they are touched.  Kernel speed
        claims live on the vm_compute queue pins and the M4 native
        differential lane; tree-identity claims live on rows, congruences and
        coinduction - not on normalization marathons (a 565 s kernel build
        was ruled unacceptable for what it proves).
    (e) Unchanged: the general adequacy statement (`candidate_set (eval_run
        e) = candidate_set (sem e)`) and its observation-candidate reading
        (29(e)); the mid-loop iter fuel wall (28/29); the fuel-6 divergence
        pin (29(d)).

31. (2026-12-19) **The row stack is re-proved as chains: `Denotation.v`
    single-file compile 398 s -> 7.3 s (measured, `rocq c -time`); decision
    30(d)'s budget rule is now satisfied file-wide.**
    (a) Eighteen landed proofs amended (statements byte-identical, dated
        amendment comments in `coq/Denotation.v`): the iter trio
        `RewSound_IterAll_Glob/Delay/IterIf` (54.1/53.8/53.8 s),
        `RewSound_DotDot` (49.4), `RewSound_PrimFail2` (24.6),
        `RewSound_Gt1/Gt2` (24.2 each), `RewSound_Prim2` (17.2),
        `RewSound_Add` (17.0), `Denote_Prim2_E` (16.8), `RewSound_IterAll`
        (14.0), `RewSound_IterFail_Eq` (10.6), `RewSound_IsInt1` (8.8),
        `RewSound_PrimFail1` (8.4), plus `RewSound_Cons`,
        `RewSound_IterFail_Seq`, `RewSound_Prim1`, `RewSound_IsInt2` - the
        last four measured 0.4-1.3 s in the 398 s baseline run but 25.3 s
        (`Cons`) / 11.1 s (`IterFail_Seq`) re-measured in the intermediate
        candidate once the heap pressure above them was removed: hidden-cost
        rows, honest record in docs/probes/p541/.  All eighteen land ms-class
        (max 0.4 s).
    (b) Machinery (probe docs/probes/p541/, all sub-ms): symbolic-fuel step
        lemmas `Denote_App_E/TupE_E/Iter_E/Unify_E/Block_nil_E/Glob_E/
        Fail_E/IterStep_IAll_E/IterStep_IIf_E` plus definitional denE_tup
        equations `Denote_Tup_nil_S/Denote_Tup_cons_S`; four generic equ
        companions (`Denote_Prim1_E`, `Denote_Prim2_E` re-proved by the
        canonical 2-leg chain, `Denote_Prim1_Fail_E`, `Denote_Prim2_Fail_E`);
        symbolic prim-table reflections (`prim_total_PAdd_sym`,
        `prim_total_PGt_true/false_sym`, `prim_total_PIsInt_sym`,
        `prim_total_PDotDot_sym`, `prim_total_PCons_sym`).  Rows become
        one-rewrite instances; iter rows ride Iter/IterStep pins + peels.
        `Denote_Prim2_E` and `Denote_Seq_E` move earlier in the file (proofs
        needed by rows above the old fast block); statements untouched.
    (c) Measurements (all 2026-12-19, kernel
        `/nix/store/d0g1l4qnwmqbpx5gsaqvyf3gjs0sz1ab-timbda-kernel-0.1.0`):
        baseline per-lemma `-time` breakdown 397.8 s total, the eighteen
        amended rows = 377 s of it; p541 chain probe (13 rows + companions)
        rc=0 in 0.89 s; candidate `Denotation.v` 46 s mid-candidate -> 7.32 s
        final (`-time`), wall 8-9 s; nothing above ~1.2 s remains except
        `Bridge_Spine7` at 3.98 s (in budget; it fell from 8.3 s on its own).
        Audits: single baseline axiom (`eq_rect_eq`) for the amended rows,
        printed in Denotation.v and KernelTest.v.
    (d) Measured snags (probe record): `denE rho Fail 0 ≅ sret SStuck` (the
        fuel arm), so `Denote_Fail_E` is stated at `S f`; `cbn` needs `app`
        in the delta list to reduce `rev`'s result to a literal list; the
        App-e2 bind needs one final peel after `cbn [apply_c]` unfolds;
        helpers `denE_tup_nil_S`/`denE_tup_cons_S` collided with local names
        in `RealizeCorners.v` and were renamed `Denote_Tup_*`.  Dead ends
        (p540, honest): a uniform `cbv` ladder over all rows diverges/hangs
        (Add-row whnf closes at 0 s but iter/DotDot rows stick on
        stuck-lane/stuck-list lanes); per-row chain surgery is required.
    (e) Unchanged: decisions 28-30's open items (general adequacy, mid-loop
        iter wall, fuel-6 divergence pin, Q-001/Q-002 owed to the Verse
        team).

32. (2026-12-19) **T8 step 4 - the mid-loop iter wall narrows: the fuel
    alignment exists on the named shapes, and the first iter bridges land
    (`Bridge_IterHC`, `Bridge_IterHC6`, `Bridge_IterLoop`) - quantified over
    fuel, not pinned at one.**
    (a) The wall sentence (29(d): "no fuel alignment found, deeper fuels
        non-terminating") was measured under the normalization budget the
        chain architecture removed.  Re-measured (probe docs/probes/p542/):
        the QUEUE side is terminating and time-invariant at the pinned
        IterChoice wall shape - `eval_run k e_it` is the two juxtaposed
        candidate iters at k = 0,1,2,3,6,12,24 (vm_compute, every pin 0.0 s),
        and the lone candidate-iter lane is inert at k = 6.  The non-
        termination had been the denotation-side normalization.
    (b) The alignment IS the landed row's fuel transfer: `RewSound_IterChoice`
        reads S^3 f on the left, S^4 f on the right (the juxtaposition re-arms
        each candidate iter - applying the row at equal fuels fails
        unification, measured); read as queue-vs-leaf, denote fuel S^3 f
        meets leaf fuel S^3 f.  `Bridge_IterHC` (queue 1) and `Bridge_IterHC6`
        (queue 6, same candidate list: time-invariance) hold for EVERY f.
    (c) The looping value candidate: `iter(all){block{1}}{ret tup[2]}` fires
        the direct IterAll row to the cons candidate, which the queue keeps
        at every fuel measured (1, 2, 6 - the 2-ary prim's guard refuses the
        `block{...}` leg: the cons candidate is the lowering shape).  The
        denotation side closes by chains - `iter_loop_denote` (fuel 3) and
        `iter_loop_cons_leaf` at the exact S^5 0 budget (29(e)'s
        per-instance budgets) - and `Bridge_IterLoop` spans denote 3 / leaf 5.
    (d) Machinery facts: `cbn [d]` does not unfold a Definition-headed
        occurrence inside an equ-level goal (`Found no subterm`); `unfold`
        does; statements written with concrete syntax need neither.  A cons
        candidate with a `Block nil (Ret v)` leg needs the full leg-peel
        chain (the `Denote_Prim2_E` instance pattern is Ret-legs-only).  The
        final App-e2 bind peel after `cbn [apply_c]` (third independent
        finding).  Landed costs (`-time`, file 14.9 s total): two Qed
        re-checks 2.37 s (vm_compute equality) and 2.34 s (wbisim
        coinduction term); prints ~0.35 s; all new lemmas in the 30(d)
        budget; audits print the baseline axiom alone.
    (e) Still open: the general adequacy statement (28(e)/29(e) unchanged);
        the p534 iter-CONTEXT walls (setoid re-bracketing under `branch2`
        binders, value-prefix left contexts, the non-value-prefix
        `bind_chain_gen` candidate repair, general `slots`); the fuel-6
        divergence pin (29(d)); Q-001/Q-002 owed to the Verse team.

 33. (2026-12-20) **T8 step 5 - the general adequacy theorem lands for the
     decidable spine+Choice fragment: `eval_run_frag` (queue, no fuel
     hypothesis) + `CSP_Adequacy` (denote fuel >= spine depth, leaf fuel
     >= 1, every queue fuel) replace the fuel-pinned instance bridges over
     the atom-spine class.**
     (a) Fragment (probe docs/probes/p543/): `frag` = Ret/Glob/Fail atoms
         closed under binary Choice (`coq/Eval.v`); `cspine` = Ret/Glob/
         Fail + `Choice a r` with atom `a` and spine tail `r`
         (`coq/Denotation.v`) - exactly the n-ary candidate set of the
         section-6 reading.  Queue side: atoms have no head redex
         (`step_any_atom`), a Choice lane splits without budget
         (`lane_step_frag`), so `sched k q = flatten_l q` for EVERY k
         (`sched_frag`) and `eval_run k e = flatten e` with no fuel
         hypothesis (`eval_run_frag`) - the general theorem behind
         decision 32(a)'s point pins k = 0..24.
     (b) Composition ruling (measured, 33's architecture): NO new
         coinduction lands.  Atomic denotations at nil env are
         fuel-independent as DEFINITIONAL equalities once fuel >= 1
         (`frag_atom_collapse`); plain Leibniz `rewrite` reaches inside a
         br2 under an `≈` goal (p543d witness); the ONE congruence the
         spine induction applies is the landed equ-level `br2_congr_r_E`;
         left-nested bracketing is the landed `Br2_Assoc_W`
         (`Bridge_LeftNest2`); Choice peeling is the definitional
         `denE_choice_E` because `cbn [denE]` normalizes constructor-headed
         fuel arms away before the collapses can match them (measured
         snag; same reason `cand_tree_cons_eq` replaces `cbn [cand_tree]`).
     (c) Landing: `CSP_Adequacy : cspine e -> F >= spine_fuel e -> G >= 1
         -> denE nil e F ≈ cand_tree (eval_run k e) G` (every k), the
         witness `CSP_Adequacy_3` (three candidates, 3/7/1), the ~15-lemma
         chain under it, and the queue-side frag block in `coq/Eval.v`.
         Costs (`-time` against the landing-12 kernel): every new command
         <= 2 ms; `Denotation.v` 14.9 s -> 16.0 s file total; audits print
         the baseline axiom (`eq_rect_eq`) alone.  All inside 30(d).
     (d) The named wall (honest scope): ctrees carries NO wbisim-level br2
         congruence (searched; only `step_wb_brS` at BrS), and the
         sbisim-idiom congruence attempt (`play; inv_trans; eauto 7 with
         trans`, 2.27 s) left goals - so moving BOTH br2 arms by the IH
         (arbitrary binary Choice trees, or spine arms that are composite
         App/Seq candidates) needs a new wbisim congruence lemma or the
         equ-level route with a left-congruence companion (bullet order =
         the `if b` arm mapping, recorded).  Composite arms' queue
         behaviour additionally rides the RewSound chain at prim budgets.
         This is the next T8 increment's decision point, not this landing.
     (e) Unchanged: the fuel-6 divergence pin (29(d)); the p534
         iter-CONTEXT walls; Q-001/Q-002 owed to the Verse team.  The
         general adequacy statement of 28(e)/29(e) now holds OVER THE
         FRAGMENTS above; the unrestricted candidate-set equality (any
         expression, composite candidates) remains the open T8 goal.

 34. (2026-12-20) **T8 step 6 - the wall named in 33(d) falls: the GENERAL
     binary-Choice adequacy lands over all of `frag`, and it lands at the
     STRONG (`~`) level.**
     (a) Theorems (`coq/Denotation.v`): `frag_adequacy : frag e ->
         F >= den_fuel e -> G >= 1 -> denE nil e F ≈ cand_tree (eval_run
         k e) G` for EVERY queue fuel k (`den_fuel` = tree depth, max over
         both arms; the queue side is the landed `eval_run_frag`, so k
         needs no hypothesis - witness `frag_adequacy_gen5` runs at k = 0),
         under `frag_adequacy_S`, which proves the same statement at
         `~` (sbisim - strictly stronger than the `≈` target, reached by
         `sbisim_wbisim_subrelation`).  Decision 33's `cspine` adequacy is
         the right-nested-atom subcase (`cspine_frag`, landed, feeds it).
     (b) How 33(d)'s wall fell (measured, probe docs/probes/p544/): the
         arm move is ctrees' NATIVE branch congruence `sbisim_br_id`
         (SBisim.v:972) applied pointwise over the two `branch2` arms
         (`br2_congr2_S`) - no new coinduction lands; the rebracketing of
         the left-nested candidate pair into the right-nested `cand_tree`
         of the joined candidate list is ctrees' own `br2_assoc` AT `~`
         composed by `transitivity` (`cand_tree_join_S`: induction on the
         candidate tail with the head generalized, definitional peels
         through the landed `cand_tree_cons_eq`).  Structural reasoning at
         `~` (reflexivity/transitivity/symmetry) resolves out of the box:
         Coinduction.tower's `chain_gfp` canonical structure (elem := gfp)
         matches SBisim's `refl_sb`/`square_sb` chain instances (measured
         first try, p544k).  `cand_tree`'s nil branch (`sret SFail`) never
         fires: a frag's candidate list is nonempty (`flatten_frag_cons`).
     (c) Measured dead ends (what 33(d) actually costs): the landed
         final-chain coinduction pattern does NOT transfer to `~` goals -
         the sb chain is two-sided (`[≲]` forward + `ss` reverse
         obligations, p544d/p544g archaeology); ctrees' own assoc idiom
         `play; inv_trans; eauto 7 with trans` cannot bridge the goal's
         `gfp (sb eq)` form with an `sbisim`-form hypothesis (p544i,
         2.32 s, goals left); the equ-level route from 33(b) is genuinely
         INSUFFICIENT for binary trees - the join's cons case needs the
         rebracketing, and rebracketing is `br2_assoc`, which lives at
         `~`/`≈`, not at `≅` (p544b measured failure); the equ mirror
         congruence `br2_congr_l_E` does compile (p544a, ~1 ms) but has
         no equ-level assoc to compose with.  No wbisim-level br2
         congruence was needed and none was invented.
     (d) Costs (`-time` against the landing-13 kernel): every new command
         <= 1 ms; `Denotation.v` 16.0 s -> 17.2 s file total; audits print
         `eq_rect_eq` alone.  All inside 30(d).  Witnesses: `gen4`
         (balanced 4-leaf tree, 3/5/1) and `gen5` (left-deep 4-leaf tree,
         queue fuel 0).
     (e) Still open: composite App/Seq candidates inside Choice arms (the
         frag fragment contains no App/Seq nodes; their queue behaviour
         still rides the RewSound chain at prim budgets - 33(d)'s last
         sentence stands); the p534 iter-CONTEXT walls; the fuel-6
         divergence pin (29(d)); Q-001/Q-002 owed to the Verse team.  The
         unrestricted candidate-set equality (any expression) remains the
         open T8 goal.

## 9. Known reference anchors

- Verse papers: simon.peytonjones.org/oplss-26/ ; OPLSS authoritative lecture PDFs at
  cs.uoregon.edu/research/summerschool/summer26/_lectures/ : SPJ_lecture{1..4}_Notes.pdf (fully
  read), SPJ_Verse-figures.pdf (24 pp.; pages 9-11 glyph-verified 2026-11-27 via the render pipeline -
  Figs. 9-15: line 459's choice bars confirmed (DEV-21), Fig. 13's printed CHOICE juxtaposition
  (§ 3.4 dated amendment); pages 17-24 read the same day - Figs. 22/24-26 carry the two-choice-operator
  record used in § 3 and RULES-AUDIT § 4; the remaining pages stand as transcribed at M0.  The PDFs serve
  from www.cs.uoregon.edu - the bare host answers an HTML shell, measured 2026-11-27), SCW_Verse.pdf (47 pp.; derived material, de-emphasized).
- Prototype/oracle: github.com/augustss/verse-semantics (Haskell repl + tester; :set match-first,
  :set trace).
- DCont/WAMI: arXiv:2506.16048 ; github.com/CMUAbstract/mlir-wasm-dialect ; upstreaming PR
  llvm/llvm-project#149233 (WasmSSA) ; github.com/WebAssembly/stack-switching ;
  component-model Concurrency.md (WASI 0.3 async ABI).
- ctrees: github.com/vellvm/ctrees (Choice Trees; Rocq 9.0; MIT; weak bisimulation theory).
- CertiRocq: certicoq.org ; github.com/CertiRocq/certirocq (Gallina->Clight AND WebAssembly;
  docs recommend gcc for emitted C; CompCert optional) ; github.com/CertiRocq/VeriFFI.
- LLVM annotations: LangRef "convergent" (setjmp/longjmp encoding); clang annotate ->
  @llvm.global.annotations -> Annotation2Metadata -> !annotation; MLIR llvm.intr.annotation.
- hermetic-llvm: github.com/hermeticbuild/hermetic-llvm ; BCR module "llvm" v0.8.27.
- LLVM Bazel: llvm/llvm-project utils/bazel (LP-0002 peripheral tier).
- Alive2: github.com/AliveToolkit/alive2 (alive-tv, alivecc/alive++, alive-exec; no
  interprocedural transforms).
- Reference-only context: First-Class Verification Dialects for MLIR (PLDI'25,
  www2.cs.utah.edu/~regehr/papers/pldi25.pdf).

## 10. Retrieval in future sessions

- This file (docs/PLAN.md in the timbda repo, at ~/timbda) is the authoritative recapitulation;
  read it first in any new session on this project. Repo home: ~/timbda (git branch main, with a
  jj overlay; jj tracks the git default bookmark). The OpenCode session plan directory
  (.opencode/plan/, gitignored) holds only a pointer stub to this file.
- Strata memory holds the same decisions as individual records; search with tag "timbda" via
  /recall or find_solutions, and check /strata-status / get_project_context at session start.
- After each significant decision or fix, store a new Strata record per the project AGENTS.md so
  the ledger stays current between sessions.
- docs/TOOLING.md is the parking lot for infrastructure and build possibilities (workflow tools,
  dev-loop ideas): read its statuses before re-evaluating anything parked there (T-001: `rq`,
  persistent Rocq sessions; also mirrored in Strata, tag "parked"). Nothing is adopted there;
  adoption means PLAN sec. 6 + a decision log item.

## 11. Prior-art audit and claim boundaries (added 2026-11-16; full audit = first week of M0)

Discovered prior art (cite and differentiate; verify marked items during the M0 audit):

- Verse Calculus (VC), ICFP'23 (Augustsson, Breitner, Claessen, Jhala, Peyton Jones, Shivers,
  Steele, Sweeney): rewrite semantics for deterministic functional logic; confluence PROVEN for
  well-behaved terms (hand proof, extended-version Appendix C); evaluation strategies explicitly
  NOT formalized (sec. 3.7); "choices laid out in space, not in time" — search-as-data is VC's own
  design thesis, not our invention. VC != Timbda-0: Timbda-0 is the OPLSS'26 ZF-denotation line,
  whose full paper SPJ repeatedly calls "the subject of another paper" (still unpublished).
- The Ariola chain inside VC — the prior-art lineage of the very sharing/recursive-substitution
  machinery this audit measures. Entries transcribed 2026-11-21 from the VC extended-version PDF
  itself (doi:10.1145/3607845; simon.peytonjones.org copy); every DOI below is exactly as VC's own
  reference list prints it. Launchbury, A Natural Semantics for Lazy Evaluation, POPL'93
  (doi:10.1145/158511.158618): the heap-threading semantics VC's rewrite semantics replaces — VC's
  intro says the only semantics "faithful to its sharing semantics ... was an operational semantics
  that sequentially threads a global heap through execution", "But then Ariola et al., in a seminal
  paper, showed how to reify the heap into the term itself ... Inspired by their idea, we present a
  new rewrite system for functional logic programs that reifies logical variables, unification, and
  choice into the term itself." Ariola, Maraist, Odersky, Felleisen, Wadler, A Call-by-Need Lambda
  Calculus, POPL'95 (doi:10.1145/199448.199507): VC annotates its central sharing rule subst as
  "precisely the same as the let-v rule of Ariola et al. [1995]". Occurs discipline: VC's occurs
  check is rule u-occurs — "u-occurs reduces x = ⟨1, x, 3⟩; e to fail using the context V =
  ⟨1, □, 3⟩" — with "the side condition v ≠ V [ x ] in subst avoids an overlap with u-occurs".
  Recursion: VC §4.1.2 reproduces the letrec pathology verbatim — "It is well known that adding
  letrec to the lambda calculus makes it non-confluent, in a very tiresome, but hard-to-avoid, way
  [Ariola and Blom 2002]" (their "Notorious Even/odd Problem"): VC's own term ∃x y. x = ⟨1, y⟩;
  y = (λz. x); x, reduced substituting-for-x-first vs substituting-for-y-first, yields two cyclic
  terms that "cannot be joined", "equivalent only under some kind of graph isomorphism". Ariola &
  Klop, Cyclic Lambda Graph Rewriting, LICS'94 (doi:10.1109/LICS.1994.316066); Ariola & Klop, Lambda
  Calculus with Explicit Recursion, Inf. Comput. 139(2), 154–233, 1997 (doi:10.1006/inco.1997.2651)
  — VC §4.3: "Ariola and Klop studied a form of the lambda calculus with an added letrec construct
  and determined (like us) that their calculus was not confluent; then they added a specific
  constraint on recursive substitution and proved that the modified calculus is confluent." Ariola &
  Blom, Skew Confluence and the Lambda Calculus with Letrec, Ann. Pure Appl. Log. 117(1), 95–168,
  2002 (doi:10.1016/S0168-0072(01)00104-X). Ledger caution, from the paper's own text: VC's proven
  confluence (Thm 4.1, full proof App. C) holds only for "well-behaved" terms — those that never
  reduce to "obviously problematic" lambda-unification / cyclic-substitution terms — and inside that
  carve-out recursion is by fixpoint combinator: "one can still write recursive (and non-terminating)
  programs using one's favorite fixpoint combinator, such as Y or Z." VC's stated open problem is the
  Ariola-Blom tool itself: "We believe, and currently are trying to prove, that VC without the pesky
  no-recursion side condition of Theorem 4.1 is skew confluent" — with the paper's own caveat that
  "the proof of skew confluence is not yet complete" (App. D). Cite. Kernel-side counterpart
  (measured 2026-11-21): the kernel stands inside a carve-out of its own — "Non-recursive slots only
  (recursive heaps = Gc-Rec/Def-Rec Tier-2 rows)" (coq/Syntax.v header); the promote/GC occurs
  guards carry "Exact for the non-recursive M0 fragment" (coq/Rewriting.v ll. 78-83, 226, 232-236);
  and VERSE-RULES' Gc row records "M0 kernel restricts to non-recursive `def`", the Gc-Rec SCC
  variant admitted as a Tier-2 row (M3/T1). The kernel is the
  well-behaved side of the fork. VC's even/odd term above is recorded as a candidate out-of-corpus
  test for the M2/M3 flex obligations: if a flex fill ever produces a cyclic slot, kernel behaviour
  is measured before this ledger says anything about it — no recursion claim is inheritable from
  VC's own unfinished skew-confluence proof.
- github.com/sweirich/lambda-calculus (Weirich; MIT; ~77 commits; README verified 2026-11-16): Coq
  mechanizations of lambda calculus + "extensions for the verse programming language":
  verse/syntax.v (well-scoped de Bruijn via autosubst), verse/icfp.v (equational theory explicitly
  "based on ICFP reduction rules" = VC-era), stepverse/ (denotations as sets of values / sets of
  LABELED RESULTS), graphverse/ (graph-model semantics + consistency/continuity/substitution
  theories), structures/ (Sets, Monad, FSet, NFSet libraries). "First mechanization of Verse
  semantics" is NOT ours. Her mechanized artifacts target VC-era (ICFP reduction-rule) semantics —
  read them before weighing our claim 2: the stepverse/ labeled-result and graphverse/ graph-model
  lines are adjacent to candidate sets. Her well-scoped de Bruijn / autosubst idiom is the right
  idiom; `coq/Syntax.v` borrows it.
- github.com/rudi-cilibrasi/openverse (created 2026-11-04, active): unofficial Verse runtime;
  Verse semantics defined and proved in Lean 4; C runtime checked against it (integer arithmetic,
  program loading, rollback proved via QuickProof [VST + CompCert]; object store/value heap by
  differential testing + fuzzing). Rocq-side scope measured 2026-11-25 (issue #1 comparison):
  openverse mechanizes no Verse semantics in Rocq — its Rocq sources are the QuickProof laws about
  the C runtime (`proofs/quickproof/`); the Lean 4 semantics is the main proof body. "First
  verified Verse implementation/runtime" is NOT ours.
- CompCertFX (Bayazit, Ebresafe, Xie — U Toronto; preprint 2025/26): first VERIFIED COMPILER for
  effect handlers — CompCert extended with one-shot handlers, proved in Rocq down to stack
  switching in AArch64 assembly; new IRs MachSwitched1/2; repaired CompCert invariants (stack
  disjointness, value analysis under non-local control). "Verified compilation to stack switching"
  is NOT ours; they verify the correctness OF switching; our distinct claim is its licensed use
  (T12) and provable ABSENCE for determinate fragments of a natively nondeterministic source (T7).
- Iris-WasmFX (PLDI 2026): mechanisation of the WasmFX/Wasm stack-switching proposal in Iris
  (WasmFXCert) + modular reasoning — adjacent to our WASM leg; possible anchor for pinning DCont
  op semantics (M5).
- Compiling with continuations, correctly (ICFP'21, CertiCoq L6 CPS proof): verified CPS via
  step-indexed logical relations — precedent for verified continuations in the Gallina chain.
- Bahr, Calculating Certified Compilers for Non-Deterministic Languages: Coq framework for
  soundness+completeness of nondeterministic-language compilers — precedent for T8/T9 shape.
- Antoy & Jost, The Fair Scheme (LOPS'13): deterministic compilation strategy for functional-logic
  rewriting with hand proofs of correctness AND optimality — closest FLP precedent for T5/T8;
  unmechanized, no machine-control layer. Cite.
- Omnisemantics (MIT PLV): set-of-outcomes Coq semantics; forward compiler-correctness proofs for
  nondeterminism — vocabulary precedent for Denotation.v.
- github.com/paul-snively/verse (2022-23, project owner's own prior work): Coq experiments on VC;
  conjecture that VC uses the "low" reduction strategy and ambition to prove confluence. Personal
  intellectual lineage; this project is the machinery that can finally answer it. Venue correction
  2026-11-21 (this line previously read "Biernacka et al., ICFP'22 Zoo of strategies"): the zoo
  paper is Biernacka, Charatonik & Drab, The Zoo of Lambda-Calculus Reduction Strategies, And Coq,
  LIPIcs vol. 233 (13th ITP), art. 7, pp. 7:1–7:19, 2022 (doi:10.4230/LIPIcs.ITP.2022.7; verified
  from the Dagstuhl PDF); "low" ("leftmost innermost weak") is a strategy that paper *introduces*
  ("By swapping the phases of lcbw and rcbw, we have formulated the low (leftmost innermost weak)
  strategy"), its Coq formalization sits at bitbucket.org/pl-uwr/strategies, and it names
  call-by-need as the admitted omission from its zoo ("it is harder to characterize, and it still is
  in the wild") — the region where VC-like strategies live. Cite.

Claim boundaries — legitimately ours (paper-defensible phrasing):
1. Verified SPECIALIZATION of a search language: a certified Gallina kernel for Verse-lineage
   semantics whose specialization theorems (out-of-order soundness T5, straight-line Clight
   adequacy T6, no-context-call T7) machine-check "non-naive", with machine control effects
   permitted only where a theorem licenses them (T12). No verified pipeline for a natively
   nondeterministic (functional-logic) language carries such reordering/specialization/
   effect-freeness theorems; CompCertFX verifies stack switching as the handler mechanism, not
   its provable absence from determinate fragments; Fair Scheme proves strategy correctness by
   hand only, unmechanized.
2. First mechanization of TIMBDA-0 proper (the OPLSS'26 candidate-set denotation, paper still
   unwritten) incl. the ctrees weak-bisimulation bridge to candidate-set equality; plus
   mechanizing what the papers explicitly leave unformalized: evaluation-strategy adequacy (VC
   sec. 3.7) and mechanized diamonds/confluence for restricted classes (VC's confluence proof is
   hand-written). Time-sensitive: the Verse team's own denotational paper is forthcoming.
3. Method: one TimbdaRule/ContextExtern record table generating BOTH halves of the pipeline —
   DRR passes, Rocq Rew constructors + soundness skeletons, pdll tests, and FFI/annotation
   emission (convergent etc.) — with an auditable paper-rule coverage claim; and a proven Gallina
   kernel lowered to two control models (native C via CertiRocq+clang; Wasm via DCont/stack
   switching). Related (verify): Pottier's verified-rewriting-engine case study; CompCert validated
   checkers; Rhino (generated verified rewriting engines).

NOT claimable: inventing search-as-data (VC's thesis); Gallina->C compilation (CertiCoq/CertiRocq);
verified compilation to stack switching (CompCertFX, Iris-WasmFX); a verified Verse runtime
(openverse); verified rewriting engines in general; differential-testing method generally.

Standing watch-items: openverse's proof scope and any Rocq activity in it; the Verse team's
forthcoming denotational-semantics paper — if the Verse team mechanizes Timbda-0 alongside it,
claim 2 narrows to evaluation-strategy adequacy plus the compilation half: a complementary
division of labor rather than a collision; CompCertFX publication status; Rhino citation check.
Claims become real only when the M0-M3 artifacts exist; until then this is a well-positioned
proposal.

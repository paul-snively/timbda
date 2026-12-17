# Infra and build possibilities — parking lot

What this file is: the ledger for **workflow-infrastructure candidates** — tools and
build-loop ideas evaluated against timbda's actual loops (gate lanes, probes, leaf development,
golden test) but not yet stipulated. It is deliberately *not* PLAN § 6 (stipulated build
infrastructure: everything there is decided and load-bearing), not § 9 (claim anchors: what the
theorems stand on), not § 7 (ranked risks), and not the decision log (ruled things). The one
hard rule: **nothing is adopted here.** Adoption is a move — an entry in PLAN § 6 plus a decision
log item — after which the ledger line records only the pointer. Statuses: `parked` →
`evaluating` → `adopted (PLAN § 6 + decision N)` / `declined (reason)`.

Entry format: date · source · claim · which timbda loop it maps to · measured-or-expected cost ·
status. Each entry stays under ~15 lines; findings that outgrow the ledger become their own
probe under `docs/probes/`.

---

## T-001 · `rq` — persistent named Rocq proof sessions (Brockman)

- **Date / source.** 2026-11-26; `mbrock/filnix`, `nanofil/rocq/scripts/glibc-tools/rq/`
  (Python CLI + OCaml `worker/`), `nanofil/nix/rq-worker.nix`; documented on the Filnix wiki
  (`filnix.org/nix/nanofil-nix-rq-worker.html`). Context: nanofil is Brockman's Prolog C
  compiler with a Rocq-checked-IR campaign; `rq` serves its glibc-proof campaign, not the
  compiler itself.
- **Claim.** Each session (`R1`, …) is one long-lived worker process keeping a warm Rocq state
  (it links `rocq-core`'s parser and interpreter); every CLI call sends one JSON request over a
  Unix socket. Sentence-level transactions: `step` commits everything before the first failure;
  `try` forks candidate tactics from the same state (`--commit` keeps the first success); `back`
  drops the last N; `reload` replays an edited file from the first changed byte and restarts
  only when an imported object actually changed. No time limit per sentence; Ctrl-C stops only
  *waiting*, `cancel` interrupts the running sentence and keeps prior commits.
- **Maps to.** The probe/leaf development loop: our probe family pays the ~450 MiB CTree import
  per file per iteration (import cost, not proof cost) — a warm session makes each probe edit
  cost one sentence, not one recompile; directly relevant to the corner-by-corner `Compile.v`
  sequence in docs/COMPILE-STRATEGY.md. Same-toolkit resonances worth noting: its sessions are
  systemd transient services in their own `rq.slice` with cgroup `memory.current`/`memory.peak`
  reporting and `oom-killed`/`throttled`/`reclaiming` notes — and *without* a systemd user
  manager it reports `/proc` RSS and **refuses** requested caps "since it could not be
  enforced", the same placebo-cap ruling as `tools/build/nix-gate.sh`'s header (decision 13).
  Its honesty caveat ("Qed passed in session" ≠ "file passed the batch build") mirrors our
  probe-green ≠ gate-green split; it even ships a `verify` bridge (`rocq c -vok` over the saved
  file) for that gap.
- **Cost.** Unknown for us; its own build is Nix-built on demand from a pinned worker scope
  (Eio 1.7 + uring overrides scoped so proof libraries are not rebuilt). Adoption cost would be
  a session-lifecycle discipline around it: session files, `dropped.v` replay, and keeping the
  gate as the sole attestation authority (sessions never bypass it).
- **Status.** `parked`. Revisit when `Compile.v`'s per-arm lemma flow starts paying the
  re-import cost measurably; if it earns evaluation, run it as a probe (`docs/probes/`) against
  the current `nix develop .#rocq` loop before any PLAN change. Strata: tag "rq"/"parked".
- **Revisit + ruling (2026-11-27; measured arithmetic — no probe needed).** Three walls:
  (1) **OCaml version contradiction.** The worker links `rocq-runtime.toplevel` with
  `-linkall`, so it must build inside the Rocq's own compiler scope. At the pinned rev
  `rocq-core` 9.1.1 is built with **OCaml 4.14.4** (nix eval, measured), and **every eio
  release requires OCaml >= 5.2** (dune-project measured: v1.3 >= 5.2.0 — nixpkgs' own
  stock — and v1.7 >= 5.4.0; eio's core is effect-handler-based). No version of the worker
  can link against our tree's Rocq.  (2) **The move across is pre-ruled.** rq lives in
  Brockman's `rocqPackages_9_2` override scope (rocq-core 9.3.0 fetchzip, OCaml 5.4.1,
  std++/iris git-dev pins — all measured in `nanofil/nix/rocq-packages.nix`). At our pinned
  nixpkgs `rocqPackages_9_2` = 9.2.0 EXISTS but `coqPackages_9_2.compcert` is ABSENT — the
  CertiRocq->C side consumes CompCert 3.17 in `coqPackages_9_1`, and the pin was chosen for
  exactly that window. Adoption would cost a whole Rocq+CompCert+proof-library pin batch
  (full kernel recompile, golden re-attestation).  (3) **License.** `filnix` carries none
  (GitHub API `license: null`; no LICENSE/COPYING file in the tree — measured). Vendoring
  is out regardless; adoption would need the author's permission or a clean reimplementation.
- **Status, final.** **DECLINED** (walls 1–3). Named unlock, not scheduled: a future pin
  batch that puts CompCert on an OCaml-5-built Rocq >= 9.2 would put the *design*
  (transactional step, try/back, reload-from-first-changed-byte, cgroup session accounting)
  back on the table — the distillation above is license-free material. The warm-session want
  itself survives via our own tree: `rocq-lsp` already in the devShell (T-002); if a
  CLI/agent-shaped session tool ever earns evaluation it gets built on the Rocq tree
  (persistent `rocq top` driver or reimplementation of the design), not on an unlicensed
  fork. Strata: tag "rq"/"declined".

## T-002 · `rocq-lsp` in the rocq devShell (already in service, unledggered until now)

- **Date / source.** Stipulated since M-1; PLAN § 6 devShells line:
  `rocq(withPackages + lsp)`.
- **Claim.** Editor-facing language server for the kernel tree; present in the devShell but with
  no recorded evaluation, and distinct from the CLI loops actually used day-to-day (batch
  `dune build` for gates, `coqc` for probes).
- **Maps to.** Human editing of `coq/*.v`; candidate overlap with T-001 (an LSP keeps a stateful
  session too; `rq` is the CLI-shaped sibling for terminal/agent workflows).
- **Cost.** Already paid (part of the devShell) — the debt is documentary, not computational.
- **Status.** `in use, undocumented` → candidate for a short evaluation entry if the editor loop
  ever becomes a first-class part of leaf development. If T-001 is adopted, decide the pair
  together (one interactive-loop story, not two).
  *(2026-11-27: T-001 was DECLINED — the pairing question dissolved; this is now the tree's
  only warm-session tool, and any future CLI/agent session tool would be built on the Rocq
  tree per the T-001 ruling.)*

## T-003 · Warm-the-gate: cgroup-capped client-side drv warm under the model server (in use since 2026-11-26)

- **Date / source.** Measured while landing M2 increment D1 (2026-11-26): the pinned gate
  (`TIMBDA_NIX_GATE_MIN=5G TIMBDA_NIX_GATE_GUARD=8 NIX_CONFIG="cores = 2"`) killed the kernel
  and corpus-differential lanes at its 5120 MiB watchdog floor TWICE on an idle run — the
  daemon-side Coq rebuild crossed 6.9 → 5.1 GiB available while the local model server is
  resident (~54.5 of 63.9 GiB). The daemon build is invisible to the host cgroup that caps
  `coq-build.sh` (same lesson the gate's own watchdog exists for), so the measured host-lane
  peak (~0.5 GiB) understates it.
- **Practice.** Before the pinned gate, warm exactly the heavy drv's CLIENT-side inside a cap:
  `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 --quiet bash -c 'nix build
  --no-link --cores 2 --max-jobs 2 .#packages.x86_64-linux.timbda-kernel
  .#checks.x86_64-linux.corpus-differential'`, then run the pinned gate, which attests them
  from store (`rc=0`, `elapsed 0s`, watchdog kills 0). Data-structure fix (store warm +
  client-side cgroup), not a system-service fix: the gate still pins the same drv's and
  their buildPhase audits (single-axiom kernel gate, 13-axiom cone diff) must pass for the
  warmed outPaths to exist at all.
- **Traps measured.** `NIX_CONFIG` takes one entry per line (a space-separated string parses
  `cores = 2 max-jobs = 0` as one invalid value); `max-jobs = 0` DISABLES local builds (it
  means "delegate to the daemon"); a nonzero value builds client-side. When outputs are
  cached, the gate's per-target log is empty — the buildPhase audit evidence lives in the
  warm build, whose nonzero exit is what catches a failing audit. Docs-only commits don't
  dirty the kernel drv (its `src` is `./coq`), so docs gates stay light even warm.
- **Status.** `in use`. Not a substitute for the watchdog (which stays armed for anything NOT
  warmed); revisit if the model server stops being resident or the lanes' memory profile changes.

### T-004: regenerating the golden-compile artifacts (D4b, 2026-11-27)

`tests/golden-compile/golden.c.expected` and `golden.stdout` are NEVER hand-edited.
They are regenerated only from the lane itself - the check derivation IS the
regeneration (one source of truth; a hand-run reproduction must replicate the
driver's `ListNotations`/`string_scope` openings, which is exactly why the lane,
not a shell recipe, is authoritative):

```sh
TIMBDA_COQ_MEMORY_HIGH=2G TIMBDA_COQ_MEMORY_MAX=3G TIMBDA_COQ_MIN_AVAIL=1G \
  nix develop .#devShells.x86_64-linux.rocq -c tools/build/coq-build.sh        # 19 .vo gate
nix build --no-link .#checks.x86_64-linux.golden-compile                       # rebuild with the current tree
OUT=$(nix build --no-link --print-out-paths .#checks.x86_64-linux.golden-compile)
diff -u "$OUT/golden.c.actual"    tests/golden-compile/golden.c.expected
diff -u "$OUT/golden.stdout.actual" tests/golden-compile/golden.stdout
```

An intentional change to the compile algebra shows up as a diff here *before* it
shows up in the gate - which is the point: a golden edit is a decision, so it lands
in the same commit as the decision that justifies it (the README table changes in the
same sweep).  A diff nobody can explain is a mis-emit; the lane fails closed.

### T-005: the push task (2026-11-27) — milestone table + GitHub About in the ritual

`tools/pins/milestones.toml` is the **milestone table of record**: one entry per
milestone (id, one-sentence summary, status, closure date when PLAN dates it; the
About text itself comes from the `[about]` block + the latest dated CLOSED
milestone, per the terse-shape ruling below).  Three surfaces assert it:

- `checks.milestones-consistency` in the gate chain (default chain now TEN lanes),
  and the CI pins job run `tools/pins/milestones.py check`: the README "Milestones
  at a glance" table must mirror the table row-for-row (anti-vacuity: missing rows,
  extra rows, or a missing section are all FAILs), PLAN must record the closure
  dates the table claims, and the derived About string must fit GitHub's 350-char cap.
- `tools/build/push-task.sh` is the **fast, verifiable tail of the landing ritual**,
  run after the pinned gate chain is green: milestone check -> bookmark `main` to @
  (recording the full commit id) -> `jj new` -> `jj git push` -> `git ls-remote`
  verification that `origin/main` is exactly the bookmarked commit -> `gh api -X PATCH`
  of the repo About (the method is a `-X` flag - measured: positional `PATCH` parses
  as an endpoint), composed per the user ruling of 2026-11-27: *terse* - what the
  repo is, the OPLSS'26 link defining "Timbda-0", and `Current completed milestone:
  Mx (closed date)` - no achievement sentences (PLAN sec. 5.0 carries those), verified
  by round-trip GET.  The gate stays a separate (long) step; the Strata
  memory note stays the agent-side last step.
- A milestone transition MUST edit `milestones.toml` in the same commit as its
  PLAN closure block - the check makes a stale README a red gate, not a todo item.

When a returning reader should see it: README table (statuses + one-liners,
mirrored from the table of record) and the GitHub About ("Latest milestone: ...
Next: ...").

### T-006: timbda-opt driver — the owed half of prim-fold.mlir (2026-12-16, issue #4/#5 increment)

`tests/lit/canonicalize/prim-fold.mlir` carries `REQUIRES: timbda-opt` and is
counted UNSUPPORTED in `checks.dialect-lit-tests` - an honest skip, not a fake
pass.  The p533 probe (docs/probes/p533/) measured what that blind spot costs:
the two dialect-side defects it found (#4 `zext` sign loss, #5 the swapped
Geq/Leq arms) were invisible to every gate lane because no lane ran the
canonicalizer over negative literals or comparison rows.

**Coverage bought in this increment** (the ruling: executable pins now, the
driver when it lands): `//dialect:timbda_canonicalization_test` - 14 pins
driving the real 23-pattern generated fold (`populateTimbdaCanonicalization` +
`applyPatternsGreedily`) at i8/i64, verdict-for-verdict against the kernel
`prim_total` table (coq/Syntax.v 352-357), signed outputs compared
semantically (`getSExtValue`), the whole negative-literal quadrant of #4 and
both directions of the #5 swap included: 14 pins.  It joins `bazel-lane.sh`'s target
list, so the bazel-native-tests lane runs it on every gate.

**Owed when the driver lands** (this is the acceptance list, not a wish):
(a) a timbda-aware opt binary exposing `--canonicalize` with the timbda
dialect + canonicalization patterns registered; the gate lane sets
`TIMBDA_OPT` and the lit file's `REQUIRES` stops skipping; (b) its lit CHECKs
pinned from the corpus corner's evidence (tests/corpus), per the lit file's
own header - not invented; (c) regression seed = the 14 pins of
`timbda_canonicalization_test.cpp` re-expressed as FileCheck lines, so the lit
lane and the unit lane agree verdict-for-verdict.  Not declined (contrast
T-001's DECLINED): the driver is scheduled work with a pinned acceptance list.

**Status 2026-12-16: SCHEDULED** - ruled into M3 lane work with the acceptance list above as its
contract (PLAN decision 23 (d); M3 item text carries it).

**Status 2026-12-17: LANDED** - acceptance items (a)/(c) discharged as written; item (b) discharged
with a runner-placement amendment, eliminated against the two-graph contract:

* (a) `dialect/timbda_opt.cpp` + cc_binary `//dialect:timbda_opt`: a minimal timbda-aware driver -
  the timbda dialect + `func` registered, pipeline surface exactly `--canonicalize` (the whole 23-
  pattern generated set, greedy driver to fixpoint), parse-and-verify before the pipeline, hard
  refusal of unregistered dialects.  Deliberately NOT an mlir-opt clone (no `registerAllPasses`/
  `registerAllDialects` - measured against the pinned `MlirOptMain.cpp`/`mlir-opt.cpp`: mlir-opt's
  catch-all flag surface IS that global-registration machinery, which a dialect-owned tool should
  not import).
* (c) The 14 unit pins re-expressed as lit functions with FileCheck verdicts in
  `tests/lit/canonicalize/prim-fold.mlir`: verdicts re-expressed from the kernel table (unit-lane
  authority, incl. the gate-pinned Coq floor-div quadrants), print spellings observed from the
  driver itself (signed decimal at this pin; the operand literals vanish with the fold - `Pure`-
  chain erasure again), each section pinned `CHECK-LABEL`/value/`timbda.glob`/`timbda.app`/`return`
  + `CHECK-NOT: timbda.prim`.  The M2-era "pinned from evidence, not invented" TODO is discharged.
* (b) AMENDED runner (the honest shape, recorded here rather than drifted into): acceptance said
  "the gate lane sets TIMBDA_OPT and the lit file's REQUIRES stops skipping".  Measured cost of the
  literal reading: the binary lives on the bazel side; a nix-side `timbda-opt` would mean nix
  compiling the dialect against its own LLVM vintage (23.1.2 vs the hermetic 23.1.0 pin) - nix
  building the very artifact decision 9 says nix only consumes, and a second compiler pass nobody
  attests.  Committing a ~100 MB statically-linked MLIR binary into the tree so llvm-lit could find
  it was REFUSED (repo hygiene; the status-hash binding would not fix it either).  ACCEPTED: the
  RUN line executes hermetically in the bazel lane via `//dialect:canonicalize_lit_test`
  (sh_test: `timbda_opt` + `@llvm-project//llvm:FileCheck` + the lit file as data); the result
  lands in `bazel-lane-status.txt`'s `test_summary`, which `checks.bazel-native-tests` now demands
  line-by-line (anti-vacuity greps for both pin lanes + target set) and sha256-binds to the tree
  (the lit file and the test script joined the status hash block).  In
  `checks.dialect-lit-tests` the `REQUIRES: timbda-opt` skip stands - honest, and now a pointer to
  where the same verdicts actually run.
* Walls measured on the way (all recorded at the code): bazel 9.3.2 removed the native `cc_binary`/
  `sh_test` - explicit `load()`s added (`@rules_cc`, `@rules_shell` - the latter resolved from the
  existing module graph, no MODULE.bazel change); glibc's `mathcalls.h` declares a function named
  `canonicalize`, so the cl::opt variable is `runCanonicalize` while the flag stays `--canonicalize`;
  `mlir::verifyModule` is gone at this pin (`mlir::verify(Operation*)` is the surface); file parsing
  is strict - multiple top-level ops need an explicit `module {` anchor (first driver run refused
  14 bare functions).

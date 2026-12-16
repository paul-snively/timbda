# p533 — issues #2-#5, re-measured at the pin (2026-12-15/16)

Probe against the **built kernel and dialect toolchains** at `origin/main
a6532be0`, reproducing the four claims filed by Rudi Cilibrasi (issues #2,
#3, #4, #5) from primary sources.  House doctrine: no acceptance from a
third-party probe alone — every claim below was re-derived from the repo's
own source text and measured first-hand before anything was recorded.
**All four claims are CONFIRMED as measured facts.**  None of them is yet
fixed; the fixes are ruling/implementation work (see What this feeds).
[Status amended 2026-12-16: #2 and #3 are FIXED in the Coq-side landing -
see "Fix status amendment" at the end; #4/#5 remain open at that writing.]

Invocations:

    # Coq pins (rocq 9.1.1, pinned kernel derivation):
    nix build .#timbda-kernel
    nix develop .#timbda-kernel -c bash -c \
      'rocq c -Q $kernel/lib/coq/9.1/user-contrib/Timbda Timbda p533.v'
    nix develop .#timbda-kernel -c bash -c \
      'rocq repl -Q $kernel/lib/coq/9.1/user-contrib/Timbda Timbda < p533_repl.v'

    # C++ mirror (pinned [tooling.clang] corner; APInt from llvm 23.1.5):
    clang++ -std=c++17 -I$llvm_dev/include p533_cxx.cpp -o p533_cxx \
      -L$llvm_lib/lib -lLLVMSupport -lLLVMBinaryFormat -lLLVMRemarks \
      -lLLVMTargetParser -lLLVMBitstreamReader -lLLVMDemangle -lz -ltinfo -lzstd

## Issue #2 — three Choice sites bypass the multi-site trap: CONFIRMED

`pick_site` (coq/Compile.v:269-273) encodes "zero sites" and "two-or-more
sites" both as `None`; `scan_sites` (291-311) then treats a collapsed `Many`
as "zero" when combining with a third site.  Measured against the built
kernel (p533_repl.v, `Eval cbv`), with
`p3 = Seq (Seq c1 c2) c3`, `c1 = Choice (Ret 1) div0`, `c2 = Choice div0
(Ret 2)`, `c3 = Choice (Ret 3) div0`:

| pin | kernel verdict |
|---|---|
| `scan_sites` on `Seq c1 c2` | `None` — the Many hides p533.v `prefix_none` |
| `one_choice_site p3` | `Some (Ret (VInt 3), div0)` — c3 REVIVED as the "unique" site |
| `peek_result p3 50` | `Forced true` — one LEFT hint answers every BrF |
| `compile p3 50` | `CDone … SStuck` — an ANSWER, not `CTrap` (c2 takes the left hint and picks `div0`; the source's left/right/left path to `SOk 3` is lost) |
| control `peek_result (Seq c1 c2) 50` | `Trap` — the documented two-site refusal still fires; three sites are the minimum that hides |
| `compile p3 50` shape (`Eval cbv`, p533_compile.v) | `match … CDone _ SStuck => true` → `true`; `match … CTrap => true` → `false` |

The M2 contract (decision 17's rulings, p530 (4)) requires `CTrap` for
multi-site programs.  This is the refusal guard bypassed, not unfinished
support.  The reporter's suggested three-state scan (`Zero | One | Many`,
`Many` propagating monotonically) is directionally right; the fix must also
keep the "shallower walks only ever return None earlier" depth-safety note
valid under the new encoding — that argument is written against the current
two-state shape.

## Issue #3 — Block slot cutoffs double-counted: CONFIRMED

`walkSlotsV` (coq/Syntax.v:156-162) is a walker whose counter IS the
absolute cutoff (`cb v d0`, `S d0` stepping — the same convention
`allSlotsV`/`anySlotsV` use).  All three Block arms feed it callbacks that
ADD `d` again: `closeE` `fun v j => closeV (d + j) rho v` (Semantics.v:96),
`liftE` `fun v i => liftV k (i + d) v` (Syntax.v:192), `shrinkE`
`fun v i => shrinkV (i + d) v` (Syntax.v:226).  Slot i is processed at
cutoff `2d+i`; DESIGN-NOTES sec. 1 ("the cutoff is `i + d`") and the
walker-selection table ("accepted, computes correctly") state `d+i`.
Measured (p533.v, all `reflexivity`):

| pin | kernel verdict |
|---|---|
| `closeE 1 [VInt 7] captured_slot = captured_slot` | HOLDS — slot stays open at `d=1` (cutoff used `2`; documented cutoff `1` would close `VVar 1` to `VInt 7`) |
| `liftE 1 1 captured_slot = captured_slot` | HOLDS (should shift `VVar 1 -> VVar 2`) |
| `shrinkE 1 captured_slot = captured_slot` | HOLDS (should reindex) |
| `closeE 1 [VInt 7] captured_slot = Block [(TAny, Some (VInt 7))] …` | FAILS (recorded in `p533_expected.v`) |
| `closeV 0 [VInt 7] (VLam TAny outer_body)` | the stored `VLam` KEEPS the open slot value — the defect survives closure conversion into values |
| `closeSlots [VInt 8] [(TAny, Some (VVar 1))] = Some [VVar 1; VInt 8]` | the app-time slot pre-pass (itself correctly cutoff-0) cannot recover the leaked variable: it residues open |
| `denE nil capture_program 12` | `RetF (SOk (VVar 1))` — the CLOSED program yields a DANGLING variable, not `SOk (VInt 7)` |
| `denE nil capture_add 12` (`PAdd`-wrapped) | `RetF SStuck` — not `SOk (SOk… 7+8)` |
| control `closeE 0 [VInt 7] captured_slot` | `Some (VVar 1)` — CORRECT residue at `d=0` (the slot binder layer is absent), which is why the corpus at `d=0` misses the bug |

Impact as reported, now measured ours: closure conversion is unsound for
supported nested Blocks under binders; `liftE`/`shrinkE` share the defect
(rewrite-side binder movement); proofs built on the same helper do not
establish the documented de Bruijn convention.  Note the reporter's
`d=0` framing needed one correction (our own first attempt made the same
mistake): at `d=0` the kernel is right — the bug appears exactly at `d>0`.
ChecksEval.v carries `blocks_closed_*`/`slots_closed_*` invariant lemmas; a
fix increment must re-attest them plus the cone.

## Issue #4 — `zOf` zero-extends; negative literals misfold: CONFIRMED

`zOf = a.zext(128)` (dialect/TimbdaCanonicalization.cpp:171).  Measured with
a faithful standalone mirror of lines 169-188 (helpers verbatim) plus the
374-391 arms, compiled at the pinned clang (23.1.5; same LLVM line as the
gate's 23.1.0 pin), judged **at the 128-bit mirror** (folding back to the
source width is the residue coincidence that hides some rows):

| expression (i64) | cpp mirror | kernel |
|---|---|---|
| `add[7,-2]` | `18446744073709551621` | `5` |
| `mul[7,-4]` | `129127208515966861284` | `-28` |
| `div[7,-2]` | `0` | `-4` |
| `div[-7,2]` | `9223372036854775804` | `-4` |
| `neg[-9]` | `-18446744073709551607` | `9` |
| `ltZ(-1,0)` | `false` | `true` |
| `dotdot[-3,1]` | empty tuple (sees `lo > hi`) | five elements |
| width invariance | `zOf`: `i64 -2` → `18446744073709551614`, `i128 -2` → `-2` | same VInt both |
| `sub[-5,-3]` | `-2` (AGREES) | `-2` — residues cancel; the agreement is coincidence |

Not DEV-20: those are magnitude/boundary bounds; this is sign loss at tiny
values, and it makes equivalent literals width-dependent, contradicting the
DEV-20 text ("literals grow, they never truncate").  The reporter's
`sext` fix with the verifier still rejecting widths >128 is the right
shape (`sextOrTrunc` would silently truncate exactly what DEV-20 rejects).

## Issue #5 — Geq/Leq arms implemented as each other: CONFIRMED

The arms (TimbdaCanonicalization.cpp:374-391) transcribe `PGEq` as
`!ltZ(b,a) || a=b` (= `a<=b` = **PLEq**) and vice versa; equality succeeds
either way, hiding the swap from equal-pair-only coverage.  Measured with
the same mirror (positive operands only — independent of #4): `geq[2,1]`
→ Fail (kernel Res 2); `geq[1,2]` → Res (kernel Fail); `leq[1,2]` → Fail
(kernel Res 1); `leq[2,1]` → Res (kernel Fail); `gt`/`lt`/equal-pairs all
correct.  Consequence as reported: these are failable FILTERS — the bug
erases valid candidates and materializes invalid ones through `RewPrim`/
`RewPrimFail`; Gallina `prim_total` and the Clight guard map
(Lower.v/Realize.v) are correct — the error is confined to the C++ corner.

## Measured failures of the documented-convention claims (`p533_expected.v`)

Run against the same built kernel; each `reflexivity` fails (the `liftE`
claim was bisected standalone for its exact diff) — these are the
counterparty pins a fix increment must turn green:

    line 17: Unable to unify "Block [(TAny, Some (VInt 7))] (Ret (VVar 0))"
             with "closeE 1 [VInt 7] captured_slot"
    line 24: Unable to unify
             "VLam TAny (Ret (VLam TAny (Block [(TAny, Some (VInt 7))] (Ret (VVar 0)))))"
             with "closeV 0 [VInt 7] (VLam TAny outer_body)"
    line 29: Unable to unify "Block [(TAny, Some (VVar 2))] (Ret (VVar 0))"
             with "liftE 1 1 captured_slot"

(`shrinkE`'s share of the defect is pinned from the kernel side in p533.v
`shrinkE_double`; its documented-side pin is derived from the same walker
arithmetic and not separately transcribed.)

## Why the gate misses #4/#5 (measured ours)

`tests/lit/canonicalize/prim-fold.mlir` is `REQUIRES: timbda-opt`, counted
UNSUPPORTED ("an honest skip, not a fake pass" — the file's own words), and
`dialect/timbda_dialect_test.cpp` only loads the dialect.  The Bazel lane
compiles `TimbdaCanonicalization.cpp` but no gate lane ever EXECUTES a
rewrite, while the corpus negative-arithmetic pins run Gallina-vs-OCaml
only.  pgeq/pleq appear in no corpus program.

## Doctrine notes

Probe evidence, not gate lanes — the pinned chain remains the sole
attestation authority.  Nothing fixed here; this record measures the bug
state before fixes so the post-fix pins have a dated counterparty.  The
`d=0` correction (ours, before the reporter's claim was adopted) is part of
the record.  #2 and #3 sit inside machinery that decisions 17/18 already
named (the multi-site trap, the hint/hint-queue drawer); #4/#5 land on the
canonicalizer corner whose executable-coverage gap is already admitted in
the lit file.

## Fix status amendment (2026-12-16, Coq-side landing)

Issues #2 and #3 are FIXED in this increment (kernel code, full gate chain);
#4 and #5 stay open at this writing - the dialect-side increment amends this
record again when it lands.  What landed:

* **#2** - the site scan carries three states (`NoSite | At | Many`,
  `Compile.v`): `Many` is absorbing, and exactness is a lemma, not a
  comment (`count_sites`, `scan_exact`, `scan_many_of_multi_site`,
  `c_multi_site_peek_traps`).  The revival shape is pinned green in
  `Compile.v` sec. 8: `c_scan_three_sites_many`,
  `c_choice_three_sites_peek_traps`, `c_choice_three_sites_refused`
  (`compile p3 50 = CTrap` - the verdict decision 17's contract demanded).
  The depth-safety note the old carrier leaned on ("shallower walks only
  return None earlier") is replaced by the exactness lemma: a truncated
  walk now answers `Many` - refusal, not a granted site.
* **#3** - all four seeded-walker callbacks use the walker's absolute
  cutoff: `liftE`/`shrinkE` (Syntax.v), `closeE` (Semantics.v), and `subE`
  (Rewriting.v - the fourth site, found by auditing every seeded walker;
  not in the report).  The counterparty pins went green in the gate corpus,
  `coq/tests/KernelTest.v` family E: closeE and liftE at `d=1`, the `d=0`
  CORRECTLY-open control, `shrinkE`/`subE` reindexing at `d=1`, the
  corrected one-binder `closeV` capture, and the end-to-end denotations -
  `capture_program` evaluates to `SOk (VInt 7)` (was the dangling
  `VVar 1`), and its `PAdd` wrapper to `SOk (VInt 15)` (was `SStuck`).
* **One correction owned by us**: the `p533x_closeV` counterparty pin as
  drafted pinned a two-lambda composition where the open residue is CORRECT
  behavior (the slot reference names a retained local binder; the draft
  never distinguished that from the defect).  Dated amendment in
  `p533_expected.v`; the corrected one-binder claim is the family E pin.
  The measured defect claims themselves stand unchanged.
* `p533.v` (the bug-state kernel pins) is deliberately STALE from here on:
  it snapshots `a6532be0`, and that is its job.  The post-fix values are
  family E, not an edit of this record.

## Fix status amendment 2 (2026-12-16, dialect-side landing, parent main@`73bdeabc`)

* **#4 fixed** - `zOf` is now `sext`: the sign reading of the kernel's Z, in a
  dated header block in `dialect/TimbdaCanonicalization.cpp`.  The DEV-20
  width rejection is KEPT (`sext` asserts for inputs wider than the 128-bit
  mirror exactly as `zext` did; `sextOrTrunc` was REFUSED - it would silently
  truncate what DEV-20 refuses).  The negative-literal rows measured here as
  misfolds now answer the kernel way.
* **#5 fixed** - the two `!` are gone from the Geq/Leq arms of
  `TimbdaCanonicalization.cpp`: the arms are direct transcriptions of
  Syntax.v 354-357 (`Geq: ltZ b a || eq`, `Leq: ltZ a b || eq`).  The Gt/Lt
  arms were direct transcriptions and stand untouched - as the probe itself
  confirmed them - and the Fig. 10 `RewGt1/RewGt2` guards (`Z.ltb b a =
  true/false`) are the Gt-pair rules, untouched: the defect was confined to
  the fold's comparison arms exactly as measured.
* **New executable lane** - `dialect/timbda_canonicalization_test.cpp`
  (cc_test `//dialect:timbda_canonicalization_test`, in the `bazel-lane.sh`
  target set, run by the bazel-native-tests lane): 14 pins driving the REAL
  23-pattern generated fold (`populateTimbdaCanonicalization` +
  `applyPatternsGreedily`) at i8/i64, verdict-for-verdict against the kernel
  `prim_total` table, negative results compared semantically
  (`getSExtValue` - attribute PRINTING is sign-ambiguous, the values are not).
  It covers the whole negative-literal quadrant of #4 (exactly p533's
  measurements, kernel-answered: `add[7,-2] = 5`, both floor-division
  quadrants `-4`, `neg`) and both directions of the #5 swap (`geq[2,1] =
  PRes 2`, `geq[1,2] = PFail` - the kernel answers this record measured
  flipped).  `p533_cxx.cpp` stays the defect record (snapshot of
  `a6532be0`, that is its job); the in-repo cc_test supersedes it as the
  live executable check.
* Gate blind spot ("Why the gate misses #4/#5"): closed at the
  pattern-pipeline level by the lane above - and the blind spot then proved
  itself the hard way.  Running the fold for the first time crashed it:
  `makeIntValue`'s width ladder chose the attribute type by value-fit but
  never resized the `APInt` to it, and the pinned MLIR asserts APInt-width ==
  type-width in `IntegerAttr::get` (BuiltinAttributes.cpp.inc:404).  No
  earlier lane ever reached that line because no earlier lane ever *ran* the
  canonicalizer.  Fixed in the same increment: exact `zextOrTrunc` under the
  ladder's own fit tests, plus an explicit assert so a wider-than-mirror
  value still crashes as DEV-20's refusal rather than truncating silently.
  The driver itself stays ledgered (docs/TOOLING.md T-006, pinned acceptance
  list), and `prim-fold.mlir` keeps its honest `REQUIRES: timbda-opt` skip
  until the binary is real.

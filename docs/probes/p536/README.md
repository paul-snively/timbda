# p536 — iter-row soundness at firing instances, measured (2026-12-18, M3 increment 4)

Probe for the denotation half of the five Fig. 13 rows: after 2026-12-17 made
the four remaining `Iter*` rows SELECTED (p535), this probe measures what each
row's soundness claim can honestly say at the instances the evaluator actually
fires (slots = nil), against the semantics the lemmas are checked with
(`coq/Semantics.v`: the `denE` Iter arm, `iter_step`, `apply_c`, `closeV` into
`VDelay`, `prim_total PCons`).  Landing = eight `RewSound_*` instance lemmas in
`coq/Denotation.v`, four dialect rows deferred -> partial (PLAN decision 27,
RULES-AUDIT § 1/§ 3 amendments).

Method (measurement-first): batch attempts with `CLOSED`/`WALL` markers and
`Abort.`-ended proofs (no claim survives a probe attempt here), then end-state
`Show` traces to see WHY a wall walls, then `landcheck.v` - the exact landing
statements and proofs, all `Qed`, compiled against the installed kernel before
the tree was touched.

Probe files, in run order:

* `sound1.v` - first battery (12 candidates + 6 concrete `Compute` heads).  The
  batch tactic was missing `intros` (a 91-line log of 12 false WALLs - the
  corrected battery is `sound4.v`); its `Compute` outputs stand (cons-once over
  the continuation, IterFail landing on the continuation at the valued-sibling
  peel).
* `sound4.v` - corrected battery (`intros; t1_norm; reflexivity`): CLOSED for
  IterFail at the direct hole with fuel pair (S^3, S^2) and for the valued-
  sibling Eq-peel at (S^4, S^4); WALL for everything that binds an opaque
  continuation.
* `sound5.v` - fuel variants + the A4 end-state trace: Seq-peel closes at
  (S^4, S^3); the IterFor-at-a-literal case closes at (S^3, S^5) (vacuous
  stuck/stuck).
* `sound7.v` - a 50-case fuel-pair sweep (25 pairs each for IterAll and IterIf,
  fuel 2-6 both sides).  Ran to TIMEOUT after 9 pairs, all WALL (`RC=124`) -
  each `t1_norm` over an opaque continuation is expensive.  Recorded as run:
  the sweep narrowed nothing further; end-state traces did.
* `sound9.v` - library inventory (`Search CTree.bind.`): the monad laws
  available at the goal relation (`bind_ret_l/r`, `bind_bind`, `bind_map`) -
  and the IA32 end state: at fuel pair (3, 2) the RHS `denE_tup` is still
  stuck on the fuel variable: no `bind (bind _ _) _` site, so `bind_bind`
  finds nothing.  (The associativity route was explored and NOT needed for any
  landed lemma.)
* `sound11.v` - the IA32b end-state trace at the corrected fuel pair.  Decisive
  wall anatomy: the lhs closure is `match cont-value with VTup vs => PRes
  (VTup (c :: vs)) | _ => PStuck` (2 branches, cons-head `c` already known);
  the RHS closure is `match pair-value with VTup [v0; VTup vs0] => ... | <8
  PStuck patterns> | _ => PStuck` (the pattern matrix merged against the
  whole pair tuple).  Semantically identical, syntactically different: the
  opaque-continuation IterAll row is a STRUCTURAL wall, not a fuel wall.
* `sound12.v` / `sound13.v` / `sound14.v` - the landing battery at firing
  instances.  CLOSED (markers in file order): IterFail Eq-peel (4,3) and
  Seq-peel (4,3) in `sound12.v`; IterFail direct hole at (4,3) and (5,4) in
  `sound13.v` ((3,2) closed in `sound4.v`); IterAll `Ret w` (4,5) in
  `sound13.v`, `Glob` (4,5) and delay-body (4,5) in `sound14.v` ((3,4) pairs
  WALL - the TupE evaluation consumes one more S than the lhs chain); IterIf
  at `rho = nil` (3,3) in `sound12.v` (CLOSED marker, helper admitted there);
  IterFor literal body (3,1)/(3,2)/(3,4) in `sound12.v`.  `sound12.v`'s
  `closeE_nil` is `Admitted` THERE ONLY, to measure whether the IterIf goal
  closes given the closure identity - it does.  `sound13.v` IIlit single-
  rewrite WALL: the first rewrite rewrites the lhs's inner and the rhs's only
  occurrences, leaving `closeV 0 rho v` vs `v`; `sound14.v` traces why.  The
  landed proof peels FIRST, then rewrites `closeV_lit` twice - `landcheck.v`
  proves that order closes, no helper.
* `landcheck.v` - the eight landing lemmas, exact statements + proofs, all
  `Qed`, RC=0 against the installed kernel.  This is the text that went into
  `coq/Denotation.v`.
* `firing.v` - the evaluator side (measured against the freshly-built kernel):
  the stuck-sibling instance FIRES (`Some (R_IterFail, Ret (VInt 2))`), and so
  does the `VLam`-body IterFor instance; the discharged instances fire as the
  lemmas state; `decompCs (Unify (Block-open) Fail) = [(HC_EqL ... HC_Hole,
  Fail)]` - the EqL leg is the only decomposition.  KernelTest.v: the direct-hole
  and SeqR-peel instances were already pinned in increment 3 (`iter_fail_direct`,
  `iter_fail_seqr_peel`); this increment adds the EqL-valued-sibling discharge
  witness (`iter_fail_eql_valued_sibling`) and two WALL witnesses
  (`iter_fail_stuck_sibling_wall`, `iter_for_lam_body_wall`).

Concrete denotation heads (from `sound12.v` `obs`, fuel 4 - `Some v` = the
observation returned its value):

| term | head |
|---|---|
| `Unify (Block [(TInt,None)] (Ret 9)) Fail` | `Some SStuck` |
| `Block nil (Unify <open-sibling> Fail)` | `Some SStuck` |
| `Iter IAll (Block nil <open-sibling>) (Ret 2)` | `Some SStuck` (NOT the continuation) |
| `Iter IAll (Block nil (Unify (Ret 7) Fail)) (Ret 2)` | `Some (SOk (VInt 2))` |
| `Iter IFor (Block nil (Ret (VLam _ (Ret 3)))) (Ret (VTup nil))` | `Some (SOk (VTup [VInt 3]))` |
| its `exists x{}` contractum | `Some SStuck` |

The last two rows are the IterFor-at-`VLam` divergence; rows 1-3 are the
stuck-sibling IterFail divergence (the fired rewrite claims the continuation).
Both families are pinned in KernelTest.v as WALL witnesses and ruled in PLAN
decision 27: the soundness vocabularies exclude them; no matcher guard.

Compile pattern (all files; aborted proofs claim nothing; `landcheck.v` is the
only one with `Qed`):

```
K=$(nix build .#timbda-kernel --print-out-paths)
nix develop .#rocq -c bash -c \
  "cd docs/probes/p536 && rocq c -Q $K/lib/coq/9.1/user-contrib/Timbda Timbda <f>.v"
```

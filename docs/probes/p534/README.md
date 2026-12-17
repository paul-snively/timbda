# p534 — the iter/choice corner, measured (2026-12-17, M3 increment 2)

Probe for the first iter-row landing: the juxtaposed `RewIter*` shape
(decision 23 (b)) forked at an `Iter` continuation, and what the pinned
ctrees machinery actually permits there.  Probe file: `p534_corner.v`
(compiles clean; the four proved rows are `Qed`, the open rows are stated
with `Abort` and claim nothing).

**Pinned ctrees.** `vellvm/ctrees` at `cabcf9bf24b0f459204a7da19ac01b7697ff04e3`
(the flake input; rocq 9.1.1).  Compile:

```
K=$(nix build .#timbda-kernel --print-out-paths)
nix develop .#rocq -c bash -c \
  'rocq c -Q $K/lib/coq/9.1/user-contrib/Timbda Timbda p534_corner.v'
```

Output: six `Print Assumptions` blocks, each `Eqdep.Eq_rect_eq.eq_rect_eq`
only (the same axiom `Bind_Br2_Dist_W` already contributed through
KernelTest.v); the `Abort` examples compile as stated walls.

## Measured rows

| row (k in `fillC k (Choice e1 e2)`) | fuel LHS / RHS | status | route |
|---|---|---|---|
| `HC_Hole`, slots `nil` | `S^3 f` / `S^4 f` | **proved** | `apply Bind_Br2_Dist_E` after `probe_cbn` |
| `HC_SeqR HC_Hole c2` | `S^4 f` / `S^5 f` | **proved** | `apply Bind_Br2_Dist2_E` (no rewriting) |
| `HC_EqR HC_Hole c2` | `S^4 f` / `S^5 f` | **proved** | `apply Bind_Br2_Dist2_E` (no rewriting) |
| `HC_SeqL c2 HC_Hole` (value prefix) | `S^4 f` / `S^5 f` | wall, deferred | candidate-side congruence (below) |
| `HC_EqL c2 HC_Hole` (value prefix) | `S^4 f` / `S^5 f` | wall, deferred | same |
| `HC_SeqL (Glob xH) HC_Hole` (non-value prefix) | `S^4 f` / `S^5 f` | wall, deferred | pull-up law (open) |

Fuel alignment is compile output, not arithmetic: juxtaposed, the RHS
consumes EXACTLY one fuel more than the LHS (the outer `Choice` layer), and
`e1`, `e2`, and the shared continuation land at the same fuel index on both
sides.  The old nested M0 transcription (`iter(b1){iter(b2){e}}`) does not
align — under nesting, one branch sits under three extra layers — one of the
reasons decision 23 (b) chose the juxtaposed printed form.

## What the normalization looks like

With `kernel_cbn`'s fixed delta list (probe-local copy `probe_cbn`, plus
`fillC`), the hole row normalizes to

```
(br2 (denE rho e1 f) (denE rho e2 f)) >>= K   ≈
br2 (denE rho e1 f >>= K) (denE rho e2 f >>= K)
```

with `K` — the `iter_step` continuation running `e` at fuel `f` — identical
on both sides: `Bind_Br2_Dist_E` verbatim.  The right-context rows normalize
to the **double-bind** shape `br2 t u >>= k >>= l` against bind-on-bind
candidates; `Bind_Br2_Dist2_E` (two `bind_br` descents, then
`coinduction S CIH; constructor; intros x; destruct x; cbn; reflexivity`)
closes each with a single `apply`.

## The interchange law, three planes

- `~` (strong bisim): raw transitions — `trans_bind_inv` + `trans_br21/22` +
  `trans_bind_l/r`, lag pairs closed by `refl_sb; apply eq_Reflexive`
  (`eq_refl` and `typeclasses eauto` fail on refl_sb's `Reflexive` side
  goal).  This was the first measured route (diag13 green).
- `≅` (equ): plain `coinduction S CIH; constructor` + `destruct x; cbn;
  reflexivity`.  This **supersedes** the Denotation.v corner note's claim
  that the route "needs ctrees' up-to-bind coinduction": the note correctly
  measured that `reflexivity` cannot close the funext gap under the bool
  binder, but the equ gfp itself closes it — no chain machinery needed.
  (`__coinduction_equ` does not exist in the pinned ctrees — measured.)
- `≈` (wbisim): transport via `equ_wbisim_subrelation`.

## Wall inventory (what does NOT work, with transcripts)

Rocq 9.1.1 `rocq c` stops at the first error, so wall probes are single-shot
or bounded with `Timeout <n> <tac>.`; all of the following were run against
the pinned kernel.

1. **Rewriting under the `br branch2` binder.** `setoid_rewrite bind_bind`
   on a juxtaposed SeqR goal: `UNDEFINED EVARS` demanding internal
   placeholders for `relation (ctree void1 B2 SResult)`, a
   `Proper (equ eq ==> ?r0 ==> ?r) CTree.bind` instance, and the branch2
   child term.  Plain `rewrite bind_bind` on the same goal: `Found no
   subterm matching "?m >>= ?k >>= ?k0"` (the LHS chain is normalized under
   match heads, not syntactically `>>=-headed` at the searched positions).
2. **≈-carrying lemmas don't dodge it.** After proving `Bind_Br2_Dist_W`,
   `rewrite Bind_Br2_Dist_W` at ≈ fails with the same UNDEFINED EVARS: the
   rewrite search reaches the candidate-side occurrences under the RHS
   `br2` head before any root spine (c29).  `apply` — which treats the
   bind chain as one pattern and never rewrites under a binder — is the
   route that closes the right-context rows.
3. **Value peeling order.** `bind (sret x) k` does NOT reduce under cbn
   (bind is a cofixpoint; Denotation.v bridge note l.95): the peel is the
   `bind_sret_l` rewrite.  And `denE rho c2 f` (c2 = `Ret (VInt 1)`)
   normalizes to a stuck `match c2 with ...` head because `c2` is not in
   the cbn delta list.  Order that exposes the `sret` head: `probe_cbn;
   cbn [c2]` (c27 dump: the reverse order, `cbn [c2]` first, is a no-op —
   c2 is buried under `fillC`/`denE`).  Then `rewrite bind_bind; rewrite
   bind_sret_l` flatten the SeqL **LHS** to the hole-row shape (c30 green,
   verified with `Show`); `rewrite bind_sret_l` without re-bracketing first
   finds no subterm (c26 transcript: `Found no subterm matching
   "x <- sret ?y;; ?c x"`), and as the first root rewrite after `cbn [c2]`
   it hits the UNDEFINED EVARS wall (c28).
4. **Blind setoid peeling costs real time.** `setoid_rewrite bind_sret_l`
   on the un-bracketed SeqL goal was killed at 75 CPU-minutes (RSS 3.7 GB)
   under the machine-discipline rules (c21); bounded as `Timeout 300` it
   returns `Error: Timeout!` (rocqworker, c25, 3571 lines).  These runs are
   why the peel probes are ordered root-first with `Show` checkpoints.
5. **The remaining semantic wall.** Flattened, the value-prefix SeqL goal is
   `br2 a b >>= K ≈ br2 (br2 a b >>= K1) (br2 a b >>= K2)` where `a`, `b`
   are syntactically shared but `K1`/`K2` differ from `K` by one context
   layer (`Block nil e1` / `Block nil e2` in the iter continuation) — the
   candidates RE-RUN the prefix per branch with different bodies, so no
   interchange lemma with shared continuations applies, and closing needs
   wbisimilarity-up-to-bind for the continuations or a hand-proved br2
   congruence at ≈.  For a NON-value prefix (`Glob xH`) there is not even a
   peel: both candidates stay `denE rho cg f >>= ...`-headed (the pull-up
   shape `X >>= (fun v => br2 (a v) (b v)) ≈ br2 (X >>= a) (X >>= b)`);
   naive wbisim coinduction stalls on lag pairs (diag9/diag10).  Candidate
   repair: the up-to-bind chain generator (`bind_chain_gen`,
   WBisim.v:574 / SBisim.v:432).  Deferred with the corner
   (RULES-AUDIT § 4, dated amendment 2026-12-17).
6. **Search inventory.** `Search br2 wbisim. Search br2 sbisim. Search br2
   equ. Search br2 proper.` against the pinned exports yields the `~`
   algebra only — `br2_idem`, `br2_spin_{l,r}`, `br2_commut`,
   `br2_stuck_{l,r}`, `br2_is_stuck`, `br2_assoc`, `br2_merge` — no
   congruence at equ/≈, no `Proper` (search2.log).
7. **General `slots`.** With `slots` a variable the pair is locked behind
   `match closeSlots rho slots with ...` (c14); `destruct (closeSlots rho
   slots)` first, then the Some arm closes by `apply Bind_Br2_Dist_E`
   (measured), while the None arm becomes `sret SStuck >>= K ≈ br2 (sret
   SStuck >>= K) (sret SStuck >>= K)` — true at ≈ (peel + `Br2_Idem_W`) but
   FALSE at ≅ (Br head vs value head), so the arm needs ≈-level plumbing
   this increment did not build.  Kernel rows stay pinned at `slots = nil`.

## Consequences recorded elsewhere

- `Bind_Br2_Dist_E` / `Bind_Br2_Dist_W` landed in `coq/Denotation.v` with a
  superseded-corner note; `RewSound_IterChoice` (hole row) landed there as
  the kernel-side soundness anchor.  `Bind_Br2_Dist2_E` stays probe-side for
  this increment.
- The dialect IterChoice row status went `deferred` → `partial`
  (discharged at `k = HC_Hole`, `slots = nil`; `soundLemmas =
  ["RewSound_IterChoice"]`); the audit vocabulary split is now 15 discharged
  / 3 partial / 17 deferred, with the new "partial" semantics documented in
  RULES-AUDIT § 7.
- The DRR-obligation scope was made explicit in RULES-AUDIT § 2: discharged/
  partial rows owe a stock-DRR pattern only if the lowering corpus fires
  them (`selected = 1`) or they lack the audit-only tag; IterChoice is
  exempt by scope (selected 0, and its `leftChoiceFreeC` guard is outside
  the DRR expressible pattern-language — a documented observation).

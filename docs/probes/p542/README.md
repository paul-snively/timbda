# p542 - the mid-loop iter wall, revisited (increment 9, 2026-12-19, PLAN decision 32)

The wall carried from p537/p538 read: "mid-loop iter candidates (no fuel
alignment found, deeper fuels non-terminating)" (PLAN decision 29(d)).  That
sentence was written under the normalization budget that decision 31 removed.
This probe re-measures the two named shapes with the chain machinery, against
the landing-11 kernel
`/nix/store/8yyadb3i87lahf35q360fl408knq0qhz-timbda-kernel-0.1.0`.

## Queue side: terminating and time-invariant (p542a)

`e_it = iter(all){block{choice{3,1}}}{7}` - the pinned IterChoice wall shape
(`iter_choice_hole_one_step` / `iter_choice_no_refire_fuel2` in KernelTest).
`eval_run k e_it = [iter(all){block{block{3}}}{7}; iter(all){block{block{1}}}{7}]`
held by `vm_compute` at k = 0 (single un-started lane), 1, 2, 3, 6, 12, 24 -
every pin 0.0 s, including fuel 24.  The lone iter lane (`eval_run 6 lA = [lA]`)
is likewise invariant.  "Deeper fuels non-terminating" was therefore a
denotation-side normalization-budget artifact, not a queue fact: the queue's
iter candidates ARE the loop candidates, kept unchanged every tick (no loop
row fires inside them; the head table cannot enter the `block{...}` bodies).

## Alignment: the row's fuel transfer IS the alignment (p542b)

First instantiation attempt failed exactly on the fuel transfer: applying
`RewSound_IterChoice` to both sides at the same fuel cannot unify - the row
reads `S^3 f -> S^4 f` (the juxtaposition re-arms each candidate iter,
measured; the row's own comment records the p534 c13 origin).  Read the other
way it is the alignment: denote fuel `S^3 f` meets leaf fuel `S^3 f` under
the row, giving the landed `Bridge_IterHC` (queue fuel 1) and `Bridge_IterHC6`
(queue fuel 6, same candidate list) - both quantified over f, not pinned at
one fuel.  Proofs: `apply RewSound_IterChoice` + Choice-arm cbn; Qed re-check
of the wbisim term dominates (2.34 s for HC6; HC's re-check ran fast).

## The looping value candidate (p542b)

`e_loop = iter(all){block{1}}{ret tup[2]}`: the direct IterAll row fires to
the cons candidate `prim_app PCons [block{1}, ret tup[2]]`, which the queue
keeps at every fuel measured (1, 2, 6 - vm_compute; the 2-ary prim's guard
refuses the `block{1}` leg, so the candidate is the lowering shape).  The
denotation side closes by chains: `iter_loop_denote` at fuel 3 answers
`sret (SOk (VTup [1; 2]))` (Iter/IterStep pins), and `iter_loop_cons_leaf`
peels the cons candidate at its exact `S^5 0` budget (29(e)'s per-instance
budgets).  `Bridge_IterLoop` spans fuel 3 (denote) / leaf 5.

## Snags measured (each cost one probe iteration)

- `apply RewSound_IterChoice` at equal fuels fails unification - the row's
  S^4 right side is load-bearing (kept here as p542a's recorded failure).
- `cbn [e_loop]` does NOT unfold a Definition-headed occurrence inside an
  equ-level goal (`Found no subterm`); plain `unfold` does (p542c variants,
  with the post-rewrite `Show.` witness in dbg2.v).  Statements written with
  concrete syntax need neither.
- The cons candidate's leg is `Block nil (Ret v)`, not `Ret v`: the
  `Denote_Prim2_E` instance pattern does not apply; the full leg-peel chain
  (App + TupE + Block-nil pins) is needed - same as the iter rows' RHS legs.
- The final App-e2 bind peel after `cbn [apply_c ...]` (third independent
  finding of the p541 pattern).

## Landing measurement (coq/Denotation.v, `-time`)

File compile 14.9 s total (was 7.32 s at landing 11): the increment-9 block
adds two `Qed.` re-checks of 2.37 s (`iter_loop_queue1`, the vm_compute
equality) and 2.34 s (`Bridge_IterHC6`, the wbisim coinduction term), three
new audit prints at ~0.35 s each, everything else ms-class.  All new lemmas
inside decision 30(d)'s 10 s budget; audits print `eq_rect_eq` alone.

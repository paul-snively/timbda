# p538 — the T8 step 3 candidate-tree bridge: measured instances before adequacy (2026-12-18)

Landed as PLAN decision 29: the queue-decomposition section of `coq/Eval.v`
(`cand_bag_choice`, `sched_append`, `eval_run_ret`, `eval_run_choice_down` +
the fuel-counterexample pins) and the candidate-tree section of
`coq/Denotation.v` (`cand_tree`, `Bridge_Choice2`, `Bridge_Fair6`,
`Bridge_App5`, `Bridge_Seq6`, `br2_congr_r_E`, `t1_eq`, the arm lemmas) plus
the audit prints in both files.  This directory keeps the measurement files;
all four compile (rocq 9.1.1 against the pinned kernel:
`rocq c -Q $K/lib/coq/9.1/user-contrib/Timbda Timbda <file>.v` in the rocq
shell).

Method honesty: the first denote draft (queue-as-ctrees reading written before
the fuel wall was known) died inside a `Show` dump of the fuel-24 spine
normalization — a 788-line partial dump, no `.vo`; it was rebuilt bottom-up
from compiles that each finished.  Nothing below claims a proof that did not
compile; the wall measurements are recorded as timeouts, not as false claims.

## p538a_decomp.v — the queue decomposition (landing text, rc=0, 1 s)

`sched_append` (queue homomorphic over append) makes the head-choice split a
one-liner (`eval_run_choice_down : eval_run (S f) (Choice a b) = eval_run f a
++ eval_run f b` — `rewrite <- sched_append; reflexivity`).  The split is
fuel-DECREASING, mirroring `Denote_Choice`.  The fuel-preserving variant is
FALSE, pinned both directions:

| pin | fact |
|---|---|
| `choice_down_measured_left` | `eval_run 1 (Choice add_arm (Glob xH)) = [add_arm; Glob xH]` — the head-choice tick is structural; the steppable lane is kept UN-stepped (only the fuel-0 closing pass runs it through `cand_bag`) |
| `choice_down_measured_right` | `eval_run 1 add_arm = [Ret (VInt 5)]` — the same lane under `eval_run 1` does fire |

## p538b_bridges.v — candidate trees and the four bridges (landing text, rc=0, 184 s)

`cand_tree` folds a queue list into a ctrees candidate set: br2 nodes, leaves
`denE nil e lf`, nil = `sret SFail` (fail-as-zero).  Bridges (all `≈`, all
printing exactly the corpus baseline axiom `Eqdep.Eq_rect_eq.eq_rect_eq`):

| instance | queue fuel | denote fuel | leaf fuel | note |
|---|---|---|---|---|
| `Bridge_Choice2` | 2 | 2 | 1 | general over both values; pure decomposition rewrite |
| `Bridge_Fair6` | 4 | 6 | 5 | the p537 fairness witness; at denote fuel 5 the add arm is still stuck (`sret SStuck`) |
| `Bridge_App5` | 5 | 5 | 5 | the determinate prim candidate at the exact S^5 budget |
| `Bridge_Seq6` | 6 | 6 | 6 | both arms exactly at 5; the arm normalization costs 146 s of the 184 s |

Machinery facts measured here (search for `br2_congr` in the file):

- ctrees registers NO Proper instance for `br2` at wbisim or equ — relation
  rewriting under a branch goal fails with UNDEFINED EVARS twice
  (`setoid_rewrite` searching `Proper (equ eq ==> ?r ==> ?r) br2`).  The
  bridge composes instead through `br2_congr_r_E`: final-chain coinduction
  (`coinduction S CIH; constructor; intros b; destruct b`), whose
  related-arm obligation closes by `apply (sub_gfp_Chain S)` — the Coinduction
  library's exported fact that every gfp is a subrelation of every chain
  element.  The arm lemmas are stated at the equ level in isolated top-level
  goals (`t1_eq` = the `t1_norm` peel loop without the transport), so no
  Proper lookup ever meets a br2.
- Leibniz (`=`) rewrites are unrestricted even on `≈` goals (they need no
  Proper instances) — the queue pins rewrite freely; only relation-level
  rewrites hit the br2 wall.  The bridges consume the pinned queues through
  `change ... with ...` (conversion), keeping the proof term out of the
  setoid machinery entirely.
- KAT bracket hijack: with `ctree_scope` open and the ctrees stack imported,
  an unconstrained `[ ... ]` parses as the KAT reification bracket —
  `Example c_ok (v : Val) : [Ret v] = [Ret v]` fails with "The term Ret v has
  type Expr while it is expected to have type car (tst ?n)" (`tst`/`car` =
  the KAT reification classes; `Search tst` finds them in `kat_reification`).
  Pinned lists spell `x :: @nil Expr` (already the KernelTest singleton
  idiom); brackets inside typed application arguments (`TupE [ ... ]`)
  resolve as lists fine.

## p538c_pins.v — the queue side, fuel by fuel (rc=0, 1 s)

| fuel | `eval_run fuel add_arm` | `eval_run fuel seq2` | `eval_run fuel oo_spine` |
|---|---|---|---|
| 1 | `[Ret (VInt 5)]` | — | — |
| 4 | `[Ret (VInt 5)]` | `[Ret (VInt 20)]` | `[Seq mul_arm sub_arm]` |
| 5 | `[Ret (VInt 5)]` | `[Ret (VInt 20)]` | `[sub_arm]` |
| 6 | — | `[Ret (VInt 20)]` | `[Ret (VInt 8)]` |
| 24 | — | — | `[Ret (VInt 8)]` |

The queue re-checks the head every tick: the spine appears in partial,
head-after-fire shape at 4 and 5 and collapses from 6 on.

## p538d_fuelwall.v — the S^5 budget wall and the fuel-6 divergence (rc=0, 156 s)

Proved here: `arm5_closeE` (arm at exact budget, 16 s), `seq2_stuck4`,
`spine5_stuck` (fast), `spine6_stuckE` (119 s).  Timed-out attempts
(`kernel_cbn`, and the prim_total-folded variant, on a prim App whose arm
fuel EXCEEDS the exact budget — killed, recorded, never claimed):

| attempt | budget | result |
|---|---|---|
| arm at fuel 5 | 60 s | done in 16 s |
| arm at fuel 6 / 7 / 8 | 60 s each | no completion |
| arm at fuel 6, foldprim variant | 120 s | no completion |
| arm at fuel 6 via a hand-written one-layer `change`, then `kernel_cbn` | 90 s | no completion (the change route does not dodge the wall) |
| fuel-24 spine via the peel loop | 150 s | no completion |

Consequences (PLAN decision 29(d/e)): bridge instances can only land at
budget-aligned fuels; the three-layer oo-spine bridge is open at its first
aligning fuel (7 — the sub arm sits at 6, beyond the wall); at fuel 6 the two
readings GENUINELY DISAGREE — queue `[Ret (VInt 8)]` (p538c) versus denotation
`sret SStuck` (proved here): the uniform-fuel denotation puts the inner arms
one fuel under budget while the queue has already fired them.  The eventual
`candidate_set (sem e)` side of the adequacy claim therefore reads
observation candidates, not bag candidates.

## What this increment does NOT claim

No general adequacy lemma: `candidate_set (eval_run e) ≅ candidate_set (sem e)`
(PLAN sec. 3 item 8) stays open, with two named walls carried forward —
mid-loop iter candidates (no fuel alignment found, deeper fuels non-terminating)
and the split-block candidates — plus the budget wall measured here.  The four
bridges are instances at pinned fuels, exactly as the RewSound_* corpus landed
its rows.

# p537 — the T8 step 2 work-queue scheduler: measurement before design (2026-12-18)

Landed as PLAN decision 28: the scheduler section of `coq/Eval.v`
(`step_any_f`/`step_es_f`, `lane_step`, `sched`, `eval_run` + the leaf lemmas)
and KernelTest family E.  This directory keeps the measurement files that
scoped it.  rocq 9.1.1 against the pinned kernel (`nix build .#timbda-kernel`).

## p537a_step.v — the lane step, and a guard-checker wall

The lane step is one tick of one candidate lane: the head table first, else a
left-to-right descent to the first buried redex (norm's congruence reads, one
fire at a time).

Measured wall (HEAD): mutual Structural recursion with a nested list leg is
rejected by the guard checker:

```
Recursive call to step_any has principal argument equal to "x" instead of "xs"
```

and the same product guard rejects even a textbook tree/forest mutual size
function (`guard_test` shape, reproduced in the file's log).  The landing
follows the kernel's own fuel-shared mutual idiom (`closeV`/`closeE` at
Semantics.v:72/84, `denE`/`iter_step`/`denE_tup` at 215/291/323): the shared
fuel argument in front, and the uniform-fuel reading keeps its meaning -
budget 1 is head-only (pinned `step_budget_head_only`), budget d+1 reaches a
depth-d redex (`step_budget_reaches_depth1`).

Measured firings (all closed with `vm_compute/reflexivity`):

| observation | fact |
|---|---|
| `step_down_block` | descent below a `Block` root reaches a delta redex the head arms miss |
| `step_leftmost` | one fire per tick; norm 2 would fire BOTH `Seq` children in one layer |
| `step_choice_descend` | a closed sibling (`Glob`) does not block descent |
| `step_head_iter_choice` | head firings pass through unchanged |
| `step_closed_inert_iter`, `step_closed_open_cons` | the p535 inert candidate and the open cons are closed lanes |
| `step_head_retry` | after a landed child the head fires `R_Seq` - norm's descended spine never re-checks (the `oo_left_assoc_norm` spine) |
| `beta_chain_probe` (Compute) | the BetaL slot-completion chain walks with no head row at the `Block` root: the `R_Subst`-shaped row fills the slot and lands `Some (Block [(TInt, Some (VInt 6))] (Seq (Ret (VInt 6)) (Ret (VVar 0))))` - descent works through the Fig. 8 walk shapes |

## p537b_sched.v — the queue: candidate sets as data

`lane_step` (Choice lane → two lanes; closed lane → `cand_bag` leaves), `sched`
(tick = map over the whole queue; budget at state k = k), `eval_run fuel e :=
sched fuel [e]`.

Measured runs:

| observation | result |
|---|---|
| `Compute eval_run 24 e_oo_left` | `[Ret (VInt 8)]` - the queue collapses the oo-spine (head-after-fire) where the corpus norm pin keeps `Seq (Ret 5) (Seq (Ret 20) (Ret 8))`; the collapsed value is the T4_sem candidate shape |
| IterChoice fork (HC_Hole) | 2 lanes - the p535 inert block-wrapped iters; `= cand_bag (norm 2 ...)` pinned |
| fairness (`Choice (Glob xH) live`) | `[Glob xH; Ret 5]` - stuck lane KEPT, live lane advanced; `= cand_bag (norm 4 ...)` pinned |
| nested fork (guard-search SeqR) | 4 candidates - the full `(1\|2) x (3\|1)` matrix; `= cand_bag (norm 4 ...)` pinned |
| valued-slot block | 2 heap-carrying candidates through `[(TAny, Some 7)]` (decision-3 read-through, as `cand_bag`) |
| p536 WALL: stuck-sibling IterFail | `[Ret (VInt 2)]` - the queue follows the row onto the continuation candidate (the WALL is the denotation-side body reading, not queue loss) |
| p536 WALL: IterFor `VLam` body | the stuck `exists x{}` contractum retained as the candidate ("the contractum is the lowering shape") |
| fuel 0 | `cand_bag` closure of the un-started run |
| open cons (`iter all` + `Glob`) | single candidate `prim_app PCons [Block nil (Ret 7); Glob xH]` - the iter row fires once, then the lane closes (no loop row) |

## p537c_corpus.v — determinacy preservation on the checker corpus

All four closed (`vm_compute/reflexivity`):

| term | result |
|---|---|
| `e_oo_blocks_fwd` (fuel 24) | `eval_run 24 = cand_bag (norm 24)` - exactly the pinned bag (a block-headed `Seq` is head-stuck for both strategies; block 1 keeps its unreducible `App` body per the corpus amendment) |
| `e_oo_blocks_rev` (fuel 24) | same agreement |
| `e_div_pp` | `[Ret (VInt 3)]` singleton |
| `iter_ifor_fires` term | `eval_run 24 = cand_bag (norm 24)` - the stuck cons2 contractum, the same single candidate the bag pin states |

No candidate growth appeared on any `det_check`-true corpus term measured.

## Design decisions taken from these measurements

1. Fuel-shared mutual fixpoints (kernel precedent) instead of the rejected
   mutual Structural shape.
2. Descent budget = remaining queue fuel (uniform-fuel idiom), not term-size
   or free descent - keeps the fuel accounting the `≈`-lemmas use.
3. Closed lanes close through `cand_bag`, so the candidate-carrying readings
   (heaps, leaves) are the existing ruling, not a new one.
4. The head-after-fire divergence from `norm` is recorded and pinned, not
   smoothed over: both readings land on ≈-equivalent candidates (discharged
   `R_Seq`/`R_Norm5` rows), and the queue side agrees with T4_sem's candidate
   on the measured determinate terms.
5. Iter loop re-entry stays denotation-side (decision 26(e) fact confirmed):
   the queue fires each row at most once per lane visit.

# p541 - the row stack as chains (increment 8, 2026-12-19, PLAN decision 31)

Context: the landing-10 close-out pinned `Denotation.v` at 405 s single-file;
the user ruled that class of cost unacceptable ("556 s -> 405 s isn't useful.
That needs to come down to a few seconds at most").  Increment 8 re-proved
the legacy row stack with decision 30's chain architecture.  All measurements
below are 2026-12-19 against the installed landing-10 kernel
`/nix/store/d0g1l4qnwmqbpx5gsaqvyf3gjs0sz1ab-timbda-kernel-0.1.0`
(`rocq c -time` per-command timing; `Set Timing.`/`Set Print Timing.` do not
exist in rocq 9.1 - the CLI flag is the way).

## Baseline anatomy (397.8 s total, per-lemma)

The 398 s `Denotation.v` run decomposed as: iter trio 54.1 + 53.8 + 53.8 s,
`RewSound_DotDot` 49.4 s, `PrimFail2` 24.6 s, `Gt1/Gt2` 24.2 s each,
`Prim2` 17.2 s, `Add` 17.0 s, `Denote_Prim2_E` 16.8 s, `IterAll` 14.0 s,
`IterFail_Eq` 10.6 s, `IsInt1` 8.8 s, `PrimFail1` 8.4 s - 377 s in eighteen
peel-loop proofs; the other ~70 definitions (bridges included) were already
ms-class.  Large `Qed.` commands (7-11 s) ride on the same eighteen: their
proof terms are huge normalized trees.

## Dead ends, measured (p540 files, kept in this directory)

- `p540_fastrows.v`: a uniform `cbv` whnf ladder over all 13 slow rows -
  hangs (rc=124 at 300 s and at 120 s; per-row split showed Add-row-style
  pure-whnf closes in 0 s but iter/DotDot rows stick on stuck-lane and
  stuck-list lanes; `l_*.v` ladder variants confirmed).  Blanket tactics are
  dead; per-row chains are required.
- Naive `repeat (progress cbv)` ladders diverge (measured earlier in the
  same session).

## p541_chain.v - the landing proofs (rc=0, 0.89 s total)

13 rows + companions compiled standalone in under a second.  Ingredients,
each sub-ms: symbolic-fuel step lemmas `Denote_App_E`, `Denote_TupE_E`,
`Denote_Iter_E`, `Denote_Unify_E`, `Denote_IterStep_IAll_E`,
`Denote_IterStep_IIf_E`, `Denote_Block_nil_E`, `Denote_Glob_E`,
`Denote_Fail_E` (`S f` - at fuel 0 everything is `sret SStuck`), definitional
denE_tup equations, four generic equ companions at symbolic rho (`Denote_
Prim1_E`, `Denote_Prim2_E` - the landed row re-proved by the same chain,
`Denote_Prim1_Fail_E`, `Denote_Prim2_Fail_E`), and `cbn [prim_total closeV]`
table reflections (`prim_total_PAdd_sym` etc.).  Every concrete row is then a
one-rewrite instance; every iter row is pins + peels.  Largest proof in the
probe: 89 ms.

## Candidate pipeline (honest sequence)

1. Candidate with 13 amended rows: 46.1 s file compile.  The `-time` table
   then exposed hidden costs that the baseline heap had masked:
   `RewSound_Cons` 25.3 s (its 0.4 s baseline number was measured *under*
   the heavy proofs above it) and `RewSound_IterFail_Seq` 11.1 s.
2. Amending those two (+ `Prim1`, `IsInt2`) and moving `Denote_Prim2_E` /
   `Denote_Seq_E` above their first use: **rc=0, 7.32 s total (`-time`),
   8-9 s wall**.  Nothing above ~1.2 s except `Bridge_Spine7` at 3.98 s (it
   fell from 8.3 s by itself; inside decision 30(d)'s 10 s budget).
3. Audits (`Print Assumptions`): all amended rows print the corpus baseline
   axiom `Eqdep.Eq_rect_eq.eq_rect_eq` alone.

## Snags (each cost one probe iteration)

- `denE rho Fail 0 ≅ sret SStuck` (fuel arm beats the Fail arm) - the Fail
  pin must state `S f` (probe error line: unify `sret SFail` vs `sret SStuck`).
- `cbn [apply_c rev]` is not enough: `rev` unfolds to `app` calls, so `app`
  must be in the delta list for `rewrite Hprim` to find the literal list.
- After `cbn [apply_c ...]` unfolds, the App-e2 bind (`r2 <- sret ...;;`)
  still needs one final `rewrite bind_sret_l. cbn [sret].` peel - `dbg1.v`
  (kept here, with its `Show.` output described in the decision log) pinned
  exactly this goal state.
- Helper names `denE_tup_nil_S`/`denE_tup_cons_S` collided with locals in
  `RealizeCorners.v` - renamed `Denote_Tup_nil_S`/`Denote_Tup_cons_S` before
  landing.

## Statements

All eighteen amended lemmas are byte-identical statements (verified by a
diff of the `Lemma ...` preamble against the landing-10 text, 18/18); only
proof bodies and dated amendment comments changed, plus the intra-file
relocation of `Denote_Prim2_E` and `Denote_Seq_E`.  Probe walls: none (no
timeout was needed for any chain proof).

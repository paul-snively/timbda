# p539 - the fast chain architecture: T8 step 3 closed at the fuel-7 spine (2026-12-19)

Landing: PLAN decision 30 (+ dated amendment 29(f)); tree changes in
`coq/Denotation.v` (fast block + `Bridge_Spine7`; amended proofs for
`seq2_closeE6`, `add5_closeE`, `ret20_closeE6`) and `coq/tests/KernelTest.v`
(audit prints).  Build effect, measured 2026-12-19 (single-file A/B against
the same installed kernel): `Denotation.v` 556 s (landing-9 text) -> 405 s
(landing text); gate kernel-lane buildPhase 8 min 58 s; gate verdict
`nix failures: 0  watchdog kills: 0` (first run: one rules-audit failure on
the `RewSound_*` ctor-row reservation, fixed by the naming change recorded
below).

## Session honesty note

The session server restarted mid-increment on 2026-12-19 and the /tmp working
files of the pre-restart probe series (p539a-p539m: the fuel curve run, the
wall attempts, the arm@6 peel that completed at 645 s, the Print dumps) were
lost.  Measurements from that transcript are quoted below as session records,
marked as such.  Every load-bearing number was re-run against the landing-9
installed kernel
(`/nix/store/psx0x4bq16pwlpagq4yvnvqdkp0jimcr-timbda-kernel-0.1.0`, rocq
9.1.1, 2 cores pinned, Strata server resident) in the anchor files here -
the arm@6 peel completion was independently re-established (980 s).
The 1800 s spine@7 peel attempt was cancelled by that restart and was NOT
re-run; it stands recorded as cancelled.

## p539a_fast_chain.v - the landing text (rc=0, 28 s standalone)

The complete increment-7 landing block compiled against the installed kernel
before the tree was touched (amended `add5_closeE` / `seq2_closeE6` /
`ret20_closeE6` proofs included, shadowing the landed names; `Print
Assumptions` on `Denote_Prim2_E`, `Denote_Seq_E`, `seq2_closeE6`,
`oo7_closeE`, `Bridge_Spine7` each prints the corpus baseline axiom
`Eqdep.Eq_rect_eq.eq_rect_eq` alone).  The chain row compiled under the name
`RewSound_Prim2_E`; it landed as `Denote_Prim2_E` because the rules-audit
gate lane reserves the `RewSound_*` prefix for ctor rows (first gate run
failed exactly there - `FAIL no RewSound_* lemma without a ctor row
[Prim2_E]` - and the rename is a pure naming fix, recorded honestly).
Prefix slices (same kernel):
pins + Ret head 0 s; `Denote_Prim2_E` ~25 s; `Denote_Seq_E` ~0 s;
arms + chains + spine bridge + prints ~3 s total.  The single over-ms
lemma is the equ companion row itself - same cost class as every landed
Fig. 10 row, and it REPLACES 146 s + 16 s of peel cost in the build.

The chain shape: `Denote_Seq_E` peels a Seq at symbolic fuel; each prim arm
rewrites on `Denote_Prim2_E` at its exact budget (`S^5 0` = 5 for add/mul,
`S^5 1` = 6 for sub) after `change` lands the literal arm on the row's
`prim_app` left side; `bind_sret_l` + `cbn [sret]` (beta+iota) expose each
next arm at the head; `denE_ret_closeE` + vm_compute prim pins close the
Ret heads.  All statements of the amended lemmas are byte-identical to the
landed ones.

## p539b_bisect.v - localizing the wall (transcript file; compiled artifact rc=0)

Same fuel-6 arm goal, different cbn delta lists (2026-12-19 runs):

| delta list | result |
| --- | --- |
| `[denE]` | progress in ~1 s (goal becomes the fuel-5 net) |
| `[denE denE_tup]` | no completion in 60 s |
| `[denE denE_tup apply_c]` | no completion in 60 s |
| full `kernel_cbn` list | no completion in 60 s (and 90-150 s variants) |
| everything EXCEPT the four fuel-fixpoint heads | 0 s |

Reading: the explosion is concrete-fuel unfolding of the mutual fixpoints
into nets whose continuations contain matches on neutral scrutinees - cbn
(cbnameless) duplicates those match branches layer on layer, and the
duplicated branches re-run the remaining nets.  Symbolic fuel (every landed
`RewSound_*` row) is immune: unfolding stops at the fuel variable.
Measured growth of the plain peels: arm@5 16 s (landed p538d), seq2@6 net
146 s (2026-12-18) / 365 s (2026-12-19 rerun, loaded machine), arm@6 645 s
(2026-12-18) / 980 s (2026-12-19 rerun) - see the anchor table.

## p539c_chain_wall.v - chain facts (rc=0, 1 s)

`Denote_Seq_E` compiled ms-class (step-lemma half).  Recorded negative:
plain `rewrite` does not reach a `denE` occurrence inside a continuation
lambda (`Tactic failure: Nothing to rewrite` on the `SOk _` arm after
`Denote_Seq_E` - goal dump quoted in the file).  This forced the
peel-then-rewrite interleaving of the landed chains.  Also recorded: the
first chain order (rewrite an App step lemma at fuel 6, THEN `kernel_cbn`)
died in the very wall it was meant to dodge - `kernel_cbn` on the rewritten
fuel-6 net: 90 s no completion (`t1_eq` variant 90 s, staged files 150 s).

## p539d_fuelcurve.v - the S^5 budget curve (rc=0, 34 s)

`add2/3/4_stuckE` (equ-peel stuck readings, fast) and `add5_closeE_curve`
(16 s class): the add arm fires exactly at fuel 5.  Fuel accounting: `App`
decrements for the head arm AND the TupE node, `denE_tup` one more unit per
element.  Companion datum: `Compute`/`vm_compute` on sub-budget arms
diverges into the ctrees observation cofix (120 s no-converge, 2026-12-19) -
stuck readings must be stated at `≅` and peeled, not computed.

## Anchor table (re-runs 2026-12-19, literal-path rocq invocations)

| entry | claim | result |
| --- | --- | --- |
| `p539r_seq2.v` | plain peel of `denE nil seq2 6` | 2026-12-18: 146 s (landed build datum); **rerun rc=0 in 365 s** (loaded machine) |
| `p539r_arm6.v` | plain peel of the arm at fuel 6 | 2026-12-18: 645 s rc=0 (session record, raw log lost); 2026-12-19 rerun attempt 1: rc=124, no completion in 900 s; attempt 2 (1800 s budget): **rc=0 in 980 s** - the completion datum re-established |
| `p539r_vmwall.v` | `vm_compute` route on the arm at fuel 6 | 2026-12-18-class: no completion (p539i series, logs lost); rerun rc=124, no completion in 900 s |
| spine@7 plain peel | the 2026-12-18 attempt at the spine net | cancelled at 1800 s by the session-server restart; NOT re-run - superseded: the chain closes the spine at ms-class (p539a) |

The arm@6 numbers read consistently: the plain peel completes, at minutes-
class cost that scales with machine load (645 s idle, 980 s loaded) and
grows per fuel unit; the `vm_compute` route does not complete at all on the
observation-coix-bearing term.  Decision 29(f)/30 therefore rests on stable
facts: the wall is budget-dependent, the growth is per-fuel multiplicative,
and every landing claim of increment 7 is proven by ms-class chain proofs
that complete regardless of machine load.

## p539e_heavy_peel_anchors.v - transcript file (compiles instantly)

The exact heavy-peel and wall entries as run (the 365-980 s proofs stand
commented out with their recorded commands and times, per the p538d
convention - probe folders must not smuggle marathon proofs into any build).

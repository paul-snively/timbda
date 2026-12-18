# p535 — the Fig. 13 evaluator wiring, measured (2026-12-17, M3 increment 3 / T8 step 1)

Probe for landing the five Fig. 13 rows into `coq/Eval.v`'s head table: the
`B[C[...]]` context-hole matcher the ctor statements quantify over, the arm's
row order, and the strategy questions the paper does not decide.  Nothing here
is a proof obligation - these are *selection* measurements for a kernel
strategy decision (docs/DESIGN-NOTES.md sec. 9, "Iter matcher strategy"); the
rows' soundness stays deferred (docs/RULES-AUDIT.md sec. 1).

Probe files, in landing order:

* `iter1.v` - the draft machinery (`decompCs` / `first_fail` / `first_choice` /
  `iter_direct` / `iter_redex`) plus a `head_redex2` wrapper.  The installed
  `head_redex` returned `None` at every `Iter` root (`| _ => None`), so the
  wrapper is *exactly* the landing insertion - which is what makes the measured
  forms portable to `KernelTest.v` section D3 unchanged.  14 cases, c1-c13.
* `iter2.v` - the three amended-corpus cases run against the LANDED kernel
  (`Timbda.Eval` with the arms; fuel 24 = corpus default): the m0
  `iter_all_shape_fires` and m2 `iter_ifor_fires` expectations were written
  from these outputs, and the two surviving stuck pins (`iter iall (ret (tupv
  1))`, `iter iif (ret 1)`) are re-measured here as `None` + identity.
* `iter3.v` - `cand_bag` on the two new normal forms: both are singletons (the
  cons App through the catch-all arm; the cons2 wrapper through the open-leaf
  arm), which is what the two `cands` corpus claims state.

Compile (all three print `Compute` results only; RC=0):

```
K=$(nix build .#timbda-kernel --print-out-paths)
nix develop .#rocq -c bash -c \
  'rocq c -Q $K/lib/coq/9.1/user-contrib/Timbda Timbda iter1.v'
```

`iter1.v` compiled against the PRE-flip kernel (draft); `iter2.v`/`iter3.v`
against the post-flip kernel.  No proofs, no `Abort` needed, no axioms:
everything is `Compute` on total functions.

## The 14 measured cases (iter1.v)

| # | input | result | what it pins |
|---|---|---|---|
| c1 | body `Fail` (iter all) | `Some (R_IterFail, cont)` | IterFail at the direct hole |
| c2 | body `Seq Fail (ret 7)` | `Some (R_IterFail, cont)` | IterFail reached through the SeqR peel |
| c3f1 | body `Choice (ret 3) (ret 1)`, fuel 1 | juxtaposed `Choice` of two iters | the p534 printed form, one firing |
| c3f2 | same, fuel 2 | **unchanged** | no re-fire: the `block{b1}` candidates are inert to the iter arm (`Block` is not a `decompCs` leg); the loop's candidate re-entry is the denotation's `iter_step` reading, not a row sequence |
| c4 | body `Seq (Choice (ret 3) (ret 1)) (ret 7)` | juxtaposed candidates keep the `Seq` suffix | the `HC_SeqR _ Fail` instance - the shape p534 PROVED sound |
| c5 | body `App (Choice (ret 3) (ret 1)) (ret 2)` | `None` | guard refusal: the only Choice focus sits at `HC_AppR`, and `leftChoiceFreeC (HC_AppR _) = false` (Syntax.v); AppL yields nothing (`ret` side decomposes to `nil`) |
| c6 | body `Seq (Choice 1 2) (Choice 3 1)` | `Some (R_IterChoice, ...)` at the SeqR cut | guard SEARCH: the SeqL focus fails its guard (sibling is a Choice), the search moves to the next ctor-order cut and does not reopen the SeqL cut at a deeper hole |
| c7 | body `Seq (Choice (ret 3) (ret 1)) Fail` | `Some (R_IterFail, cont)` | row competition on one body: ctor order (IterFail before IterChoice). Output-neutral at `≈`: the choice candidates both fail through the bind and collapse by `Br2_Idem_W` (Denotation.v) |
| c8 | `IIf`, body `ret (delay (ret 3))` | `Block nil (Block nil (ret 3))` | the IterIf row (`B[delay{e1}]` shape, comb-pinned) |
| c9 | `IAll`, body `ret 7`, cont `Glob xH` | `App (Ret (VPrim PCons)) (TupE [...; Glob xH])` | IterAll direct fill; the cons stays open (no ret-list at the operand) |
| c10 | `IFor`, body `ret 7`, cont `Glob xH` | `Block [(TAny, None)] (PCons2 [(0, B[7]), Glob xH])` | IterFor direct fill; the ctor's fresh `None` slot lands verbatim |
| c11 | `IAll`, body `ret (delay (ret 3))` | `Some (R_IterAll, cons over the delay VALUE)` | for `IAll`/`IFor` a delay IS a `Ret v` their ctors accept; only `IIf` shadows the delay shape |
| c12 | `IFor`, body `Choice (ret 1) (ret 2)` | `Some (R_IterChoice, ...)` with `Iter IFor` candidates | the Choice row quantifies `ic` freely - it fires for every comb |
| c13 | `decompCs (Seq (Choice 1 2) Fail)` | `[(HC_SeqL ... HC_Hole, Fail); (HC_SeqR HC_Hole Fail, Choice 1 2)]` | the decomposition inventory itself: ctor order, quantified side read first |

## What landed (same-day, gate-attested)

* `coq/Eval.v`: the matcher section (verbatim machinery from `iter1.v`) +
  `| Iter ic (Block slots body) cont => iter_redex ic slots body cont` ahead of
  the catch-all arm.  The norm descent `Iter ic (norm n b) (norm n r)` was
  already there; only the head arm joined.
* Dialect: the five records flip `selected = 1`, ranks 20-24 (ctor order after
  `R_PromoteR` = 19); `selected_rows` 19 -> 24, never-fired tags 8 -> 3,
  selected ctor rows 26 -> 31.  Status cells unchanged: selection is not proof.
* Corpus + `KernelTest.v` section D3 + `ChecksTest.v`: the pins quoted in the
  tables above (PLAN decision 26 (c)).

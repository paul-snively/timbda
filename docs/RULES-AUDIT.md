# Timbda-0 rule audit (RULES-AUDIT)

M0 seed of the per-rule audit rows required by `docs/VERSE-RULES.md` (header item 3:
"an entry in `docs/RULES-AUDIT.md` with tier and proof status").  At M1
(`docs/PLAN.md` § 5) `tools/rules-audit.py` becomes the generator: it diffs this file's
rows against the `audit:` tags of the `Rew` constructors in the generated `coq/RewRules.v`, the
`RuleID`/`selected_rows` tables in the generated `coq/RuleAst.v`, and the `TimbdaRule` records in
`dialect/Timbda.td` — the diff IS the completeness claim (PLAN § 11.2).  Until that tool
exists this file is hand-maintained and is the source of record for proof status.

What "status" measures:

* **T1** — the per-rule soundness statement `RewSound_<Rule> : … ⟦lhs⟧ ≈ ⟦rhs⟧` (ctrees
  weak bisimilarity), discharged per constructor in `coq/Denotation.v`.
* **T2** — the branch algebra the choice handling relies on (`br2` laws + the bind/br2
  interchange), § 4.
* **Gate check.**  PLAN § 5 M0: "T1 for ~12 core rules, T2"; VERSE-RULES § 0 calibration:
  "M0 gate: ≥ 10 full proofs".  Both are met: **15 named constructors discharged** plus
  the two PrimSchema constructors discharged at both arities the kernel primop table
  uses, plus the `br2` algebra (minus the tracked bind/br2 corner, § 4).

`tier` reproduces the `tier:` tag in `coq/Rewriting.v` and classifies the *statement*:
tier 2 = the constructor's own statement needs the evolving-heap model (`hp[v/x]`,
C-general float).  It is **not** a proof tier: a tier-1 tag does not mean "discharged at
M0" (M0's gate is the ~12-rule scope above), and a tier-1 row may still be deferred.
The deferral *cause* is the reason class of § 3.

## 1. Kernel rows — the 35 `Rew` constructors

`sel` = whether `coq/Eval.v`'s head table selects the row (`R_Prim`/`R_PrimFail` stand in
for the named Fig. 10 rows; "M2"/"M3" = selection needs that milestone's machinery).  As of
the M0 close-out (2026-11-18) the Fig. 8 rows `Subst`, `PromoteL`, `PromoteR` are selected
at a `Block` root and `Gc1` is not; see § 1's `Count` note for what that does and does not
license.  Dated amendment 2026-12-17 (T8 step 1, PLAN decision 26): the five Fig. 13 `Iter*`
rows joined the head table with the CtxC matcher (`Eval.v` iter-matcher section, probe
`docs/probes/p535/`) - selected, soundness still deferred, the same posture the Fig. 8 rows
have carried since M0.  `IsEss` = the VERSE-RULES § 0/§ 4 Essential-Verse flag: 0 for every
kernel row (Timbda-0 implements Core Verse only); the § 2 records carry it.

| ctor | rule | fig | tier | IsEss | sel | T1 status | proof / deferral reason (class of § 3) |
|---|---|---|---|---|---|---|---|
| `RewEqK1` | EqK1 | 9 | 1 | 0 | R_EqK1 | **discharged** | `RewSound_EqK1` (literal-general form: k ranges over unit/true/false/int, line 432) |
| `RewEqK2` | EqK2 | 9 | 1 | 0 | R_EqK2 | **discharged** | `RewSound_EqK2` (`Z.eqb_eq` decision on the int-literal pair) |
| `RewEqTup1` | EqTup1 | 9 | 1 | 0 | R_EqTup1 | deferred | **chain-induction (C2)**: RHS is the `eq_seq` `Seq`-chain; needs the `unify_seq`/`eq_seq` computation lemma + per-node fuel accounting |
| `RewEqTup2` | EqTup2 | 9 | 1 | 0 | R_EqTup2 | **discharged** | `RewSound_EqTup2` (`length_map` + `Nat.eqb_eq`) |
| `RewEqFail` | EqFail | 9 | 1 | 0 | R_EqFail | **discharged** | `RewSound_EqFail` (root taxonomy `root_mismatch`/`no_eq_rule_pair`; λ=λ and x=x stay SStuck, lines 441-445 — those *absent* rules are the design row of VERSE-RULES § 2) |
| `RewAdd` | Add | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_Add` (fuel `S^5 f`) |
| `RewGt1` | Gt1 | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_Gt1` (reflection lemma `prim_total_PGt_true`) |
| `RewGt2` | Gt2 | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_Gt2` (`prim_total_PGt_false`) |
| `RewIsInt1` | IsInt1 | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_IsInt1` (fuel `S^4 f`) |
| `RewIsInt2` | IsInt2 | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_IsInt2`; hypothesis on the **closed** instance (convention G1, § 5); the ctor keeps the paper's open form |
| `RewCons` | Cons | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_Cons` |
| `RewDotDot` | DotDot | 10 | 1 | 0 | R_Prim | **discharged** | `RewSound_DotDot` (kernel form: range as `VTup (map VInt (seq_z a b))`, rewritten with `closeV_map_VInt`) |
| `RewPrim` | PrimSchema (*SCHEMA record, not among the 33 named rows*) | 10 | 1 | 0 | R_Prim | **partial** | discharged at the arities the `prim_total` table uses (1 and 2): `RewSound_Prim1/Prim2`; variable-length form deferred (C2: `denE_tup` fuel needs `Nat.add (length vs) f`, stuck for a variable `length`) |
| `RewPrimFail` | PrimSchemaFail (SCHEMA record) | 10 | 1 | 0 | R_PrimFail | **partial** | same: `RewSound_PrimFail1/PrimFail2` discharged; n-ary deferred (C2) |
| `RewBetaL` | BetaL | 11 | 1 | 0 | R_BetaL | deferred | **evolving-heap (C1)**: RHS declares a `None` slot; under decision 3 that block is SStuck while the LHS (closure application) proceeds — the denotations genuinely differ until block-slot semantics exists |
| `RewBetaT` | BetaT | 11 | 1 | 0 | R_BetaT | deferred | C1; the candidate bodies close only via the promote rows |
| `RewBetaT0` | BetaT0 (kernel extension from line 475) | 11 | 1 | 0 | R_BetaT0 | **discharged** | `RewSound_BetaT0` (relies on the decision-5 fail short-circuit; fuel `S(S f)` covers the function arm only) |
| `RewSeq` | Seq | 12 | 1 | 0 | R_Seq | **discharged** | `RewSound_Seq` (fuel `S(S f) → S f`) |
| `RewNorm1` | Norm1 | 12 | 1 | 0 | R_Norm1 | deferred | **fuel rebudgeting (C3)**: node moved across the `=`/`;` boundary; needs the fuel-transfer/monotonicity lemma the T8 adequacy proof also depends on (corrected 2026-11-21: was "M2's T8" - T8 sits at M3, PLAN § 5, decision log 8 corollary) |
| `RewNorm2` | Norm2 | 12 | 1 | 0 | R_Norm2 | deferred | C3 |
| `RewNorm3` | Norm3 | 12 | 1 | 0 | R_Norm3 | deferred | C3 |
| `RewNorm4` | Norm4 | 12 | 1 | 0 | R_Norm4 | deferred | C3 (progress role, paper lines 502-503) |
| `RewNorm5` | Norm5 | 12 | 1 | 0 | R_Norm5 | deferred | C3 (de-clutter, line 504) |
| `RewHpAlpha` | HpAlpha | 12 | 1 | 0 | never | **discharged** | `RewSound_HpAlpha` = `reflexivity`: under de Bruijn a renaming *is* the identity; the head table never fires it; the named-syntax rename is the M1 dialect pattern |
| `RewLamAlpha` | LamAlpha | 12 | 1 | 0 | never | **discharged** | `RewSound_LamAlpha`, same treatment |
| `RewFloat` | Float | 12 | **2** | 0 | no (M3) | deferred | C1 + the C-general form needs the flatten-substitution lemma; kernel states C = □ with a free `sx ++ sy` merge (outermost-first slots) |
| `RewSubst` | Subst | 8 | 1 | 0 | **yes** (`R_Subst`, M0 close-out) | deferred | C1: block-slot completion semantics (decision 3); the kernel restriction (binder-free `CtxS`) is recorded at the ctor. Selected now by the head table's `Block` arm (`body_walk`), which is a *strategy* fact, not a licence: `RewSound_Subst` is still what T1 owes, and its lhs (a `None` slot) is SStuck in the M0 denotation while its rhs is not |
| `RewGc1` | Gc1 (kernel split of the paper's Gc) | 8 | 1 | 0 | no (M3/T1) | deferred | C1, plus the `dropSlot`/`shrinkE` reindexing computation lemma; the SCC (recursive-heap) form is the no-ctor record `Gc-Rec`, § 2. Stays unselected deliberately: without the reindexing lemma there is nothing to check the slot-shrinking against. ("no (M2)" resolved 2026-11-21: straight-line lowering has no dead-slot removal to do - PLAN § 8 decision 8d) |
| `RewPromoteL` | PromoteL | 8 | **2** | 0 | **yes** (`R_PromoteL`, M0 close-out) | deferred | tier 2 by statement: `hp[v/x]` is restricted to the identity via `promote_hp_ok`; the general evolving-heap form is the M3/T1 obligation. Selected now (it is the row that closes a BetaL/BetaT `x = v`), so the C1 divergence is *reachable* from `head_redex`, not just latent |
| `RewPromoteR` | PromoteR | 8 | **2** | 0 | **yes** (`R_PromoteR`, M0 close-out) | deferred | as PromoteL; kept separate because the paper rules out a swap rule (lines 425-428: `x = y` could loop) — the kernel tries the two directions as two independent matches for the same reason (`promote_dir`) |
| `RewIterFail` | IterFail | 13 | 1 | 0 | R_IterFail (2026-12-17) | **partial** (2026-12-18) | **iter/choice corner (C4)**: context-hole matcher (CtxC walk) + an `iter_step`/`closeSlots` computation lemma.  Selected 2026-12-17 (T8 step 1): the evaluator's `decompCs`/`first_fail` walk supplies the matcher half.  Amended 2026-12-18 (probe `docs/probes/p536/`): three instance rows discharged at `slots = nil`, comb general - `k = HC_Hole` (`RewSound_IterFail`, fuel pair S³/S²), `k = HC_SeqR` (`RewSound_IterFail_Seq`, S⁴/S³) and `k = HC_EqL` with a *valued* sibling (`RewSound_IterFail_Eq`, S⁴/S³).  The general CtxC family and general `slots` stay C4.  Measured wall (probe E1-E3, PLAN decision 27): the matcher's `HC_EqL` decomposition also fires this row at an open-`None`-slot sibling, but that body's denotation is `SStuck`, not `SFail` - at those instances the fired rewrite is not denotation-preserving; the partial vocabulary deliberately excludes them (no matcher guard added: the soundness claim is what narrowed, not the firing) |
| `RewIterChoice` | IterChoice | 13 | 1 | 0 | R_IterChoice (2026-12-17) | **partial** (2026-12-17) | C4, and its ctrees-side content *is* the bind/br2 interchange — § 4.  Amended 2026-12-17: the interchange is proved (`Denotation.v` `Bind_Br2_Dist_E/W`, single-bind; `docs/probes/p534/` adds the double-bind `Bind_Br2_Dist2_E`), and `RewSound_IterChoice` discharges the juxtaposed row at `k = HC_Hole`, `slots = nil`.  Still deferred inside the row: general `slots` (`destruct (closeSlots rho slots)`; the None arm is the decision-3 stuck and needs ≈-level stuck plumbing) and the non-value left-prefix family (the pull-up shape, § 4).  Amended the same day (T8 step 1): the row is now *selected* - the evaluator fires it with a guard-passing `first_choice` decomposition (probe p535 measures guard refusals and the guard-search fallthrough) - while the guard `leftChoiceFreeC` stays outside stock-DRR expressibility: evaluator selection and the DRR pattern lane are independent properties (§ 2 scope note) |
| `RewIterIf` | IterIf | 13 | 1 | 0 | R_IterIf (2026-12-17) | **partial** (2026-12-18) | C4.  Selected 2026-12-17 (T8 step 1); fires only at the comb-pinned `B[delay{e1}]` shape (`iter_if_value_operand_is_stuck` keeps its pin: a bare-`ret` body matches no arm).  Amended 2026-12-18 (probe p536): `RewSound_IterIf` discharges the instance `e1 = Ret v` with `is_lit_val v = true` at `slots = nil` (fuel pair S³/S³; continuation general) - exactly the pinned firing shape (`iter_if_delay_shape`, corpus m2).  General `e1` stays C4: `closeV` recurses into `VDelay`, so `iter_step` reads `closeE 0 rho e1` while the contractum reads `e1`; closing it needs the closure identity (mutual `Val`/`Expr` induction) - measured WALL at `rho = nil` and `rho`-general |
| `RewIterAll` | IterAll | 13 | 1 | 0 | R_IterAll (2026-12-17) | **partial** (2026-12-18) | C4.  Selected 2026-12-17 (T8 step 1); corpus pin amended the same day: `m0.texpr` `iter_all_shape_fires` measures the row's LHS firing and its cons contractum verbatim.  Amended 2026-12-18 (probe p536): three instance rows discharged at `slots = nil`, fuel pair S⁴/S⁵ - body `B[Ret v]` with continuation `Ret w` (`RewSound_IterAll`), with `Glob g` (`RewSound_IterAll_Glob`), and the delay-body shape `B[Ret (VDelay e1)]` with `Ret w` (`RewSound_IterAll_Delay`; `VDelay e1` is one of the general `v`).  Measured semantics: cons is a value only when the continuation's value is a `VTup` (it prepends onto that tuple).  Measured WALL (not fuel): the opaque-continuation form leaves the sides' `prim_total` pattern matrices merged against different stuck values (lhs: the continuation value; rhs: the whole pair tuple) |
| `RewIterFor` | IterFor | 13 | 1 | 0 | R_IterFor (2026-12-17) | **partial** (2026-12-18) | C4; its RHS also declares a `None` slot (C1 boundary).  Selected 2026-12-17 (T8 step 1); `m2-det.texpr` `iter_ifor_fires` (was `iter_ifor_absent`) measures the cons2 contractum with the ctor's fresh `None` slot.  Amended 2026-12-18 (probe p536): `RewSound_IterFor` discharges the instance `v = VInt k` at `slots = nil` (fuel pair S³/S¹; continuation general) - sound *vacuously*: neither side ever reads the continuation (`apply_c` at a non-function body is `SStuck`, and the `exists x{}` slot is the decision-3 `SStuck`).  Measured UNSOUND instance (probe E4/E5): at a `VLam` body the lhs is the cons of the applied body (`Some (SOk (VTup [VInt 3]))`) while the RHS stays `SStuck` - the contractum is the *lowering* shape and only the lowering gives the x slot a value (PLAN decision 27); the firing stays legal, the soundness claim stops at the literal-body vocabulary |

**Count, amended 2026-12-18 (iter-row instance lemmas, probe `docs/probes/p536/`,
PLAN decision 27).**  15 discharged ctors + 7 partial ctors + 13 deferred ctors = 35.
(The partial rows: the 2 SCHEMA rows at their 1-ary/2-ary arities; `RewIterChoice` at its
proved `k = HC_Hole` / `slots = nil` instance since 2026-12-17; and since 2026-12-18 the
four remaining iter rows at their firing instances - `RewIterFail` carries three instance
lemmas, `RewIterAll` three, `RewIterIf` and `RewIterFor` one each, vocabularies pinned at
the sec. 1 rows.)  Before this amendment the split was 15/3/17; the earlier wording of
this Count note (partial rows: the 2 SCHEMA rows at their 1-ary/2-ary arities, and since
2026-12-17 `RewIterChoice` at its proved `k = HC_Hole` / `slots = nil` instance — sec. 1
row, sec. 4 amendment) stands as the 2026-12-17 record.
VERSE-RULES § 7's "33 constructors" excludes the 2 SCHEMA records (its own § 3 note);
reconciliation in § 2 below.

**Selected vs discharged is not the same column, and the M0 close-out widened the gap.**
`coq/RuleAst.v`'s `selected_rows` — generated from the records since M1 item 1, formerly
hand-glued in `coq/Eval.v` — lists 19 `RuleID`s.  They stand in for 26 of the 35
ctor rows: 24 rewrite ctors (`Seq`, `Norm1-5`, `EqK1`, `EqK2`, `EqTup1`, `EqTup2`,
`EqFail`, `BetaL`, `BetaT`, `BetaT0`, `Subst`, `PromoteL`, `PromoteR` + the seven named
Fig. 10 ctors `Add`, `Gt1`, `Gt2`, `IsInt1`, `IsInt2`, `Cons`, `DotDot`, which fire through
the `R_Prim`/`R_PrimFail` arms) plus the 2 schema records themselves.  Nine ctors are
listed and never fired: `Gc1`, `Float`, the five `Iter*`, `HpAlpha`, `LamAlpha`.  Of the 24
fired rewrite ctors, 13 have a discharged `RewSound_*` (`Seq`, `EqK1`, `EqK2`, `EqTup2`,
`EqFail`, `BetaT0` and the seven named prim rows) and 11 do not (`Norm1-5`, `EqTup1`,
`BetaL`, `BetaT`, `Subst`, `PromoteL`, `PromoteR`).  Three of those eleven — Subst,
PromoteL, PromoteR — became *selectable* in this close-out while their soundness stayed
deferred (BetaL/BetaT were already in that situation).  The audit reads that as a debt made
visible, not as progress: a selected row without a soundness lemma is a strategy the
denotation does not yet license, which is why T8 (adequacy of `norm`) stays an M3
obligation and why the corpus records the binding cases as `SStuck`-vs-value divergences
instead of claiming agreement.

**Count, amended 2026-12-17 (T8 step 1, PLAN decision 26).**  The status split
15/3/17 is unchanged - selection is not proof, and no lemma moved.  What moved: the five
Fig. 13 `Iter*` rows joined `selected_rows` (ranks 20-24, ctor order), so the generated
list is 24 `RuleID`s of 27 standing in for 31 of the 35 ctor rows; 3 `RuleID`s are never
selected (`R_Gc1`, `R_HpAlpha`, `R_LamAlpha`) and 4 ctor rows stay unfired by the head
table (`Gc1`, `Float`, `HpAlpha`, `LamAlpha`).  Fired rewrite ctors are 29: the 13
discharged plus 16 without a discharged `RewSound_*` - the earlier 11, plus the four
deferred `Iter*` rows and `IterChoice`, whose partial lemma covers only its proved
`k = HC_Hole` / `slots = nil` instance (§ 4).  Two of the fired iter rows are measured in
the corpus (`iter_all_shape_fires` in `m0.texpr`, `iter_ifor_fires` in `m2-det.texpr`);
`IterFail`/`IterChoice` firing shapes are pinned in `coq/tests/KernelTest.v` section D3.

## 2. Kernel-adjacent and Essential records (no `Rew` ctor at M0)

| record | fig | tier | IsEss | status |
|---|---|---|---|---|
| `Gc-Rec` — GC's SCC form over mutually-recursive heaps | 8 | 2 | 0 | audit record, no ctor (VERSE-RULES § 3.2); M3/T1 obligation |
| `Subst-Deep` — rewriting *in place* inside slot values (the paper's `B[S ]`, `lambda x.B[S ]`) | 6/8 | 2 | 0 | audit record, no ctor (Rewriting.v context-closure note); deferred |
| `Match_*` — the 18 matching-function records | 14-15 | 2 | 1 | **deviation DEV-1**: VERSE-RULES § 4 says `match_pat` exists in `coq/Semantics.v` as the definitional basis — it does **not** exist at M0 (no `Match` node in `Syntax.v` either); pure record, M3 obligation |
| `Verify_MFun`, `Verify_MOFType`, `OFType` (+ `moftype` Core-Verse fragment) | 16 | 2-3 | 1 | audit records; rejected by the Core-Verse legality checker |
| `typeof` | — | 3 | 1 | audit record; VERSE-RULES § 4 calls it a kernel constructor with a Tier-3 admitted stub — **no such ctor or stub exists at M0** (deviation DEV-2); lands with M3's typeof rules |
| `Verify_*` — solver + v-* + split-* rows | 17 | 3 | 1 | 10 audit records (VERSE-RULES § 4.1); paper-side *incomplete* elsewhere is Fig. 18, not these |
| `Olam_Unify`, `Olam_App`, `Olam_ExiApp` | 18 | 3 | 1 | 3 audit records; the paper marks Fig. 18 incomplete |

Arithmetic for § 7's "68 records": 33 named ctor rows + 18 matching + 4 essential-verse
+ 10 verify + 3 open-lambda = 68.  This file additionally carries the 2 SCHEMA ctor rows
and the 2 kernel-adjacent records (`Gc-Rec`, `Subst-Deep`) → **72 rows** total; M1's
diff must expect 72, not 68.

The 33 named ctor rows split **26 + 7** (computed from the rows' `kernel-extension` /
`audit-only` tags by `tools/rules-audit.py` sec. 5): 26 carry a VERSE-RULES paper rule
name, 7 are kernel-side records - `Gt2`/`IsInt2` (the total-guard variants of Fig. 10's
`Gt`/`IsInt` lines, § 3's decision-3 pair), `BetaT0` (`kernel-extension:base-case`),
`Gc1` (`kernel-extension`), `PromoteR` (`kernel-extension:M3`), and the two `audit-only`
rows `HpAlpha`/`LamAlpha`.  Those last two record side conditions of the kernel's renaming
machinery rather than head rewrites: no dialect op stands for them (`pattern = "none"`,
`selected = 0`, never fired), so the audit's DRR-coverage gate (sec. 5) demands a stock-DRR
pattern for every discharged or partial ctor row *the lowering corpus fires* (`selected = 1`)
*except* rows tagged `audit-only`, and lists the two there as kernel-side facts rather than
as dialect rewrites.  (Scope note 2026-12-17, with IterChoice's partial status below: a row
the corpus never fires owes no executable pattern yet - `RewIterChoice` went partial at its
proved Coq instance while its guard `leftChoiceFreeC` sits outside stock-DRR expressibility;
its lowering lane is the M3 pdll/T8 machinery, `pattern = "pdll"`, `selected = 0`.)

## 3. Deferral reason classes

* **C1 — evolving-heap.**  Semantics.v decision 3: a block with a declared-unvalued
  (`None`) slot is SStuck in the denotation.  Rules whose RHS *creates* such slots or
  whose statement rewrites the heap (`hp[v/x]`) have LHS/RHS denotations that genuinely
  differ until block-slot semantics exists (the M2 Get/Put state-handler reading;
  promote completion).  Rows: BetaL, BetaT, Subst, Gc1, PromoteL, PromoteR, Float.  A
  soundness *statement* for these would be false today, so none is stated — and no
  `Admitted` placeholder either (§ 6).
  **M0 close-out makes C1 reachable, not latent:** the head table now *selects* BetaL,
  BetaT, Subst, PromoteL and PromoteR (`Gc1` and `Float` stay unselected), and the whole
  point of selecting them is the direction of the divergence — a `Block` with a `None`
  slot that decision 3 calls SStuck is rewritten into one whose slots are complete, so
  `norm` reaches a value where the old head table ended stuck (`KernelTest.v` section D:
  `(\x.x) 7` normalizes to `Block [(TAny, Some (VInt 7))] (Ret (VInt 7))`).  What is
  *not* claimed there: that the denotation agrees with the normal form.  An earlier draft
  of this close-out asserted `denote e 24 = denote (norm 24 e) 24` for that term; it was
  measured to be unprovable (`reflexivity`: `Unable to unify`; `vm_compute` at fuel 4:
  open goal) and machine-catastrophic (`vm_compute` at fuel 24 never finished), and the
  claim is gone from `KernelTest.v`, which now records the measurement instead.  Adequacy
  is an `≈` (Wbisim) statement with a fuel transfer — see § 3's C1 note and `KernelTest.v`'s
  comment at the `norm_beta_is_value` probes.  `head_redex` is *not* a proof of anything: T1 still owes these five
  `RewSound_*` lemmas, and until it pays them the adequacy claim (T8) for programs that
  bind is unproved, not contradicted.  What the corpus does is pin the observable shape of
  the divergence so the M2 evolving-heap semantics has something concrete to match.
* **C2 — schema/chain induction.**  EqTup1 (RHS = `Seq`-chain of length n) and the
  variable-length PrimSchema forms need induction over the argument list *together with*
  fuel accounting (`denE_tup` budget `Nat.add (length vs) f`, not a constant).  Nothing
  semantic is missing; the computation lemma is.  Note the shape/fuel split: what makes
  `closeSlots` consume `length sl` fuel is the *fold shape* of `closeSlots_aux`
  (one unit per slot), not the value `f` stands for — so a discharged row's fuel transfer
  is a bookkeeping fact about the interpreter, and re-running it at a different `f` is a
  different lemma, not the same one funded differently.
* **C3 — fuel rebudgeting.**  Norm1-Norm5 relocate evaluation nodes across `=`/`;`;
  each side consumes a different node count under uniform fuel.  Discharging them needs
  a `denE` fuel-monotonicity lemma — the same lemma the T8 adequacy draft leans on (corrected
  2026-11-21: was "M2's T8" - T8 sits at M3, PLAN § 5, decision log 8 corollary).
  Same caveat as C2: the rebudgeting is a consequence of the fold shape (`denE_seq`/
  `denE_unify` charge per node), so "fuel" here is interpreter bookkeeping; it is not a
  claim about how much evaluation the program does, and it is not fundable by choosing a
  bigger `f`.
* **C4 — iter/choice corner.**  IterFail/IterChoice/IterIf/IterAll/IterFor: the CtxC
  context-hole matcher and an `iter_step`/`closeSlots` computation lemma; IterChoice
  additionally needs the bind/br2 interchange at `≈` (§ 4).  Amended 2026-12-17: that
  interchange — C4's named prerequisite — is proved (`Bind_Br2_Dist_{E,W}` in
  `coq/Denotation.v`, plus the double-bind `Bind_Br2_Dist2_E` in `docs/probes/p534/`), and
  `RewSound_IterChoice` discharges the IterChoice row at `k = HC_Hole`, `slots = nil`.
  What remains under C4: IterFail/IterIf/IterAll/IterFor whole, the rest of the IterChoice
  context family (general `slots`; non-value left prefixes keep the pull-up shape), and the
  `iter_step`/`closeSlots` computation lemma on the general form.  Amended 2026-12-18
  (probe `docs/probes/p536/`, PLAN decision 27): the four rows moved to PARTIAL at their
  firing instances - eight instance lemmas in `coq/Denotation.v` (`RewSound_IterFail{,_Seq,_Eq}`,
  `RewSound_IterAll{,_Glob,_Delay}`, `RewSound_IterIf`, `RewSound_IterFor`), each measured
  at its fuel pair, all at `slots = nil`.  Measured walls that keep the rows from being
  discharged: the opaque-continuation IterAll pattern-merge (structural, not fuel); IterIf
  at a non-literal delay body (needs the `closeE 0 rho`-closure identity - a mutual
  `Val`/`Expr` induction); general `slots` everywhere.  Two firing families are measured NOT
  denotation-preserving and are recorded as walls, not repaired by guards: IterFail at
  `HC_EqL` with an open-`None`-slot sibling (body denotation `SStuck`, contractum the
  continuation) and IterFor at a `VLam` body (lhs a cons value, contractum the decision-3
  stuck `exists x{}` block - the contractum only the lowering can make value-preserving).

## 4. T2 — branch algebra status

* **Discharged:** `Denote_Choice` (⟦b1 b2⟧ = `br2`), `Br2_Commut_W`, `Br2_Idem_W`,
  `Br2_Assoc_W`, `Br2_StuckL_W` — all transported from ctrees' sbisim laws through
  `sbisim_wbisim_subrelation` (the two relations are different fixed points; applying a
  `~` lemma to an `≈` goal fails without the bridge).  M0 gate satisfied.
* **Tracked corner — bind/br2 interchange** (`x <- br2 p q;; k x ≈ br2 (x <- p;; k x)
  (x <- q;; k x)`, cited by VERSE-RULES § 6 as the M-algebra the first rules use):
  **stated nowhere, proved nowhere yet.**  Normalized at `≅` the two sides are
  `br branch2 (fun b => bind (if b then p else q) k)` and
  `br branch2 (fun b => if b then bind p k else bind q k)` — the lambda bodies are
  extensionally, not syntactically, equal.  **Deviation:** VERSE-RULES § 3.4 claims
  this law is "proved in ctrees"; the vendored ctrees has the sbisim `br2` algebra and
  the up-to-bind machinery (`bind_chain_gen`, WBisim.v:574) but *no* bind/br2
  distributivity lemma (grep over `theories/` is empty).  The up-to-bind coinduction is
  the known route; the corner is tracked, not believed impossible.
  *Amendment (2026-12-17, probe `docs/probes/p534/` + `coq/Denotation.v`): the corner is
  now stated and proved, and the "known route" is superseded.*  The interchange
  `br2 t u >>= k ≅ br2 (t >>= k) (u >>= k)` is `Bind_Br2_Dist_E` (`Bind_Br2_Dist_W` at `≈`)
  in `coq/Denotation.v`; the `~`-level raw-transitions proof (`trans_bind_inv` +
  `trans_br21/22` + lag closure) stands recorded in the probe.  The old note's measurement
  STANDS — at `equ` the branch2 children are extensionally but not syntactically equal, so
  plain `reflexivity` cannot close — but its consequence was wrong: the equ gfp itself
  closes the gap (`coinduction S CIH; constructor` leaves the pointwise obligation over the
  bool variable; `destruct` makes the children syntactically equal; chain reflexivity
  finishes).  No `bind_chain_gen`/up-to-bind machinery is needed for this law.  The
  right bind-chain (double-bind) form `br2 t u >>= k >>= l ≅ br2 (t >>= k >>= l)
  (u >>= k >>= l)` — the shape the juxtaposed SeqR/EqR rows actually present after
  `kernel_cbn` — is proved the same way (`Bind_Br2_Dist2_E`, probe; measured: it closes both
  rows with a single `apply`, while re-bracketing the candidates BY REWRITE hits
  `setoid_rewrite ... UNDEFINED EVARS` under the branch2 binder — a rewriting-machinery
  wall, since bypassed; superseding the increment's first mid-session note that had recorded
  HC_EqR as a measured-failing row).  Still open in the corner: the OUTER pull-up law
  `X >>= (fun v => br2 (a v) (b v)) ≈ br2 (X >>= a) (X >>= b)` for a non-value left prefix
  (`Glob` witness stays open with naive wbisim coinduction stalling on lag pairs; candidate
  repair `bind_chain_gen`), and the general-`slots` None arm (decision-3 stuck at `≈`).
* **Conflict recorded (2026-11-25, issue #1).**  The corner above has a stated form, and it
  conflicts with T2 as PLAN § 3 words it.  With `Br2_Commut_W`/`Br2_Idem_W` discharged and
  unrestricted (§ 4 above) and the ordered Fig. 13 transcription of VERSE-RULES § 3.4,
  `RewSound_IterChoice` and `RewSound_IterAll` cannot both be proved sound in this model:
  `≈` is preserved by bind, so `⟦iter(all){1|2}{⟨⟩}⟧ ≈ ⟦iter(all){2|1}{⟨⟩}⟧`, while the
  ordered rules rewrite the two terms to the distinct values `⟨1,2⟩` and `⟨2,1⟩`; `iter(if)`
  takes the same horn via its first-candidate reading.  Nothing contradicts *today*: no iter
  row is proved (C4), and no corpus case makes an ordered-tuple claim across a choice (the
  bag claims are bags).  But PLAN § 3's T2 sentence ("or commutative/idempotent/associative")
  and the § 3.4 transcription cannot both stand unrestricted.  **Ruling owed before M3's iter
  work, as a decision-log entry:** ordered candidate carrier (re-opens the discharged br2
  algebra) vs. commutativity/idempotence restricted to contexts where no `all`/`for`/`if`/`one`
  observes the choice — the route VC itself walks in print (ordered choice, `one` leftmost).
  **RULED 2026-11-26 (docs/PLAN.md decision 15): the restricted reading, materialized.**  Fig. 13's
  candidate-splitting `IterChoice` (§ 3.4) is this route's compile-side shape — choice lowers to a
  nested observable node, never a collapse; the `one`/`if` leftmost/first-candidate readings are
  policy of the runtime layer (WAMI/DCont M5, boost.context M4); ordered collapse *at compile
  time* is refused at indeterminate sites because T8's candidate-set adequacy would collapse a
  program's candidate set to a single run.  `Br2_Commut_W`/`Br2_Idem_W` stay denotation-level
  (wbisim) facts, never code-level rewrites.
  Evidence: issue #1 and its linked openverse-wiki comparison.
  *Follow-up (2026-11-27, issue #1 comment 2 + probe p532 — oracle rebuilt at the pin, suite reproduced 219/3/16, 19/19 probe pins green).*  **The paper has a two-operator structure, and decision 15's anchor sharpens from rescue to architecture.**  Fig. 22 (lines 849–877, glyph-verified from the OPLSS figure PDF) lists `⧳m` as ORDERED choice and `⊍m` as unordered choice, with unit laws and a fold law over `⧳m` — *no commutativity or idempotence law anywhere*; SCHOICE (Fig. 26 line 1073) maps the source bar to the ordered one (`ℰ렀t1 | t2렁 = 뒔t1렁 ⧳m 뒔t2렁`); Fig. 19/24’s union reading belongs to the “no choice” Timbda-0 fragment.  Consequences for this corner: (i) decision 15 STANDS — its scoping is exactly the reading of the paper's own `⊍m` on unobserved contexts — but the bag algebra is now the reading of a named paper operator, not a workaround; (ii) printed CHOICE (lines 517–518) *juxtaposes forks*, where the M0-era § 3.4 transcription nested — the bind/br2-interchange statement above inherits that nested shape and must be restated from the printed form before `RewSound_IterChoice` is attacked (VERSE-RULES § 3 dated amendment; M3 DoD obligation (i)); (iii) ordered-tuple claims cannot be phrased at `≈` at all — `≈` collapses branch order; `Br2_Commut_W` IS the collapse — so such claims need an ordered-side equivalence or carrier (M3 DoD; same drawer as Amendment A's carrier ruling).  The ordered facts are now ours, not imported: `one{1|(1/0)}` = 1 vs `one{(1/0)|1}` = stuck (probe p532) is a commutativity witness no bag corpus can express.

  *Phrasing ruling 2026-12-16 (PLAN decision 23 (b)), for consequences (ii)/(iii): (ii) stands as
  an obligation on the statement side - `RewIter*` statements will be written from the juxtaposed
  printed form at the first iter row; (iii) is ruled NOT-IN-THE-KERNEL today - the order witnesses
  are the oracle's match-first behavior (the kernel's choice semantics is determinacy-certified by
  decision 17, a recorded difference), `≈`'s collapse is what every M2 byte pin passes through, and
  no lane consumes an order-distinguishing claim yet, so an ordered carrier today buys unpinning
  with no consumer.  Order-distinguishing claims live as printed-side probe/corner records; the
  arbiter node (decision 18) is the pinned extension point should Verse-team Q-002
  (docs/VERSE-QUESTIONS.md) confirm source-side match-first semantics.*

## 5. Statement conventions (discharged rows)

1. **Fuel transfer.**  Uniform-fuel denotation (decision 2): each lemma fixes a
   residual `f`; LHS/RHS fuel is chosen so every sub-evaluation *below* the rewritten
   node sits at the same fuel on both sides.  Unify/Seq/BetaT0 rows: `S(S f)` LHS with
   `S(S f)` or `S f` RHS; prim rows: `S^4 f` (1 arg), `S^5 f` (2 args — head
   `Ret (VPrim p)` arm + `TupE` list arm + one unit per element); Choice: `S f → f`.
   A short budget appears as an unreduced `(fix denE …)` in the goal, never as an
   error.  Canonical counting: `coq/Denotation.v` header.
2. **G1 (closed-value hypotheses).**  The paper's meta-variables range over heap normal
   forms; the denotation closes values against the environment (`closeV`).  Hypotheses
   of IsInt2/Prim/PrimFail are stated on the closed instance
   (`prim_total p [closeV 0 rho v1; …] = …`); ctors keep the paper's open form.
3. **Two normalization vocabularies.**  `t1_norm` unfolds `prim_total` (rows whose RHS
   is a computed value); `t1_fold` keeps `prim_total p […]` folded (rows whose
   hypothesis is an equation about it: Gt1/Gt2/IsInt2/Prim/PrimFail rewrite against
   that form).  The `cbn` delta list must include `negb andb rev app length` (fixpoints
   only reduce when listed) and must exclude `Z.eqb`/`Z.ltb` (unfolding them destroys
   the occurrences the hypotheses rewrite against).  Hypothesis-driven boolean steps go
   through reflection lemmas (`zeqb_self_true`, `prim_total_PGt_true/_false`,
   `prim_total_PIsInt_fail`, `closeV_lit`, `closeV_map_VInt`), never goal-side
   `inversion`.
4. **PrimSchema arity convention.**  Discharged at 1 and 2 — the arities the kernel
   `prim_total` table and the head table actually use — with the n-ary generalization
   deferred (C2).  Named Fig. 10 rows are exactly the arities 1-2 instances.

## 6. `Admitted` / axiom audit (build-time evidence)

* **Zero `Admitted`** in every `coq/**/*.v` (grep-verified; deferred rows carry no
  statement rather than an admitted one).  **Zero axioms of our own** — no `Axiom`,
  `Parameter`, `Hypothesis` declarations in the Coq sources.
* `Print Assumptions` at build time (end of `coq/tests/KernelTest.v`; a
  `Denotation.v` tail too): every discharged `≈`-level lemma — and ctrees' *own*
  lemmas, e.g. `Probe.v`'s `ex_br2_commut` — prints exactly one axiom:
  `Eqdep.Eq_rect_eq.eq_rect_eq : forall (U : Type) (p : U) (Q : U -> Type) (x : Q p)
  (h : p = p), x = eq_rect p Q x p h`.
  It is inherited from ctrees' `Program`-generated definitions
  (`deps/ctrees/theories/Eq`), not introduced by Timbda.  Value-layer helpers
  (`closeV_lit`, `closeV_map_VInt`) print "Closed under the global context".
* Consequence for the claim boundary: "no axioms anywhere" is **not** the honest
  formulation; "no admitted proofs, no Timbda-introduced axioms, and a single named
  dependency on `eq_rect_eq` via the pinned ctrees layer" is.  Removing it would mean
  patching vendored ctrees (an upstream obligation, not an M0 one).
* VERSE-RULES § 0's Tier-2 calibration anticipates admitted `RewSound_*` statements;
  M0 practice (this file) records *deferrals with reason classes* instead.  The
  calibration's "M0 gate: ≥ 10 full proofs" is met with 15 discharged ctors + 2
  partials + the T2 algebra.
* Extracted-corner evidence (`tools/extract/extract.v`, compiled by the corpus corner): `Print
  Assumptions` on `Timbda.Eval.norm`, `Timbda.Eval.head_redex`, `Timbda.RuleAst.selected_rows` (the
  generated AST file since M1 item 1) and
  `Timbda.Eval.cand_bag` prints **`Closed under the global context`** for all four.  The Gallina
  evaluator the C++ side will eventually inherit carries no axiom at all — unlike the `≈`-level
  lemmas above, whose `eq_rect_eq` footprint comes from the ctrees layer.
* One corpus case has already changed a kernel *definition*: `RewDotDot`'s range materialisation
  (`Syntax.v`'s `seq_z`) was guarded `Z.ltb lo hi` and is now `Z.leb lo hi` — paper line 459 is
  inclusive on both ends and the pinned oracle agrees (`verse-semantics/reduction/Red.hs:1384`,
  `i <- [l..h]`).  `KernelTest.v`'s `dotdot_range_inclusive` / `dotdot_single_element` /
  `dotdot_descending_empty` pin the boundary, and the 64-case corpus (`tests/corpus/m0.texpr`,
  gated by `checks.corpus-differential`) is what caught it.  No discharged proof needed editing:
  `RewSound_DotDot` rewrites with `closeV_map_VInt` and keeps `map VInt (seq_z a b)` symbolic on
  both sides.

## 7. M1 reconciliation checklist (`tools/rules-audit.py`)

The checklist is a script now: `python3 tools/rules-audit.py` runs 48 checks and exits
non-zero on any failure.  At the M1 build all 48 are green, and that run is the M1
coverage claim (docs/PLAN.md § 5: every paper rule ⇒ a record + an MLIR pattern + a Rocq
ctor).  Beyond the five items below it also checks: the 72-row arithmetic and the 3
`TimbdaExtern` records; the audit-row categories 18 matching / 4 essential / 10
verification / 3 open-lambda / 2 kernel-adjacent, with no row left un-categorized; the
15/3/17 discharged/partial/deferred split (sec. 2 count; partial since 2026-12-17 includes
the IterChoice instance row); the generated-file provenance of all three
tblgen-rocq artifacts (sec. 1b/1c: every generated ctor == its record's coq* fields
re-rendered, the AstGroup defs == the generated `RuleID` block, RuleIDs == distinct
kernelTags, `selected_rows` == the records' `rank` order, manifest == record
`soundLemmas` == the kernel `RewSound_*` inventory with status-consistent counts); the
generated pdll lit skeletons (sec. 5: one FileCheck file per DRR ctor row in
`tests/lit/pdll/`, each == the record re-derivation — struct name, root op
`"timbda."+ops[0]`, populate entry — asserted against the *committed* bazel evidence
`tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc`, which
`checks.bazel-native-tests` sha256-binds to the attested bazel run); the
status column as *evidence* rather than assertion — `discharged` ⇔ a `RewSound_<rule>`
lemma in `coq/Denotation.v` (the 2 SCHEMA rows at their 1-ary and 2-ary arities),
`partial` ⇔ a kernel lemma at the row's used instantiations only (the SCHEMA lemma pairs;
since 2026-12-17 also IterChoice's single `k = HC_Hole` / `slots = nil` instance lemma —
count-consistent at 1 or 2 lemmas), `deferred` ⇔ no lemma, no orphan lemma — plus zero
`Admitted` and no `Axiom`/`Parameter`/`Hypothesis`/`Conjecture` declaration anywhere in
`coq/`; and the 23 `pattern = "drr"` ctor rows against `dialect/TimbdaPatterns.td` defs
and the generated `populateWithGenerated`, 23 each with identical names.

`TimbdaAuditSummary`'s integers are recomputed from the rows rather than trusted.  The one
value the tool cannot derive that way is `paperNamedCtors = 26`: it counts the papers' rule
names (docs/VERSE-RULES.md § 7), not rows, and the tool prints it as "not row-derivable"
instead of pretending to verify it.  `Print Assumptions` (§ 6) stays a build-time gate in
the Nix/coq corner, not part of this script; the generated-populate check reads the
*committed* evidence `tools/build/bazel-evidence/TimbdaCanonicalization.cpp.inc`
(materialized by `tools/build/bazel-lane.sh`, sha256-bound by
`checks.bazel-native-tests`; falls back to `bazel-out/…` only for ad-hoc local runs)
and skips with a note if neither exists.

1. `audit:` tag ↔ ctor ↔ § 1 row: 35/35 match, tier equal.
2. § 2 records ↔ `TimbdaRule`/`TimbdaExtern` records in `dialect/Timbda.td` (72-row
   arithmetic, § 2 note).
3. `sel` column ↔ `coq/RuleAst.v` `selected_rows`/`RuleID` (generated; 19 selectable rows of 27 `RuleID` ctors at
   M0; `corpus.py --summary` prints which fired and names the 8 never exercised).
4. Status column ↔ `RewSound_*` lemma existence + the `Print Assumptions` one-axiom
   pattern (§ 6).
5. Strategy-group column: `TimbdaRules.td` carries it per ctor row (11 distinct values);
   the tool checks each against the VERSE-RULES § 5 vocabulary (31 names), so Fig. 25's
   group names have a kernel-side counterpart to diff against.

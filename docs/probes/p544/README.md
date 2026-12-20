# p544 - the general binary-Choice adequacy: the 33(d) wall falls at `~` (increment 11, 2026-12-20, PLAN decision 34)

Increment 10 landed adequacy over the right-nested atom spine (`cspine`)
and named the wall (decision 33(d)): moving BOTH `br2` arms by an IH -
arbitrary binary `Choice` trees - "needs a new wbisim congruence or the
equ route with a left-congruence companion".  p544 probes that wall with
the landing-13 kernel `/nix/store/c28z6391gqllprfm6qwj8c4lgc3c48lw-timbda-kernel-0.1.0`
(each file compiled inside `nix develop .#devShells.x86_64-linux.rocq`
with `rocq c -time -Q <kernel> Timbda <file.v>`, 300 s timeout; rc and
elapsed recorded per file).  Outcome: the general theorem over ALL of
`frag` lands - but at the STRONG level `~` (sbisim), via two ctrees
lemmas that already existed, and the two routes named in 33(d) are
measured to be the WRONG ones.

## p544a - the equ left-congruence compiles (unused in the end)

The mirror of the landed `br2_congr_r_E` (swap the bullets: the `if b`
true arm carries the hypothesis) closes in one `coinduction S CIH`,
~1 ms; the two-sided chain `br2_congr2_E` follows by `transitivity`
(the `Equivalence_equ` instance is registered).  rc=0, audits print
`eq_rect_eq` alone.  Kept as a probe artifact: the theorem does NOT
land, because p544b shows the equ route has nothing to compose it with.

## p544b - the equ-level join fails, and WHY (measured)

For binary trees the goal pairs a LEFT-nested candidate tree
`br2 (cand_tree l1 G) (cand_tree l2 G)` with the RIGHT-nested
`cand_tree (l1 ++ l2) G`.  In the cons case both definitional peels
(`cand_tree_cons_eq`) and both arm congruences succeed, and the proof
stops exactly at the rebracketing `br2 (br2 t u) v ≅ br2 t (br2 u v)` -
which is `br2_assoc`, and `br2_assoc` exists in ctrees ONLY at `~`
(SBisim.v:1319, proved `play; inv_trans; eauto 7 with trans`) and as the
landed `Br2_Assoc_W` at `≈`.  Equ.v carries NO br2 lemma at all (grep:
zero `br2` occurrences).  The 33(b) "equ route with a left-congruence
companion" is therefore insufficient for binary trees: the companion
exists (p544a), the assoc does not.

## p544d/p544g - the coinduction pattern does NOT transfer to `~`

The landed equ congruence's `coinduction S CIH; constructor; intros b;
destruct b; cbn` pattern fails on a `~` goal ("Cannot find a relation to
rewrite" at the reflexivity bullet; rc=1, 1 s).  p544g goal archaeology
(`Show` + `Abort`): `coinduction S CIH` on `br2 t u ~ br2 t v` builds
`S : Chain (sb eq)` cleanly, but `constructor` splits into TWO sides -
a forward `[≲]` obligation and a reverse `ss (flip eq) (flip (elem S))`
obligation - each then arm-splitting into 4 goals (2 diagonal `trans l t
t'` challenges, 2 hypothesis-carrying `trans l u t'` ones).  The sb chain
is a two-sided game; the one-chain equ pattern cannot see it.

## p544h/p544i/p544j - the `play` game leaves goals for congruence

`play` on a congruence goal produces answer obligations
`exists l' u', trans l' (br2 t' u') u' /\ gfp (sb eq) t'0 u'0 /\ l = l'`
(p544h, 2 goals after play).  ctrees' own one-liner for `br2_assoc`,
`play; inv_trans; eauto 7 with trans`, runs 2.32 s on `br2_congr_r_S`
and leaves open goals (rc=1): with the hypothesis `H : u ~ v` present,
eauto cannot bridge the goal's `gfp (sb eq)` form against the
hypothesis's `sbisim`-form.  (p544j dumps the 4 post-`inv_trans` goals
for reference.)

## p544k - what DOES work at `~`: native lemmas + typeclass infrastructure

Three measurements, all first-try, all <= 17 ms:

- `reflexivity`, `transitivity u`, `now symmetry.` all close plain `~`
  goals.  Reason (read off the libraries): Coinduction.tower defines
  `gfp := inf C` with `Canonical Structure chain_gfp := {| elem := gfp
  |}` - so the gfp IS a chain element, and SBisim's `refl_sb` (348),
  `sym_sb` (366) and `square_sb` (374, "Transitive `C") instances
  resolve the RelationClasses typeclasses for `sbisim eq`.  (SBisimAlt's
  `refl_sbisim'` etc. target the ALTERNATE `sbisim'` - importing
  SBisimAlt does not rescue a plain `~` reflexivity, measured in
  p544e/p544f-era attempts: "Cannot find a relation to rewrite".)
- The congruence is ctrees' NATIVE branch congruence `sbisim_br_id`
  (SBisim.v:972): `apply sbisim_br_id. intros b; destruct b; assumption.`
  closes the two-sided `br2_congr2_S` in one apply, no coinduction, no
  play.  (`br2 t u = br branch2 (fun b => if b then t else u)` -
  CTreeDefinitions.v:123 - so the pointwise arm obligation IS the two
  IH hypotheses.)
- `br2_assoc` (SBisim.v:1319) at `~` + `transitivity` do the rebracketing
  the equ level cannot.

## p544l - the full assembly (rc=0, 1 s whole file, every command <= 1 ms)

`cand_tree_join_S` (candidate-tail induction, head generalized BEFORE the
induction so the IH applies at the SECOND head; peels are definitional
`cand_tree_cons_eq` rewrites; `cand_tree`'s nil branch `sret SFail` is
never reached because a frag's candidate list is nonempty -
`flatten_frag_cons`), then `frag_adequacy_S` by induction on `frag`
(arms moved by `br2_congr2_S`, peel by definitional `denE_choice_E`,
fuel bound `S n >= S (max ...)` closed by `lia` - `lia` does reason
about `Nat.max` of opaque atoms), and `frag_adequacy` = `eval_run_frag`
+ `sbisim_wbisim_subrelation`.  Witnesses: `gen4` (balanced 4-leaf,
3/5/1) and `gen5` (left-deep, queue fuel k = 0).  Audits print
`eq_rect_eq` alone.

Snags measured on the way (all ms-class fixes): `induction rest` keeps
the head `a` fixed - `revert a` first or the IH has the wrong head;
`as [ | IHrest c rest']` binds the IH name FIRST and the constructor
args after - the correct list pattern is `as [ | c rest' IHrest ]`
(args first, IH last, matching the landed `induction He as [... IH]`
conventions); a Definition (`gen4`) needs its own name in the cbn delta
list (`cbn [den_fuel max gen4]`) exactly like the landed `cbn [spine_fuel
csp3]` idiom; `cbn [flatten]` must run before `rewrite` in flatten
specs (the goal is `flatten (Choice e1 e2)` until then).

## Landing (decision 34)

`coq/Denotation.v` (after `Bridge_LeftNest2`): `br2_congr2_S`,
`flatten_frag_cons`, `cand_tree_join_S`, `den_fuel`, `frag_adequacy_S`,
`frag_adequacy`, witnesses `gen4`/`gen5`; audits extended (also
`KernelTest.v`).  Costs: `Denotation.v` 16.0 s -> 17.2 s single-file
against the landing-13 kernel; full `dune build` 26 s green (the
`_ ~ 1` notation-incompatible-prefix warnings are pre-existing - 9 hits
in the landing-13 gate log).  No new coinduction, no new wbisim
congruence; the strong-level statement is strictly stronger than the
`≈` target decision 33 landed over the spine.

(* Timbda-0 soundness:  T1 (`RewSound_*`) per docs/PLAN.md §3 item 1:
   "Rew_r e e' -> Wbisim (sem e) (sem e')", one statement per `Rew` constructor
   in coq/Rewriting.v.  The relation here is ctrees weak bisimilarity `≈`
   (CTree.Eq.WBisim), which is exactly the strategy-insensitive equality the
   candidate-set model uses (VERSE-RULES §6).

   Statement conventions (recorded in docs/RULES-AUDIT.md § 5):

   * Fuel transfer.  The denotation is uniform-fuel (Semantics.v decision 2);
     a rule that deletes/adds an evaluation node changes the budget by exactly
     one per node.  Each lemma therefore quantifies a residual `f` and picks
     the LHS/RHS fuel so that *every sub-evaluation below the rewritten node
     sits at the same fuel on both sides*.  E.g. Seq (Ret v) e -> e needs
     S(S f) on the left (node + value arm) and S f on the right.  Counting the
     `denE`/`denE_tup` nodes of a primitive application: the head `Ret (VPrim p)`
     arm, the `TupE` list arm and one unit per list element, so a k-argument
     primop row uses `S^4 f` (k = 1) and `S^5 f` (k = 2).  A short budget shows
     up as an unreduced `(fix denE ...)` in the goal, never as an error message.
     In the unbounded-fuel limit both sides coincide.

   * Closed-value hypotheses (convention G1).  The paper's rule meta-variables
     range over heap normal forms; the denotation closes values against the
     environment when evaluating them.  Where the rule's own hypothesis is
     sensitive to that closing (IsInt2: `isInt[x]` when x has a value; the
     Prim schema), the RewSound hypothesis is stated on the closed instance,
     mirroring the audit strategy order (Subst rewrites valued slots to their
     values before IsInt fires).  The named Fig. 10 rows (Add/Gt1/Gt2/IsInt1/
     IsInt2/Cons/DotDot) carry the constructor hypotheses verbatim, up to G1.

   * Beta-t0 relies on the fail-short-circuit in the App arm (Semantics.v
     decision 5): the rule discards `e`, so its fuel `S(S f)` only covers the
     function arm.

   Discharged here (15 named ctors + the two schema ctors at the arities the kernel
   uses, plus the T2 choice/branch algebra; partial at measured instances:
   IterChoice, and since 2026-12-18 IterFail IterAll IterIf IterFor at their
   firing instances - probe docs/probes/p536/, vocabularies pinned at each lemma):
     EqK1 EqK2 EqTup2 EqFail Add Gt1 Gt2 IsInt1 IsInt2 Cons DotDot
     Prim1 Prim2 PrimFail1 PrimFail2 Seq BetaT0 HpAlpha LamAlpha
     Denote_Choice, Br2_{Commut,Assoc,Idem,StuckL}_W, Bind_Br2_Dist_{E,W},
     IterChoice (RewSound_IterChoice at k = HC_Hole, slots = nil, 2026-12-17 -
     the bind/br2 interchange it leans on is proved just above it)
   Deferred to M3/T1 (13 ctors + the 2 schema generalizations), recorded per ctor in
   docs/RULES-AUDIT.md sections 1-3, with the reason class:
     evolving-heap (kernel decision 3 makes a `None`-slot block SStuck, so the
     LHS/RHS denotations genuinely differ until block-slot semantics exists):
       BetaL BetaT Subst Gc1 PromoteL PromoteR Float
     schema/chain induction (needs a unify_seq/eq_seq computation lemma; the
     Prim schema at a *variable-length* argument list likewise needs the
     length-indexed fuel accounting over denE_tup):
       EqTup1, Prim_n-ary, PrimFail_n-ary
     fuel rebudgeting (needs a fuel-monotonicity lemma):  Norm1 Norm2 Norm3
       Norm4 Norm5
     iter/choice corner (an iter_step/closeSlots computation lemma + the
     context-family soundness; the evaluator-side CtxC matcher landed
     2026-12-17 in Eval.v - T8 step 1 - which is selection, not this half):
       IterFail IterIf IterAll IterFor - amended 2026-12-18: these four moved
       to PARTIAL at their firing instances (eight instance lemmas below,
       probe docs/probes/p536/); what stays deferred *inside* the rows is the
       general CtxC context family, general `slots`, the opaque-continuation
       IterAll pattern-merge wall, and IterIf at a non-literal delay body.
       IterChoice
     discharged 2026-12-17 at k = HC_Hole/slots = nil (the bind/br2
     interchange at ≈ - its named prerequisite - is proved as
     Bind_Br2_Dist_{E,W}); the rest of the IterChoice context family is
     measured with its boundary in docs/probes/p534/ (see the note at the
     lemma).

   No axioms are introduced by this file: every Lemma below is proved.  The
   deferred rows carry no statement yet (a false statement would be worse than
   none - under decision 3 their LHS/RHS denotations differ on open `None`-slot
   terms).  `Print Assumptions` at the bottom shows the only axiom any row
   inherits: `Eqdep.Eq_rect_eq`, which ctrees' own coinduction/Program layer is
   built on (deps/ctrees/theories/Eq, built with Program), not anything Timbda adds.
 *)

From Stdlib Require Import ZArith List.
From Stdlib Require Import Lia.   (* increment 10 (2026-12-20): fuel-bound side conditions *)
(* Stdlib.Bool is deliberately NOT imported here: its exported `&&&` notation
   at level 40 clashes hard with the ctrees chain's level-59 requirement (a
   load-time clash in either import order).  Bool arrives transitively
   through Timbda.Syntax without its notation table. *)
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import EquNotations.
Import CTreeNotations.
Import ListNotations.
Local Open Scope ctree_scope.

Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                  Timbda.Eval.

(* ---------- shared cbn vocabulary ----------
   `bind` is a cofixpoint (CTree.subst) and does NOT reduce definitionally:
   `bind (sret x) k = k x` is unprovable by `cbv`/`reflexivity`.  Every
   computation lemma therefore (a) transports the goal to ctrees' structural
   equality `≅` (equ), where the monad law `bind_ret_l` is provable and
   admissible under `≈` through the global Proper instances, (b) rewrites with
   it, and (c) normalizes with a *fixed delta list*.  Fixpoints such as `negb`,
   `andb`, `rev` only reduce when they are in that list; `Z.eqb`/`Z.ltb` are
   deliberately kept out so that rule hypotheses can be matched against them. *)

(* Coq 9 delta lists are space-separated: `cbn [a, b]` is a syntax error. *)

(* Kernel-`sret` form of ctrees' `bind_ret_l`.  The pure arguments in this file's
   goals are headed by `Timbda.Semantics.sret` (`go (RetF x)`), while the library
   lemma's pattern is headed by the notation `Ret x` (`go (RetF x)` under another
   name); plain `rewrite` matches syntactically and finds nothing through the
   alias (measured 2026-11-23).  The bridge states the law at the kernel head, so
   the peeling loops below match it directly.  It stands before the tactics
   because Ltac resolves bare identifiers at tactic-definition time. *)
Lemma bind_sret_l {X Y : Type} (x : X) (k : X -> ctree void1 B2 Y) :
  sret x >>= k ≅ k x.
Proof.
  unfold sret. apply bind_ret_l.
Qed.

Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].

Ltac kernel_cbn_foldprim :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].

(* Full normalization: prim_total is unfolded as well.

   M2 retactor (2026-11-23, docs/DESIGN-NOTES.md § 12.2).  The original loop was
   `repeat (setoid_rewrite bind_ret_l; kernel_cbn)`.  Measured by cumulative prefix
   compiles of this file: `RewSound_Add` alone cost 94 s and 7.5 GiB of private
   memory (the file total: 708 s, 11.2 GiB), and the cost is the deep setoid
   traversal - `setoid_rewrite` explores every position under the continuations'
   lambdas and matches through the globally registered ctrees Proper instances,
   several times (once per fuel layer).  The peel below does the same work the way
   ctrees' own library proofs do it (FoldCTree.v, Head.v): normalize, then peel the
   exposed head binds with plain `rewrite` (one linear pass per layer).  It is a
   tactic change only: every lemma statement in this file is untouched. *)
Ltac t1_norm := apply equ_wbisim_subrelation; kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

(* Normalization that keeps `prim_total p [...]` folded, for rows whose
   hypothesis is an equation about it (the Fig. 10 schema rows). *)
Ltac t1_fold := apply equ_wbisim_subrelation; kernel_cbn_foldprim;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn_foldprim ]).

(* ---------- helpers ---------- *)

Lemma closeV_lit (rho : env) (v : Val) :
  is_lit_val v = true -> closeV 0 rho v = v.
Proof. destruct v; simpl; auto; discriminate. Qed.

Lemma closeV_map_VInt (rho : env) (l : list Z) :
  map (closeV 0 rho) (map VInt l) = map VInt l.
Proof.
  (* `simpl` closes the base goal itself in some builds, so the proof below is
     written as a goal-count-independent sequence rather than a 2-branch focus. *)
  induction l; simpl; try reflexivity; rewrite IHl; reflexivity.
Qed.

Lemma zeqb_self_true : forall x : Z, Z.eqb x x = true.
Proof. intros x. apply (proj2 (Z.eqb_eq x x)); reflexivity. Qed.

(* Fig. 10 reflection facts: each named primop's kernel computation, expressed
   as an equation that the rows can rewrite with. *)
Lemma prim_total_PGt_true : forall (a b : Z),
  Z.ltb b a = true -> prim_total PGt [VInt a; VInt b] = PRes (VInt a).
Proof. intros a b H. cbn [prim_total]. rewrite H. reflexivity. Qed.

Lemma prim_total_PGt_false : forall (a b : Z),
  Z.ltb b a = false -> prim_total PGt [VInt a; VInt b] = PFail.
Proof. intros a b H. cbn [prim_total]. rewrite H. reflexivity. Qed.

Lemma prim_total_PIsInt_fail : forall u : Val,
  is_int_val u = false -> prim_total PIsInt [u] = PFail.
Proof.
  intros u H. destruct u; cbn in H; try discriminate; cbn; reflexivity.
Qed.

Lemma denE_ret_S (rho : env) (v : Val) (f : nat) :
  denE rho (Ret v) (S f) = sret (SOk (closeV 0 rho v)).
Proof. reflexivity. Qed.
(* ---------- chain machinery for the Fig. 10-12 rows (2026-12-19, probe
   docs/probes/p541/, PLAN decision 31) ----------
   Decision 30's architecture applied to the row stack: each slow row is
   re-proved as a rewrite chain over these symbolic-fuel step lemmas and pins
   (peel-before-rewrite), no row normalizing a concrete-fuel net.  Measured
   before/after per row in the amendment comments (2026-12-19 `-time` run).
   *)

Lemma Denote_App_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (App e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk v1 =>
          match v1 with
          | VTup nil => sret SFail
          | _ =>
              denE rho e2 f >>= fun r2 =>
              match r2 with
              | SOk v2 => apply_c rho f v1 v2
              | SFail => sret SFail
              | SStuck => sret SStuck
              end
          end
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_TupE_E : forall (es : list Expr) (rho : env) (f : nat),
  denE rho (TupE es) (S f) ≅ denE_tup rho es nil f.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Tup_nil_S : forall (acc : list Val) (rho : env) (f : nat),
  denE_tup rho nil acc (S f) = sret (SOk (VTup (rev acc))).
Proof. reflexivity. Qed.

Lemma Denote_Tup_cons_S : forall (e : Expr) (rest : list Expr) (acc : list Val) (rho : env) (f : nat),
  denE_tup rho (e :: rest) acc (S f)
  = denE rho e f >>= fun r =>
      match r with
      | SOk v => denE_tup rho rest (v :: acc) f
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. reflexivity. Qed.

Lemma Denote_Iter_E : forall (ic : IterComb) (b r : Expr) (rho : env) (f : nat),
  denE rho (Iter ic b r) (S f)
  ≅ denE rho b f >>= fun rb =>
      match rb with
      | SOk v => iter_step rho f ic v r
      | SFail => denE rho r f
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_IterStep_IAll_E : forall (v : Val) (r : Expr) (rho : env) (f : nat),
  iter_step rho (S f) IAll v r
  ≅ denE rho r f >>= fun rr =>
      match rr with
      | SOk rv => sret (prim_sres (prim_total PCons [v; rv]))
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_IterStep_IIf_E : forall (v : Val) (r : Expr) (rho : env) (f : nat),
  iter_step rho (S f) IIf v r
  ≅ match v with VDelay e1 => denE rho e1 f | _ => sret SStuck end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Block_nil_E : forall (e : Expr) (rho : env) (f : nat),
  denE rho (Block nil e) (S f) ≅ denE rho e f.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Glob_E : forall (g : ident) (rho : env) (f : nat),
  denE rho (Glob g) f ≅ sret SStuck.
Proof. intros. destruct f; cbn; reflexivity. Qed.

Lemma Denote_Fail_E : forall (rho : env) (f : nat),
  denE rho Fail (S f) ≅ sret SFail.
Proof. intros. cbn. reflexivity. Qed.

Lemma Denote_Unify_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Unify e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk v1 =>
          denE rho e2 f >>= fun r2 =>
          match r2 with
          | SOk v2 => sret (unify_top v1 v2 f)
          | SFail => sret SFail
          | SStuck => sret SStuck
          end
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Seq_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Seq e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk _ => denE rho e2 f
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Prim1_E : forall (p : Prim) (v0 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
  ≅ denE rho (Ret v) (S (S (S (S f)))).
Proof.
  intros p v0 v rho f Hprim.
  change (prim_app p [Ret v0]) with (App (Ret (VPrim p)) (TupE [Ret v0])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres]. rewrite denE_ret_S.
  reflexivity.
Qed.

Lemma Denote_Prim2_Fail_E : forall (p : Prim) (v1 v2 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PFail ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
  ≅ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 rho f Hprim.
  change (prim_app p [Ret v1; Ret v2]) with (App (Ret (VPrim p)) (TupE [Ret v1; Ret v2])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres denE].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): the foldprim
   peel cost 16.8 s in-file; now the canonical 2-leg chain, ms-class. *)
Lemma Denote_Prim2_E : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≅ denE rho (Ret v) (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 v rho f Hprim.
  change (prim_app p [Ret v1; Ret v2]) with (App (Ret (VPrim p)) (TupE [Ret v1; Ret v2])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres]. rewrite denE_ret_S.
  reflexivity.
Qed.

Lemma Denote_Prim1_Fail_E : forall (p : Prim) (v0 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PFail ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
  ≅ denE rho Fail (S (S (S (S f)))).
Proof.
  intros p v0 rho f Hprim.
  change (prim_app p [Ret v0]) with (App (Ret (VPrim p)) (TupE [Ret v0])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres denE].
  reflexivity.
Qed.

Lemma prim_total_PAdd_sym : forall (a b : Z) (rho : env),
  prim_total PAdd [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PRes (closeV 0 rho (VInt (a + b))).
Proof. intros. cbn [prim_total closeV]. reflexivity. Qed.

Lemma prim_total_PGt_true_sym : forall (a b : Z) (rho : env),
  Z.ltb b a = true ->
  prim_total PGt [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PRes (closeV 0 rho (VInt a)).
Proof. intros a b rho H. cbn [prim_total closeV]. rewrite H. cbn. reflexivity. Qed.

Lemma prim_total_PGt_false_sym : forall (a b : Z) (rho : env),
  Z.ltb b a = false ->
  prim_total PGt [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PFail.
Proof. intros a b rho H. cbn [prim_total closeV]. rewrite H. cbn. reflexivity. Qed.

Lemma prim_total_PIsInt_sym : forall (a : Z) (rho : env),
  prim_total PIsInt [closeV 0 rho (VInt a)] = PRes (closeV 0 rho (VInt a)).
Proof. intros. cbn [prim_total closeV]. reflexivity. Qed.

Lemma prim_total_PDotDot_sym : forall (a b : Z) (rho : env),
  prim_total PDotDot [closeV 0 rho (VInt a); closeV 0 rho (VInt b)]
    = PRes (closeV 0 rho (VTup (map VInt (seq_z a b)))).
Proof. intros. cbn [prim_total closeV]. rewrite closeV_map_VInt. reflexivity. Qed.
Lemma prim_total_PCons_sym : forall (v0 : Val) (vs : list Val) (rho : env),
  prim_total PCons [closeV 0 rho v0; closeV 0 rho (VTup vs)]
    = PRes (closeV 0 rho (VTup (v0 :: vs))).
Proof. intros. cbn [prim_total closeV]. reflexivity. Qed.




(* ---------- Fig. 9 : unification rows ---------- *)

Lemma RewSound_EqK1 : forall (v : Val) (rho : env) (f : nat),
  is_lit_val v = true ->
  denE rho (Unify (Ret v) (Ret v)) (S (S f))
    ≈ denE rho (Ret v) (S (S f)).
Proof.
  (* The whole per-case discharge lives in one `;` chain: after a `;`-branch
     tactical Ltac1 shelves the sibling goals, so a `.`-terminated step would
     only run in one of them. *)
  intros v rho f H; cbn in H;
  destruct v; cbn in H; try discriminate;
  t1_norm; try (rewrite zeqb_self_true); kernel_cbn; reflexivity.
Qed.

Lemma RewSound_EqK2 : forall (v1 v2 : Val) (rho : env) (f : nat),
  is_lit_val v1 = true -> is_lit_val v2 = true -> v1 <> v2 ->
  denE rho (Unify (Ret v1) (Ret v2)) (S (S f))
    ≈ denE rho Fail (S (S f)).
Proof.
  (* One `;` chain for the same shelving reason as in RewSound_EqK1. *)
  intros v1 v2 rho f H1 H2 Hne; cbn in H1, H2;
  destruct v1, v2; cbn in H1, H2; try discriminate;
  try (exfalso; apply Hne; reflexivity);
  t1_norm; try reflexivity;
  match goal with
  | Hdiff : VInt ?a <> VInt ?b |- context[ Z.eqb ?a ?b ] =>
      destruct (Z.eqb a b) eqn:E;
      [ exfalso; apply Hdiff; f_equal; apply (proj1 (Z.eqb_eq a b)); exact E
      | try (rewrite E); kernel_cbn; reflexivity ]
  end;
  reflexivity.
Qed.

Lemma RewSound_EqTup2 : forall (vs ws : list Val) (rho : env) (f : nat),
  length vs <> length ws ->
  denE rho (Unify (Ret (VTup vs)) (Ret (VTup ws))) (S (S f))
    ≈ denE rho Fail (S (S f)).
Proof.
  intros vs ws rho f Hlen; t1_norm;
  match goal with
  | Hlen : length ?vs <> length ?ws
    |- context[ Nat.eqb (length (map (closeV 0 ?rho) ?vs))
                (length (map (closeV 0 ?rho) ?ws)) ] =>
      destruct (Nat.eqb (length (map (closeV 0 rho) vs))
                           (length (map (closeV 0 rho) ws))) eqn:E;
      [ exfalso; apply Hlen;
        pose proof (proj1 (Nat.eqb_eq _ _) E) as H2;
        rewrite !length_map in H2; exact H2
      | try (rewrite E); kernel_cbn; reflexivity ]
  end.
Qed.

Lemma RewSound_EqFail : forall (v1 v2 : Val) (rho : env) (f : nat),
  root_mismatch v1 v2 = true ->
  denE rho (Unify (Ret v1) (Ret v2)) (S (S f))
    ≈ denE rho Fail (S (S f)).
Proof.
  intros v1 v2 rho f Hm. cbn in Hm.
  destruct v1, v2; cbn in Hm; try discriminate; t1_norm; reflexivity.
Qed.

(* ---------- Fig. 10 : primitive-operation rows ---------- *)

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (17.0 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_Add : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PAdd [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt (a + b))) (S (S (S (S (S f))))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PAdd (VInt a) (VInt b) (VInt (a + b)) rho f (prim_total_PAdd_sym a b rho)).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (24.2 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_Gt1 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = true ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S (S f))))).
Proof.
  intros a b rho f H. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PGt (VInt a) (VInt b) (VInt a) rho f (prim_total_PGt_true_sym a b rho H)).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (24.2 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_Gt2 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = false ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros a b rho f H. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_Fail_E PGt (VInt a) (VInt b) rho f (prim_total_PGt_false_sym a b rho H)).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (8.8 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IsInt1 : forall (a : Z) (rho : env) (f : nat),
  denE rho (prim_app PIsInt [Ret (VInt a)]) (S (S (S (S f))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S f)))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_E PIsInt (VInt a) (VInt a) rho f (prim_total_PIsInt_sym a rho)).
  reflexivity.
Qed.

(* G1: the hypothesis is about the closed instance of the argument (convention
   above).  `prim_total_PIsInt_fail` is stated for an arbitrary value term, so
   it applies to the closed argument without inspecting how it was closed. *)
(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (0.9 s); now a chain instance of the symbolic-fuel companions above,
   ms-class. *)
Lemma RewSound_IsInt2 : forall (v : Val) (rho : env) (f : nat),
  is_int_val (closeV 0 rho v) = false ->
  denE rho (prim_app PIsInt [Ret v]) (S (S (S (S f))))
    ≈ denE rho Fail (S (S (S (S f)))).
Proof.
intros v rho f H. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_Fail_E PIsInt v rho f (prim_total_PIsInt_fail (closeV 0 rho v) H)).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (0.4 s measured in the 2026-12-19 baseline run; 25.3 s re-measured in the candidate run once the heap pressure above it was removed); now a chain instance of the symbolic-fuel companions above,
   ms-class. *)
Lemma RewSound_Cons : forall (v0 : Val) (vs : list Val) (rho : env) (f : nat),
  denE rho (prim_app PCons [Ret v0; Ret (VTup vs)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VTup (v0 :: vs))) (S (S (S (S (S f))))).
Proof.
intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PCons v0 (VTup vs) (VTup (v0 :: vs)) rho f (prim_total_PCons_sym v0 vs rho)).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (49.4 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_DotDot : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PDotDot [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VTup (map VInt (seq_z a b)))) (S (S (S (S (S f))))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PDotDot (VInt a) (VInt b) (VTup (map VInt (seq_z a b))) rho f (prim_total_PDotDot_sym a b rho)).
  reflexivity.
Qed.

(* PrimSchema rows, at the arities the kernel prim_total table actually uses
   (1 and 2).  The hypothesis is the closed instance (G1); the general
   variable-length form is deferred - see the header list. *)

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (1.3 s); now a chain instance of the symbolic-fuel companions above,
   ms-class. *)
Lemma RewSound_Prim1 : forall (p : Prim) (v0 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
    ≈ denE rho (Ret v) (S (S (S (S f)))).
Proof.
intros p v0 v rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_E p v0 v rho f Hprim).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (17.2 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_Prim2 : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret v) (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 v rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E p v1 v2 v rho f Hprim).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (8.4 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_PrimFail1 : forall (p : Prim) (v0 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PFail ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
    ≈ denE rho Fail (S (S (S (S f)))).
Proof.
  intros p v0 rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_Fail_E p v0 rho f Hprim).
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_fold peel
   (24.6 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_PrimFail2 : forall (p : Prim) (v1 v2 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PFail ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_Fail_E p v1 v2 rho f Hprim).
  reflexivity.
Qed.

(* ---------- Fig. 11 / Fig. 12 : structural rows ---------- *)

Lemma RewSound_BetaT0 : forall (e : Expr) (rho : env) (f : nat),
  denE rho (App (Ret (VTup (@nil Val))) e) (S (S f))
    ≈ denE rho Fail (S (S f)).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_Seq : forall (v : Val) (e : Expr) (rho : env) (f : nat),
  denE rho (Seq (Ret v) e) (S (S f)) ≈ denE rho e (S f).
Proof. intros. t1_norm; reflexivity. Qed.

(* HpAlpha / LamAlpha are the renaming rules: under the de Bruijn representation
   a renaming *is* the identity, so the constructor witnesses the trivial
   rewrite and soundness is `≈`-reflexivity (RULES-AUDIT note). *)
Lemma RewSound_HpAlpha :
  forall (slots : list (Ty * option Val)) (body : Expr) (rho : env) (f : nat),
  denE rho (Block slots body) f ≈ denE rho (Block slots body) f.
Proof. intros. reflexivity. Qed.

Lemma RewSound_LamAlpha : forall (t : Ty) (e : Expr) (rho : env) (f : nat),
  denE rho (Ret (VLam t e)) f ≈ denE rho (Ret (VLam t e)) f.
Proof. intros. reflexivity. Qed.

(* ---------- Fig. 6 line 336 / §6 : choice and its branch algebra ----------
   The kernel maps `b1 b2` to `br2` (Semantics.v decision 4); the candidate-set
   reading of §6 is the branch algebra below, transported from ctrees' sbisim
   laws (`~`) to `≈` through `sbisim_wbisim_subrelation`.  Applying a law to an
   sbisim lemma directly fails - `sbisim` and `wbisim` are different greatest
   fixed points - hence the explicit transport in each row. *)

Lemma Denote_Choice : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Choice e1 e2) (S f) ≈ br2 (denE rho e1 f) (denE rho e2 f).
Proof. intros. kernel_cbn; reflexivity. Qed.

Lemma Br2_Commut_W : forall (t u : ctree void1 B2 SResult),
  br2 t u ≈ br2 u t.
Proof. intros. apply sbisim_wbisim_subrelation. apply br2_commut. Qed.

Lemma Br2_Idem_W : forall (t : ctree void1 B2 SResult),
  br2 t t ≈ t.
Proof. intros. apply sbisim_wbisim_subrelation. apply br2_idem. Qed.

Lemma Br2_Assoc_W : forall (t u v : ctree void1 B2 SResult),
  br2 (br2 t u) v ≈ br2 t (br2 u v).
Proof. intros. apply sbisim_wbisim_subrelation. apply br2_assoc. Qed.

Lemma Br2_StuckL_W : forall (t : ctree void1 B2 SResult),
  br2 Stuck t ≈ t.
Proof. intros. apply sbisim_wbisim_subrelation. apply br2_stuck_l. Qed.

(* iter/choice corner (IterChoice's "the ctrees-side soundness of this rule IS the
   bind/br2 interchange", RewRules.v line 252): SUPERSEDED 2026-12-17 by
   docs/probes/p534/.  The old note measured correctly that at the `equ` level
   the two sides normalize to `br branch2 (fun b => bind (if b then p else q) k)`
   and `br branch2 (fun b => if b then bind p k else bind q k)`, whose lambda
   bodies are extensionally but not syntactically equal, so `reflexivity`
   cannot close them - but the equ gfp closes the gap itself: `coinduction S CIH`
   + `constructor` leaves the pointwise obligation over the bool variable,
   `destruct` makes both halves syntactically equal, and chain reflexivity
   (Equivalence_et/refl_t, Equ.v:221) finishes.  The "up-to-bind coinduction"
   route is not needed (docs/RULES-AUDIT.md § 4 dated amendment; the `~`-level
   raw-transitions proof stands recorded in the probe). *)

Lemma Bind_Br2_Dist_E : forall (X : Type) (t u : ctree void1 B2 X) (k : X -> ctree void1 B2 X),
  br2 t u >>= k ≅ br2 (t >>= k) (u >>= k).
Proof.
  intros X t u k.
  unfold br2. rewrite bind_br. cbn.
  coinduction S CIH.
  constructor; intros x; destruct x; cbn; reflexivity.
Qed.

Lemma Bind_Br2_Dist_W : forall (X : Type) (t u : ctree void1 B2 X) (k : X -> ctree void1 B2 X),
  br2 t u >>= k ≈ br2 (t >>= k) (u >>= k).
Proof. intros. apply equ_wbisim_subrelation. apply Bind_Br2_Dist_E. Qed.

(* RewIterChoice's soundness row at k = HC_Hole (`fillC HC_Hole e = e`),
   slots = nil, fuel per row S^3 f / S^4 f: the juxtaposed RHS consumes
   EXACTLY the one extra Choice layer and its iter continuations land at the
   same fuel index (measured: probe p534; c13 transcript).  After kernel_cbn
   the LHS is `br2 (denE rho e1 f) (denE rho e2 f) >>= K` and the RHS
   `br2 (denE rho e1 f >>= K) (denE rho e2 f >>= K)` with K identical on both
   sides - Bind_Br2_Dist_E verbatim.
   The rest of the iter-row family stays with the corner (measured boundary in
   probe p534): the RIGHT bind-chain contexts - whose kernel_cbn-normalized shape
   is the double-bind `br2 t u >>= k >>= l` - close with the double-bind form of
   the interchange, `Bind_Br2_Dist2_E` (proved in the probe by the same direct
   equ coinduction; a single `apply` discharges each row - HC_SeqR and HC_EqR
   proved, probe p534 (4b)/(4c)).  Re-bracketing the candidates BY REWRITE was
   measured failing (`setoid_rewrite bind_bind` -> UNDEFINED EVARS under the
   branch2 binder, and plain `rewrite` finds no subterm there): a rewriting-
   machinery wall, recorded and bypassed, not a disproof.  LEFT contexts with a
   VALUE prefix flatten their LHS to the hole-row shape by ROOT rewrites (`cbn
   [c2]` then `rewrite bind_bind; rewrite bind_sret_l`, probe p534 (4d)), but
   the CANDIDATE side re-runs the prefix per candidate with different
   continuations, inside the branch2 children where no rewrite reaches: a
   congruence wall (c25/c26/c28/c30 transcripts in the probe README) - those
   rows join the pull-up corner.  Non-value prefixes lack even the peel (open
   wall, candidate repair `bind_chain_gen`), and general `slots` needs
   `destruct (closeSlots rho slots)` with ≈-level stuck plumbing on the None arm
   (the Some arm closes as stated here). *)
Lemma RewSound_IterChoice : forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC HC_Hole (Choice e1 e2))) e) (S (S (S f)))
  ≈ denE rho (Choice (Iter ic (Block nil (fillC HC_Hole (Block nil e1))) e)
                     (Iter ic (Block nil (fillC HC_Hole (Block nil e2))) e))
       (S (S (S (S f)))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  kernel_cbn.
  apply Bind_Br2_Dist_E.
Qed.

(* ---------- Fig. 13 iter rows at their FIRING INSTANCES (probe
   docs/probes/p536/, measured 2026-12-18) ----------

   The four rows went SELECTED on 2026-12-17 (the Eval.v matcher half of C4);
   what the denotation owes each row is a soundness lemma at the instances the
   matcher actually fires - slots = nil, direct-fill or single-peel contexts -
   not the general context family.  Every lemma below is a partial-vocabulary
   proof: it covers exactly the instantiation listed at it (the vocabulary also
   pins the contexts these shapes are: `Fail` = fillC HC_Hole Fail,
   `Seq Fail c2` = fillC (HC_SeqR c2) Fail, `Unify (Ret v) Fail` =
   fillC (HC_EqL (Ret v)) Fail).  The fuel pairs are measured, never derived:
   each is a pair at which the peeling (kernel_cbn + bind_sret_l) leaves the
   two sides syntactically equal; the walls at other pairs are in the probe
   log (the minimum measured pair per row).

   Measured semantics the instances lean on (Semantics.v `denE`/`iter_step`,
   `prim_total`):
   - the Iter arm evaluates the continuation at the fuel the Iter arm passed
     the BODY (the SFail arm shares `n`), so the body chain Iter/Block/focus
     must all see S-headed fuel before the peel reaches the branch - hence the
     (S^3, S^2)-style pairs for the direct hole and (S^4, S^3) for one peel;
   - `iter(all)` conses ONCE: `prim_total PCons [body-value; cont-value]`, a
     value only when the continuation's value is itself a VTup (the cons
     prepends onto that tuple); at a stuck continuation both sides are SStuck;
   - `iter(for)` applies the body value to `()` (apply_c at the empty tuple)
     and the contractum's declared-unvalued `exists x{}` slot makes its RHS
     SStuck (decision 3): at a NON-function body the row is sound vacuously
     (stuck/stuck - the corpus shape); at a VLam body the lhs is the cons of
     the applied body while the RHS stays stuck - measured probe heads E4/E5
     (`Some (SOk (VTup [VInt 3]))` vs `Some SStuck`), recorded as a wall in
     docs/RULES-AUDIT.md sec. 1: the contractum is the lowering shape, and
     only the lowering (external IR) gives the x slot its value.

   Still open after this increment (measured WALLs, probe README): general
   `slots` (closeSlots destruct + None-arm stuck plumbing); the general CtxC
   context family; opaque-continuation IterAll (after peeling the sides'
   prim_total pattern matrices merge against DIFFERENT stuck values - the lhs
   matches the continuation value, the RHS the whole pair tuple: a structural
   wall, not fuel); and IterIf at a non-literal delay body - closeV recurses
   into VDelay (`VDelay e => VDelay (closeE d rho e)`), so iter_step reads
   `closeE 0 rho e1` while the contractum reads `e1`: closing general e1 needs
   the closure identity `closeE 0 nil e = e` (or the rho-general closure
   compatibility), a mutual Val/Expr induction this file does not yet carry.
   A stuck-sibling firing family is also measured (probe E1-E3): the matcher's
   HC_EqL decomposition fires IterFail at `B[C[fail]]` with an open-`None`-slot
   sibling, but that body's denotation is SStuck (not SFail), so at those
   instances the fired rewrite is not denotation-preserving - the soundness
   lemmas here land at the value-sibling instance only (PLAN decision 27). *)

Lemma RewSound_IterFail : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S (S f))) ≈ denE rho e (S (S f)).
Proof. intros. t1_norm; reflexivity. Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (0.4 s baseline; 11.1 s re-measured in the candidate run); now a chain instance of the symbolic-fuel companions above,
   ms-class. *)
Lemma RewSound_IterFail_Seq : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof.
intros ic rho c2 e f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite Denote_Seq_E.
  rewrite Denote_Fail_E. rewrite bind_sret_l. cbn [sret].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (10.6 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IterFail_Eq : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof.
  intros ic rho v e f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite Denote_Unify_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Fail_E. rewrite bind_sret_l. cbn [sret].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (14.0 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IterAll : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S (S f))))).
Proof.
  intros rho v w f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret v); Ret w]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret v); Ret w])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_cons_S. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (54.1 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IterAll_Glob : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S (S f))))).
Proof.
  intros rho v g f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite Denote_Glob_E. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret v); Glob g]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret v); Glob g])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_cons_S. rewrite Denote_Glob_E. rewrite bind_sret_l. cbn [sret].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a t1_norm peel
   (53.8 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IterAll_Delay : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S (S f))))).
Proof.
  intros rho e1 w f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret (VDelay e1)); Ret w])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_cons_S. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 31; statement unchanged): was a kernel_cbn peel loop
   (53.8 s); now a chain over the symbolic-fuel step lemmas below, ms-class. *)
Lemma RewSound_IterIf : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof.
  intros rho v e2 f H. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IIf_E. cbn [closeV closeE]. rewrite denE_ret_S.
  rewrite (closeV_lit rho v H). rewrite (closeV_lit rho v H).
  rewrite Denote_Block_nil_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite (closeV_lit rho v H).
  reflexivity.
Qed.

Lemma RewSound_IterFor : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e])) (S f).
Proof. intros. t1_norm; reflexivity. Qed.

(* ---------- candidate trees: the eval_run side of T8's adequacy ----------
   (T8 step 3, 2026-12-18, probe docs/probes/p538/, PLAN decision 29.)
   `eval_run` (Eval.v) returns candidate SETS as lists.  `cand_tree` reads
   such a list as a ctrees candidate set: br2 nodes (the kernel's branching
   operator - the same node Denote_Choice produces), leaves the candidates
   evaluated in the empty environment at a leaf fuel.  nil is sret SFail
   (fail-as-zero, PLAN T2).  The four bridges below are MEASURED instances -
   queue fuel, denote fuel and leaf fuel pinned by computation, the queue
   collapse by vm_compute - not the general adequacy statement, which
   remains open.  Two named walls (docs/probes/p538/): mid-loop iter
   candidates have no aligned fuel; and kernel_cbn normalization of a prim
   App explodes once its arm fuel exceeds the exact S^5 budget (arm at 5:
   16 s; arms at 6, 7, 8: no completion in 60-120 s, foldprim variant
   included), so instances can only land at budget-aligned fuels.
   (2026-12-19 dated amendment, probe docs/probes/p539/, PLAN decision 30:
   the wall is a NORMALIZATION-BUDGET artifact, not a fuel-alignment
   impossibility - the plain arm@6 peel completes (measured 645 s on
   2026-12-18; 980 s on the 2026-12-19 rerun under memory load, which a
   900 s budget just missed), cost growing ~x4-5 per fuel unit
   (16 s / 146 s / 645 s), and the fuel-7 spine
   closes in ms-class chain cost as `Bridge_Spine7` lands below.  The
   fuel-6 disagreement between queue and uniform-fuel denotation stands as
   pinned; the general adequacy statement stays open.) *)
Fixpoint cand_tree (es : list Expr) (lf : nat) : ctree void1 B2 SResult :=
  match es with
  | nil => sret SFail
  | e :: nil => denE nil e lf
  | e :: rest => br2 (denE nil e lf) (cand_tree rest lf)
  end.

(* head-choice fork at arbitrary values, queue fuel 2, leaf fuel 1 - the
   fuel-decreasing decomposition (Eval.v eval_run_choice_down, eval_run_ret)
   mirrored at br2 *)
Lemma Bridge_Choice2 : forall (a b : Val),
  denE nil (Choice (Ret a) (Ret b)) 2
    ≈ cand_tree (eval_run 2 (Choice (Ret a) (Ret b))) 1.
Proof.
  intros a b.
  rewrite eval_run_choice_down, !eval_run_ret.
  cbn [app cand_tree]. t1_norm. reflexivity.
Qed.

(* the p537 fairness witness (stuck lane + prim lane, queue fuel 4): the
   bridge holds at denote fuel 6 / leaf fuel 5 - the arms sit at the 2-ary
   prim budget exactly as RewSound_Prim2 requires; at denote fuel 5 the add
   arm is still stuck (probe d_add4_stuck: fuel exhaustion answers
   sret SStuck).

   Composition note (measured): ctrees registers no Proper instance for br2
   at wbisim or equ - setoid rewriting under a br2 goal fails with UNDEFINED
   EVARS twice (searched `Proper (equ eq ==> ?r ==> ?r) br2`).  The gap
   closes the way ctrees' own coinduction proofs do it: a br2 congruence by
   final-chain coinduction whose related-arm obligation discharges through
   the Coinduction library's sub_gfp_Chain (every gfp is a subrelation of
   every chain element); the arms normalize at the equ level in isolated
   top-level goals, where the t1_norm peeling has no br2 in context and no
   Proper lookups. *)
Definition fair4_expr : Expr :=
  Choice (Glob xH) (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])).

Example fair4_queue : eval_run 4 fair4_expr
  = (Glob xH) :: (Ret (VInt 5)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma br2_congr_r_E : forall (t u v : ctree void1 B2 SResult),
  u ≅ v -> br2 t u ≅ br2 t v.
Proof.
  intros t u v H. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - reflexivity.
  - apply (sub_gfp_Chain S); exact H.
Qed.

(* t1_norm's peeling loop alone (no ≈ transport): for lemmas stated at the
   equ level, so their bind occurrences never sit under a br2. *)
Ltac t1_eq := kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

(* ---------- fast chains for the bridge layer (2026-12-19, probe
   docs/probes/p539/, PLAN decision 30) ----------
   Decision 29(d) measured `kernel_cbn` peels growing ~x4-5 per fuel unit on
   concrete-fuel prim arms (arm@5: 16 s; seq2@6: 146 s; arm@6: 645 s).  The
   p539 delta-list bisection localizes the mechanism: at concrete fuel the
   unfoldings materialize nested neutral matches inside continuations, and
   `cbn` (cbnameless) duplicates those match branches per layer - on the
   fuel-6 arm goal `cbn [denE]` alone is ~1 s, while adding `apply_c` /
   `denE_tup` to the delta list stops completing.  Symbolic fuel is immune:
   unfolding stops at the fuel variable, which is why the landed `RewSound_*`
   rows are ms-class.  The block below therefore proves every bridge-layer
   fact from (1) head pins, (2) one equ companion of the landed
   `RewSound_Prim2` row, proved once at symbolic fuel - it covers every
   2-ary prim including PAdd - (3) a symbolic-fuel `Seq` step lemma (the
   `Denote_Choice` pattern), and (4) vm_compute prim-table pins.  `prim_app`
   unfolds definitionally to the arm shape, so `change` lands each arm on
   the row's left side.  Interleaving note (measured, probe p539dbg1):
   `rewrite` does not reach a `denE` occurrence inside a continuation
   lambda, so each peel (`bind_sret_l` + beta/iota) must expose the next arm
   at the head before rewriting it. *)

(* kernel prim-table pins (vm_compute, ms-class) *)
Lemma prim_total_PAdd_5 : prim_total PAdd [VInt 2; VInt 3] = PRes (VInt 5).
Proof. vm_compute. reflexivity. Qed.

Lemma prim_total_PMul_20 : prim_total PMul [VInt 4; VInt 5] = PRes (VInt 20).
Proof. vm_compute. reflexivity. Qed.

Lemma prim_total_PSub_8 : prim_total PSub [VInt 9; VInt 1] = PRes (VInt 8).
Proof. vm_compute. reflexivity. Qed.

(* Ret head, fuel-independent *)
Lemma denE_ret_closeE : forall (v : Val) (f : nat),
  denE nil (Ret v) (S f) ≅ sret (SOk (closeV 0 nil v)).
Proof. intros. rewrite denE_ret_S. reflexivity. Qed.

(* Relocated 2026-12-19 (decision 31): `Denote_Prim2_E` (the equ companion of
   the Fig. 10 `RewSound_Prim2` row) and `Denote_Seq_E` moved up into the
   chain machinery section - the Fig. 10-12 rows above the fast block now
   rewrite with them. *)

(* amended proof 2026-12-19 (decision 30; statement unchanged): was a 16 s
   `t1_eq` peel (decision 29(d)); now a row instance, ms-class. *)
Lemma add5_closeE :
  denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5
    ≅ sret (SOk (VInt 5)).
Proof.
  change (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
    with (prim_app PAdd [Ret (VInt 2); Ret (VInt 3)]).
  rewrite (Denote_Prim2_E PAdd (VInt 2) (VInt 3) (VInt 5) nil 0 prim_total_PAdd_5).
  rewrite denE_ret_closeE. cbn [closeV Z.add]. reflexivity.
Qed.

Lemma mul5_closeE :
  denE nil (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])) 5
    ≅ sret (SOk (VInt 20)).
Proof.
  change (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))
    with (prim_app PMul [Ret (VInt 4); Ret (VInt 5)]).
  rewrite (Denote_Prim2_E PMul (VInt 4) (VInt 5) (VInt 20) nil 0 prim_total_PMul_20).
  rewrite denE_ret_closeE. cbn [closeV Z.mul]. reflexivity.
Qed.

(* the arm that decision 29(d)'s budget wall put out of reach: it lands as a
   row instance at its S^5 1 = 6 budget, ms-class *)
Lemma sub6_closeE :
  denE nil (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])) 6
    ≅ sret (SOk (VInt 8)).
Proof.
  change (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)]))
    with (prim_app PSub [Ret (VInt 9); Ret (VInt 1)]).
  rewrite (Denote_Prim2_E PSub (VInt 9) (VInt 1) (VInt 8) nil 1 prim_total_PSub_8).
  rewrite denE_ret_closeE. cbn [closeV Z.sub]. reflexivity.
Qed.

Lemma ret8_closeE7 : denE nil (Ret (VInt 8)) 7 ≅ sret (SOk (VInt 8)).
Proof. rewrite denE_ret_closeE. cbn [closeV]. reflexivity. Qed.

Lemma ret5_closeE : denE nil (Ret (VInt 5)) 5 ≅ sret (SOk (VInt 5)).
Proof. t1_eq. reflexivity. Qed.

Lemma Bridge_Fair6 :
  denE nil fair4_expr 6 ≈ cand_tree (eval_run 4 fair4_expr) 5.
Proof.
  change (eval_run 4 fair4_expr) with ((Glob xH) :: (Ret (VInt 5)) :: @nil Expr).
  cbn [cand_tree]. unfold fair4_expr.
  transitivity (br2 (denE nil (Glob xH) 5)
    (denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5)).
  - apply Denote_Choice.
  - apply equ_wbisim_subrelation. apply br2_congr_r_E.
    transitivity (sret (SOk (VInt 5))).
    + apply add5_closeE.
    + symmetry. apply ret5_closeE.
Qed.

(* single-candidate determinate instances (the T4_sem candidate shape): the
   prim App collapses in the queue at its first tick; the two-lane Seq after
   both arms have fired.  The denotation side must sit at the exact S^5 prim
   budget: the App bridge lands at fuel 5, the Seq bridge at fuel 6 (both
   arms exactly at 5; its arm normalization measured 146 s).  The
   three-layer oo-spine stays open: its first aligning fuel (7) puts the
   sub arm at 6, beyond the budget wall; at fuel 6 the readings genuinely
   differ (queue [Ret (VInt 8)] where the uniform-fuel denotation is
   sret SStuck - pinned in the probe). *)
Definition add_expr : Expr :=
  App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]).

Example add_queue : eval_run 5 add_expr = (Ret (VInt 5)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma Bridge_App5 :
  denE nil add_expr 5 ≈ cand_tree (eval_run 5 add_expr) 5.
Proof.
  change (eval_run 5 add_expr) with ((Ret (VInt 5)) :: @nil Expr).
  cbn [cand_tree]. unfold add_expr.
  apply equ_wbisim_subrelation.
  transitivity (sret (SOk (VInt 5))).
  - apply add5_closeE.
  - symmetry. apply ret5_closeE.
Qed.

Definition seq2 : Expr :=
  Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
      (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])).

Example seq2_queue : eval_run 6 seq2 = (Ret (VInt 20)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

(* amended proof 2026-12-19 (decision 30; statement unchanged): the 146 s
   `t1_eq` peel (decision 29(b)/(d)) replaced by the Denote_Seq_E chain,
   ms-class.  The peel's measured cost is kept in the probe log. *)
Lemma seq2_closeE6 : denE nil seq2 6 ≅ sret (SOk (VInt 20)).
Proof.
  unfold seq2.
  rewrite Denote_Seq_E.
  rewrite add5_closeE.             (* head arm *)
  rewrite bind_sret_l.
  cbn [sret].                      (* beta + iota: mul arm exposed at the head *)
  rewrite mul5_closeE.
  reflexivity.
Qed.

(* amended proof 2026-12-19 (decision 30; statement unchanged): head pin. *)
Lemma ret20_closeE6 : denE nil (Ret (VInt 20)) 6 ≅ sret (SOk (VInt 20)).
Proof. rewrite denE_ret_closeE. cbn [closeV]. reflexivity. Qed.

Lemma Bridge_Seq6 :
  denE nil seq2 6 ≈ cand_tree (eval_run 6 seq2) 6.
Proof.
  change (eval_run 6 seq2) with ((Ret (VInt 20)) :: @nil Expr).
  cbn [cand_tree].
  apply equ_wbisim_subrelation.
  transitivity (sret (SOk (VInt 20))).
  - apply seq2_closeE6.
  - symmetry. apply ret20_closeE6.
Qed.

(* ---------- T8 step 3 closes at the three-layer oo-spine, fuel 7
   (2026-12-19; probe docs/probes/p539/, PLAN decision 30).  Decision 29(d)
   left this open: its first aligning fuel (7) puts the sub arm at 6, beyond
   the measured concrete-fuel normalization wall - 645 s for the plain peel.
   The arm and the spine close as chain instances instead (denote 7 /
   queue 7 / leaf 7): Seq peels symbolically, both arms rewrite on the
   Denote_Prim2_E row at their exact budgets (add/mul at S^5 0, sub at
   S^5 1), and the head pins carry the Ret closings. *)
Definition oo_spine : Expr :=
  Seq seq2 (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])).

Example oo7_queue : eval_run 7 oo_spine = (Ret (VInt 8)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma oo7_closeE : denE nil oo_spine 7 ≅ sret (SOk (VInt 8)).
Proof.
  unfold oo_spine.
  rewrite Denote_Seq_E.            (* spine -> bind (denE nil seq2 6) K *)
  rewrite seq2_closeE6.            (* head arm *)
  rewrite bind_sret_l.
  cbn [sret].                      (* beta + iota: sub arm exposed at the head *)
  rewrite sub6_closeE.
  reflexivity.
Qed.

Lemma Bridge_Spine7 :
  denE nil oo_spine 7 ≈ cand_tree (eval_run 7 oo_spine) 7.
Proof.
  change (eval_run 7 oo_spine) with ((Ret (VInt 8)) :: @nil Expr).
  cbn [cand_tree]. unfold oo_spine.
  apply equ_wbisim_subrelation.
  transitivity (sret (SOk (VInt 8))).
  - apply oo7_closeE.
  - symmetry. apply ret8_closeE7.
Qed.

(* ---------- T8 step 4: the first iter bridges (2026-12-19, probe
   docs/probes/p542/, PLAN decision 32) ----------
   Decision 29(d)'s mid-loop iter wall read "no fuel alignment found, deeper
   fuels non-terminating" - measured under the normalization budget that the
   chain architecture (decision 31) removed.  Re-measured with chains: the
   queue side is terminating and TIME-INVARIANT at the pinned wall shape (the
   IterChoice juxtaposition at HC_Hole; queue pins below at k = 1, 6, 24,
   vm_compute ms-class), and the landed row's fuel transfer (LHS S^3 f, RHS
   S^4 f, RewSound_IterChoice) IS the alignment: denote fuel S^3 f meets
   leaf fuel S^3 f, so the bridges hold for every f, not one measured fuel.
   The second shape is the looping value candidate: iter-all over a valued
   block with a tuple continuation answers cons; the queue keeps the cons
   candidate at every fuel measured (1, 2, 6), and the bridge sits at the
   exact 2-ary prim budget on the leaf side (decision 29(e)'s per-instance
   budgets).  The general adequacy statement stays open. *)

Definition iter_hc_expr : Expr :=
  Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)).
Definition iter_hc_lane1 : Expr :=
  Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)).
Definition iter_hc_lane2 : Expr :=
  Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7)).

Example iter_hc_queue1 : eval_run 1 iter_hc_expr
  = iter_hc_lane1 :: iter_hc_lane2 :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example iter_hc_queue6 : eval_run 6 iter_hc_expr
  = iter_hc_lane1 :: iter_hc_lane2 :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example iter_hc_queue24 : eval_run 24 iter_hc_expr
  = iter_hc_lane1 :: iter_hc_lane2 :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma Bridge_IterHC : forall (f : nat),
  denE nil iter_hc_expr (S (S (S f)))
    ≈ cand_tree (eval_run 1 iter_hc_expr) (S (S (S f))).
Proof.
  intros f. rewrite iter_hc_queue1. cbn [cand_tree].
  transitivity (denE nil (Choice iter_hc_lane1 iter_hc_lane2) (S (S (S (S f))))).
  - apply (RewSound_IterChoice IAll nil (Ret (VInt 3)) (Ret (VInt 1))
             (Ret (VInt 7)) f).
  - apply equ_wbisim_subrelation. cbn [denE]. reflexivity.
Qed.

Lemma Bridge_IterHC6 : forall (f : nat),
  denE nil iter_hc_expr (S (S (S f)))
    ≈ cand_tree (eval_run 6 iter_hc_expr) (S (S (S f))).
Proof.
  intros f. rewrite iter_hc_queue6. cbn [cand_tree].
  transitivity (denE nil (Choice iter_hc_lane1 iter_hc_lane2) (S (S (S (S f))))).
  - apply (RewSound_IterChoice IAll nil (Ret (VInt 3)) (Ret (VInt 1))
             (Ret (VInt 7)) f).
  - apply equ_wbisim_subrelation. cbn [denE]. reflexivity.
Qed.

Definition iter_loop_expr : Expr :=
  Iter IAll (Block nil (Ret (VInt 1))) (Ret (VTup [VInt 2])).

Example iter_loop_queue1 : eval_run 1 iter_loop_expr
  = prim_app PCons [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])] :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example iter_loop_queue6 : eval_run 6 iter_loop_expr
  = prim_app PCons [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])] :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

(* denote sides, chain-read at symbolic and exact fuels *)
Lemma iter_loop_denote :
  denE nil iter_loop_expr (S (S (S 0))) ≅ sret (SOk (VTup [VInt 1; VInt 2])).
Proof.
  unfold iter_loop_expr.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret closeV map prim_total prim_sres].
  reflexivity.
Qed.

Lemma iter_loop_cons_leaf :
  denE nil (prim_app PCons [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])])
       (S (S (S (S (S 0)))))
  ≅ sret (SOk (VTup [VInt 1; VInt 2])).
Proof.
  change (prim_app PCons [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])])
    with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite Denote_Tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_cons_S. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret closeV map prim_total prim_sres].
  reflexivity.
Qed.

Lemma Bridge_IterLoop :
  denE nil iter_loop_expr (S (S (S 0)))
    ≈ cand_tree (eval_run 1 iter_loop_expr) (S (S (S (S (S 0))))).
Proof.
  rewrite iter_loop_queue1. cbn [cand_tree].
  apply equ_wbisim_subrelation.
  rewrite iter_loop_cons_leaf.
  apply iter_loop_denote.
Qed.

(* ---------- T8 step 5: the general adequacy theorem for the decidable
   spine+Choice fragment (increment 10, 2026-12-20, probe docs/probes/p543/,
   PLAN decision 33) ----------
   The first adequacy statement that REPLACES fuel-pinned bridge instances
   instead of extending them.  Over the candidate-spine fragment `cspine`
   (the n-ary candidate set of the section-6 reading: Ret/Glob/Fail atoms
   right-nested under Choice), for EVERY queue fuel k (no hypothesis - the
   Eval.v frag block gives eval_run k e = flatten e), every denote fuel
   F >= spine_fuel e (spine depth: each Choice peels one unit) and every
   leaf fuel G >= 1:

     denE nil e F  ≈  cand_tree (eval_run k e) G.

   Composition (all measured, probe p543): atomic denotations at nil env are
   fuel-independent as DEFINITIONAL equalities once fuel >= 1
   (frag_atom_collapse); plain Leibniz `rewrite` reaches inside a br2 under
   an `≈` goal (witnessed in the probe - this is the usable congruence;
   ctrees still carries no wbisim-level br2 congruence and its equ-level
   `br2_commut/br2_idem` are `~`-transported only, so NO new coinduction is
   introduced anywhere: the single spine-side congruence is the landed
   equ-level `br2_congr_r_E` (Bridge_Fair6's composition note), bracketing
   of left-nested Choice spines is the landed `Br2_Assoc_W`, and fuel
   peeling is the definitional `denE_choice_E` (cbn is deliberately NOT used
   for Choice peels: it normalizes constructor-headed single-arm leaves away
   before the collapses can match them - measured snag).  Every proof here
   is ms-class; the generalization beyond the atom spine (composite arms,
   arbitrary binary Choice trees) needs a wbisim-level br2 congruence and
   stands as the named next wall (decision 33(d)). *)

Lemma frag_atom_collapse : forall (e : Expr) (F G : nat),
  is_atom e = true -> F >= 1 -> G >= 1 -> denE nil e F = denE nil e G.
Proof.
  intros e F G He HF HG. destruct e; cbn in He; try discriminate He.
  - destruct F; [lia | destruct G; [lia | cbn [denE]; reflexivity]].
  - destruct F, G; cbn [denE]; reflexivity.
  - destruct F; [lia | destruct G; [lia | cbn [denE]; reflexivity]].
Qed.

Lemma is_atom_frag : forall e, is_atom e = true -> frag e.
Proof.
  intros e He. destruct e; cbn in He; try discriminate He.
  - apply FragRet.
  - apply FragGlob.
  - apply FragFail.
Qed.

Lemma flatten_atom : forall e, is_atom e = true -> flatten e = e :: @nil Expr.
Proof.
  intros e He. destruct e; cbn in He; try discriminate He; cbn [flatten]; reflexivity.
Qed.

(* candidate spines: the n-ary candidate set of the section-6 reading *)
Inductive cspine : Expr -> Prop :=
| CSPRet  : forall v, cspine (Ret v)
| CSPGlob : forall g, cspine (Glob g)
| CSPFail : cspine Fail
| CSPCons : forall a r, is_atom a = true -> cspine r -> cspine (Choice a r).

Fixpoint spine_fuel (e : Expr) : nat :=
  match e with
  | Choice _ r => S (spine_fuel r)
  | _ => 1
  end.

Lemma spine_fuel_ge1 : forall e, spine_fuel e >= 1.
Proof.
  induction e; cbn [spine_fuel]; lia.
Qed.

Lemma cspine_frag : forall e, cspine e -> frag e.
Proof.
  intros e He. induction He as [v | g | | a r Ha Hr IH].
  - apply FragRet.
  - apply FragGlob.
  - apply FragFail.
  - constructor; [apply is_atom_frag; exact Ha | exact IH].
Qed.

Lemma cspine_flatten_spec : forall e : Expr, cspine e ->
  exists c rest, flatten e = c :: rest.
Proof.
  induction 1 as [ v | g | | a r Ha Hr IH ].
  - exists (Ret v), (@nil Expr). reflexivity.
  - exists (Glob g), (@nil Expr). reflexivity.
  - exists Fail, (@nil Expr). reflexivity.
  - destruct IH as [c [rest Hrest]].
    cbn [flatten]. rewrite (flatten_atom a Ha), Hrest. cbn [app].
    exists a, (c :: rest). reflexivity.
Qed.

(* the cons bracketing of cand_tree as a pure definitional equation over
   two explicit cons heads (the replacement for `cbn [cand_tree]`, which
   eats too many heads once the list is constructor-shaped) *)
Lemma cand_tree_cons_eq : forall (a c : Expr) (l : list Expr) (G : nat),
  cand_tree (a :: c :: l) G = br2 (denE nil a G) (cand_tree (c :: l) G).
Proof. cbn [cand_tree]. reflexivity. Qed.

Lemma cspine_adequacy_E : forall (e : Expr), cspine e ->
  forall (F G : nat), F >= spine_fuel e -> G >= 1 ->
  denE nil e F ≅ cand_tree (flatten e) G.
Proof.
  intros e He. induction He as [v | g | | a r Ha Hr IH]; intros F G HF HG.
  - cbn [flatten cand_tree].
    rewrite (frag_atom_collapse (Ret v) F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [flatten cand_tree].
    rewrite (frag_atom_collapse (Glob g) F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [flatten cand_tree].
    rewrite (frag_atom_collapse Fail F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [spine_fuel] in HF. destruct F as [| F']; [lia | ].
    cbn [denE flatten]. rewrite (flatten_atom a Ha). cbn [app].
    assert (Hp : spine_fuel r >= 1) by apply spine_fuel_ge1.
    assert (Hf1 : F' >= 1) by lia.
    rewrite (frag_atom_collapse a F' G Ha Hf1 HG).
    destruct (cspine_flatten_spec r Hr) as [c [rest Hrest]]. rewrite Hrest.
    rewrite cand_tree_cons_eq.
    apply br2_congr_r_E.
    rewrite <- Hrest. apply IH; [lia | exact HG].
Qed.

Theorem CSP_Adequacy : forall (e : Expr), cspine e ->
  forall (k F G : nat), F >= spine_fuel e -> G >= 1 ->
  denE nil e F ≈ cand_tree (eval_run k e) G.
Proof.
  intros e He k F G HF HG.
  rewrite (eval_run_frag k e (cspine_frag e He)).
  apply equ_wbisim_subrelation. apply (cspine_adequacy_E e He F G HF HG).
Qed.

(* pinned instance: three candidates, denote fuel 3, queue fuel 7, leaf fuel 1 *)
Definition csp3 : Expr :=
  Choice (Ret (VInt 1)) (Choice (Ret (VInt 2)) Fail).

Example CSP_Adequacy_3 :
  denE nil csp3 3 ≈ cand_tree (eval_run 7 csp3) 1.
Proof.
  apply CSP_Adequacy.
  - apply CSPCons; [reflexivity | apply CSPCons; [reflexivity | apply CSPFail]].
  - cbn [spine_fuel csp3]; lia.
  - lia.
Qed.

(* the left-nested bracketing closes at the TOP level with Br2_Assoc_W:
   fuel peeling uses the definitional denE_choice_E, not cbn, so the
   single-arm leaves are not normalized away before the Leibniz collapses. *)
Lemma denE_choice_E : forall (rho : env) (e1 e2 : Expr) (n : nat),
  denE rho (Choice e1 e2) (S n) = br2 (denE rho e1 n) (denE rho e2 n).
Proof. reflexivity. Qed.

Lemma Bridge_LeftNest2 : forall (a b c : Val) (F G : nat),
  F >= 3 -> G >= 1 ->
  denE nil (Choice (Choice (Ret a) (Ret b)) (Ret c)) F
    ≈ cand_tree (flatten (Choice (Choice (Ret a) (Ret b)) (Ret c))) G.
Proof.
  intros a b c F G HF HG.
  cbn [flatten app].
  destruct F as [| F1]; [lia | ]. rewrite denE_choice_E.
  destruct F1 as [| F2]; [lia | ]. rewrite denE_choice_E.
  assert (H2 : F2 >= 1) by lia.
  rewrite (frag_atom_collapse (Ret c) (S F2) G ltac:(reflexivity) ltac:(lia) HG).
  rewrite (frag_atom_collapse (Ret a) F2 G ltac:(reflexivity) H2 HG).
  rewrite (frag_atom_collapse (Ret b) F2 G ltac:(reflexivity) H2 HG).
  cbn [cand_tree].
  apply Br2_Assoc_W.
Qed.

(* ---------- T8 step 6: the GENERAL binary-Choice adequacy over all of frag
   (increment 11, 2026-12-20, probe docs/probes/p544/, PLAN decision 34) ----------
   decision 33(d)'s named wall - moving BOTH br2 arms by an IH for binary
   Choice trees - falls at the STRONG level, and the landed theorems here
   are strictly stronger than the ≈ they imply: over EVERY frag tree (any
   binary Choice nesting of Ret/Glob/Fail atoms, frag arms unrestricted -
   cspine is the right-nested atom subcase via cspine_frag), with denote
   fuel F >= den_fuel e (tree depth, max over both arms) and leaf fuel
   G >= 1, for EVERY queue fuel k (no hypothesis - the Eval.v frag side
   already computes eval_run k e = flatten e at k = 0 included):

     denE nil e F  ~  cand_tree (eval_run k e) G,  then  ≈ by subrelation.

   Composition (all measured, probe p544): the arm move is ctrees' native
   branch congruence sbisim_br_id applied pointwise (SBisim.v:972) - no
   new coinduction; the single rebracketing of left-nested candidate arms
   into the right-nested cand_tree is ctrees' own br2_assoc AT ~ (its
   transport Br2_Assoc_W is not even needed here); structural reasoning at
   ~ (reflexivity/transitivity/symmetry tactics) resolves through
   Coinduction.tower's chain_gfp canonical structure (elem := gfp) against
   SBisim's refl_sb / square_sb chain instances - measured, first try.
   Measured dead ends (p544d/p544i): the final-chain coinduction pattern
   does NOT transfer to ~ goals (the sb chain is two-sided: [≲] forward +
   ss reverse obligations, and the reflexivity bullet has no relation to
   rewrite); `play; inv_trans; eauto 7 with trans` (ctrees' own assoc
   idiom) cannot bridge the goal's gfp (sb eq) form with an sbisim-form
   hypothesis; and the equ-level route genuinely fails at the join - the
   rebracketing is br2_assoc, which lives at ~/≈, not at ≅ (measured:
   p544b's equ join cannot close the cons case; the equ mirror congruence
   br2_congr_l_E does compile - p544a - but has no assoc to compose with).
   cand_tree's nil branch (sret SFail) is unreachable over frag: both arm
   flats are nonempty (flatten_frag_cons), so no unit/units lemma enters.
   Landing cost: every new command <= 1 ms (probe -time transcript). *)

Lemma br2_congr2_S : forall (t u t' u' : ctree void1 B2 SResult),
  t ~ t' -> u ~ u' -> br2 t u ~ br2 t' u'.
Proof.
  intros t u t' u' H1 H2. unfold br2.
  apply sbisim_br_id. intros b; destruct b; assumption.
Qed.

Lemma flatten_frag_cons : forall e, frag e -> exists a rest, flatten e = a :: rest.
Proof.
  induction 1 as [v | g | | e1 e2 H1 IH1 H2 IH2].
  - exists (Ret v), (@nil Expr). reflexivity.
  - exists (Glob g), (@nil Expr). reflexivity.
  - exists Fail, (@nil Expr). reflexivity.
  - cbn [flatten]. destruct IH1 as [a [rest H1']].
    exists a, (rest ++ flatten e2). rewrite H1'. cbn [app]. reflexivity.
Qed.

(* the join: left-nested br2 of two candidate trees rebrackets (once per
   cons, always at the TOP position - no deep congruence needed) into the
   right-nested cand_tree of the concatenated candidate list.  a is
   generalized before the induction so the IH applies at the SECOND head. *)
Lemma cand_tree_join_S : forall (a : Expr) (rest l2 : list Expr) (G : nat),
  l2 <> @nil Expr ->
  br2 (cand_tree (a :: rest) G) (cand_tree l2 G)
    ~ cand_tree (a :: (rest ++ l2)) G.
Proof.
  intros a rest l2 G H2. revert a.
  induction rest as [ | c rest' IHrest ].
  - intros a. destruct l2 as [ | c2 l2'].
    + exfalso. apply H2. reflexivity.
    + cbn [app cand_tree]. reflexivity.
  - intros a. rewrite (cand_tree_cons_eq a c rest' G).
    cbn [app]. rewrite (cand_tree_cons_eq a c (rest' ++ l2) G).
    transitivity (br2 (denE nil a G)
                     (br2 (cand_tree (c :: rest') G) (cand_tree l2 G))).
    + apply br2_assoc.
    + apply br2_congr2_S; [ reflexivity | apply (IHrest c) ].
Qed.

Fixpoint den_fuel (e : Expr) : nat :=
  match e with
  | Choice l r => S (max (den_fuel l) (den_fuel r))
  | _ => 1
  end.

Lemma frag_adequacy_S : forall (e : Expr), frag e ->
  forall (F G : nat), F >= den_fuel e -> G >= 1 ->
  denE nil e F ~ cand_tree (flatten e) G.
Proof.
  intros e He. induction He as [v | g | | l r Hl IHl Hr IHr]; intros F G HF HG.
  - cbn [den_fuel flatten cand_tree].
    rewrite (frag_atom_collapse (Ret v) F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [den_fuel flatten cand_tree].
    rewrite (frag_atom_collapse (Glob g) F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [den_fuel flatten cand_tree].
    rewrite (frag_atom_collapse Fail F G ltac:(reflexivity) HF HG). reflexivity.
  - cbn [den_fuel] in HF. destruct F as [| n]; [lia | ].
    rewrite (denE_choice_E nil l r n). cbn [flatten].
    transitivity (br2 (cand_tree (flatten l) G) (cand_tree (flatten r) G)).
    + apply br2_congr2_S.
      * apply IHl; [lia | exact HG].
      * apply IHr; [lia | exact HG].
    + destruct (flatten_frag_cons l Hl) as [a [rest Hfl]].
      destruct (flatten_frag_cons r Hr) as [b [rest2 Hfr]].
      rewrite Hfl, Hfr. cbn [app].
      apply (cand_tree_join_S a rest (b :: rest2) G); discriminate.
Qed.

Theorem frag_adequacy : forall (e : Expr), frag e ->
  forall (k F G : nat), F >= den_fuel e -> G >= 1 ->
  denE nil e F ≈ cand_tree (eval_run k e) G.
Proof.
  intros e He k F G HF HG.
  rewrite (eval_run_frag k e He).
  apply sbisim_wbisim_subrelation.
  apply (frag_adequacy_S e He F G HF HG).
Qed.

(* witnesses: a balanced 4-leaf Choice tree, and a left-deep 4-leaf tree
   at queue fuel 0 (the k-free queue side doing its job) *)
Definition gen4 : Expr :=
  Choice (Choice (Ret (VInt 1)) Fail) (Choice (Ret (VInt 2)) (Glob xH)).

Definition gen5 : Expr :=
  Choice (Choice (Glob xH) (Choice (Ret (VInt 1)) Fail)) (Ret (VInt 2)).

Example frag_adequacy_gen4 :
  denE nil gen4 3 ≈ cand_tree (eval_run 5 gen4) 1.
Proof.
  apply frag_adequacy.
  - apply FragChoice; [ apply FragChoice; [apply FragRet | apply FragFail]
                      | apply FragChoice; [apply FragRet | apply FragGlob] ].
  - cbn [den_fuel max gen4]; lia.
  - lia.
Qed.

Example frag_adequacy_gen5 :
  denE nil gen5 4 ≈ cand_tree (eval_run 0 gen5) 1.
Proof.
  apply frag_adequacy.
  - apply FragChoice; [ apply FragChoice; [ apply FragGlob
                                          | apply FragChoice; [apply FragRet | apply FragFail] ]
                      | apply FragRet ].
  - cbn [den_fuel max gen5]; lia.
  - lia.
Qed.

(* ---------- axiom audit ---------- *)

Print Assumptions RewSound_Seq.
Print Assumptions RewSound_EqK2.
Print Assumptions RewSound_Prim2.
Print Assumptions Bind_Br2_Dist_E.
Print Assumptions Bind_Br2_Dist_W.
Print Assumptions RewSound_IterChoice.
Print Assumptions RewSound_IterFail.
Print Assumptions RewSound_IterIf.
Print Assumptions Bridge_Choice2.
Print Assumptions Bridge_Fair6.
Print Assumptions Bridge_App5.
Print Assumptions Bridge_Seq6.
Print Assumptions Denote_Prim2_E.
Print Assumptions Denote_Seq_E.
Print Assumptions Bridge_Spine7.
Print Assumptions RewSound_IterAll_Glob.
Print Assumptions Bridge_IterHC.
Print Assumptions Bridge_IterHC6.
Print Assumptions Bridge_IterLoop.
Print Assumptions cspine_adequacy_E.
Print Assumptions CSP_Adequacy.
Print Assumptions Bridge_LeftNest2.
Print Assumptions frag_adequacy_S.
Print Assumptions frag_adequacy.
Print Assumptions RewSound_IterIf.
Print Assumptions RewSound_DotDot.
Print Assumptions RewSound_Cons.
Print Assumptions Denote_Prim1_E.

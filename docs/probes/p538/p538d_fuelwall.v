(* landcheck_den (2026-12-18): the EXACT text of the Denotation.v landing
   insertion (candidate trees + measured bridge instances, probe
   docs/probes/p538/), compiled against the installed kernel before the tree
   is touched.  The local tactics are re-declared here exactly as Denotation.v
   defines them; in the landing the file's own copies are in scope. *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import EquNotations.
Import CTreeNotations.
Import ListNotations.
Local Open Scope ctree_scope.

Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                  Timbda.Eval.

Lemma bind_sret_l {X Y : Type} (x : X) (k : X -> ctree void1 B2 Y) :
  sret x >>= k ≅ k x.
Proof. unfold sret. apply bind_ret_l. Qed.

Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].

Ltac t1_norm := apply equ_wbisim_subrelation; kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

(* re-declared for the landcheck: in the landing these ride coq/Eval.v,
   compiled earlier in the same build; landcheck_eval.v proves this exact text *)
(* landcheck-context guard: under the ctrees preamble a bare `reflexivity`
   on an open [Ret v]-style list goal is hijacked by ctrees' Index class
   instances (measured scratch11.c_ok: "Ret v expected car (tst ?n)");
   `apply eq_refl` closes the same goal.  In the landing this lemma rides
   coq/Eval.v - no ctrees in scope - where plain reflexivity is fine and is
   the text landcheck_eval.v proves (rc=0). *)
(* NOTE: brackets written `x :: @nil Expr` here - the ctrees stack exports
   KAT bracket notations (kat_reification, `[bot]`/`[top]`), which hijack an
   UNCONSTRAINED `[ ... ]` when ctree_scope is open; list arguments in typed
   positions resolve fine.  In the landing this lemma rides coq/Eval.v where
   brackets are plain (landcheck_eval.v proves that text). *)
Lemma eval_run_ret : forall f v, eval_run f (Ret v) = (Ret v) :: @nil Expr.
Proof.
  intros f v. induction f as [| n IH].
  - unfold eval_run. cbn [sched map concat cand_bag]. rewrite app_nil_r. apply eq_refl.
  - unfold eval_run in IH. unfold eval_run.
    cbn [sched map lane_step concat cand_bag step_any_f head_redex].
    rewrite app_nil_r. exact IH.
Qed.

Lemma cand_bag_choice : forall a b,
  cand_bag (Choice a b) = cand_bag a ++ cand_bag b.
Proof. intros. reflexivity. Qed.

Lemma sched_append : forall f q1 q2,
  sched f (q1 ++ q2) = sched f q1 ++ sched f q2.
Proof.
  induction f as [| n IH]; intros q1 q2.
  - cbn [sched]. rewrite map_app, concat_app. reflexivity.
  - cbn [sched]. rewrite map_app, concat_app. rewrite IH. reflexivity.
Qed.

Lemma eval_run_choice_down : forall f a b,
  eval_run (S f) (Choice a b) = eval_run f a ++ eval_run f b.
Proof.
  intros f a b. unfold eval_run. cbn [sched map lane_step concat].
  rewrite <- sched_append. reflexivity.
Qed.

(* ---------- candidate trees: the eval_run side of T8's adequacy ----------
   (T8 step 3, 2026-12-18, probe docs/probes/p538/, PLAN decision 29.)
   `eval_run` returns candidate SETS as lists.  `cand_tree` reads such a list
   as a ctrees candidate set: br2 nodes (the kernel's branching operator -
   the same node Denote_Choice produces), leaves the candidates evaluated in
   the empty environment at a leaf fuel.  nil is sret SFail (fail-as-zero,
   PLAN T2).  Measured agreements and the two named walls (mid-loop iter
   candidates, split block candidates) are recorded in the probe README and
   PLAN decision 29; the general adequacy statement stays open. *)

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


(* t1_norm's peeling loop alone (no ≈ transport): arm goals sit at the equ
   level, no br2 in context, no Proper lookups *)
Ltac t1_eq := kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

Definition add_arm : Expr := App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]).
Definition mul_arm : Expr := App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]).
Definition sub_arm : Expr := App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)]).
Definition seq2 : Expr := Seq add_arm mul_arm.
Definition oo_spine : Expr := Seq (Seq add_arm mul_arm) sub_arm.

(* unfold notes: cbn's delta list does not unfold local Definitions, so the
   stuck-reading proofs unfold the whole definition net at once *)

(* inside the budget: the arm closes at exactly S^5 (16 s) *)
Lemma arm5_closeE : denE nil add_arm 5 ≅ sret (SOk (VInt 5)).
Proof. unfold add_arm. t1_eq. reflexivity. Qed.

(* stuck readings at budget-short fuels (fast normalizations) *)
Lemma seq2_stuck4 : denE nil seq2 4 ≅ sret SStuck.
Proof. unfold seq2; unfold add_arm; unfold mul_arm; t1_eq. reflexivity. Qed.

Lemma spine5_stuck : denE nil oo_spine 5 ≅ sret SStuck.
Proof. unfold oo_spine; unfold add_arm; unfold mul_arm; unfold sub_arm; t1_eq. reflexivity. Qed.

(* THE DIVERGENCE (decision 29(d)): at fuel 6 the queue holds [Ret (VInt 8)]
   (p538c q_spine6) while the uniform-fuel denotation is stuck - the inner
   arms sit one fuel under the S^5 budget. *)
Lemma spine6_stuckE : denE nil oo_spine 6 ≅ sret SStuck.
Proof. unfold oo_spine; unfold add_arm; unfold mul_arm; unfold sub_arm; t1_eq. reflexivity. Qed.

(* beyond the budget: NOT PROVABLE AT MEASURED BUDGETS.  These sequences
   were run and killed by timeout (see README for the timing table); they
   stand here commented out, honestly uncompiled:

   Goal denE nil add_arm 6 ≈ sret (SOk (VInt 5)).
   Proof. kernel_cbn. Abort.              (* killed at 60 s *)   Qed.

   Goal denE nil add_arm 8 ≈ sret (SOk (VInt 5)).
   Proof. kernel_cbn. Abort.              (* killed at 60 s *)   Qed.

   Goal denE nil seq2 6 ≅ sret (SOk (VInt 20)).   (* same goal via a
   hand-written one-layer change first, then kernel_cbn: killed at 90 s -
   the change route does not dodge the wall *)   Qed.

   The fuel-24 spine ≈ bridge (denE nil oo_spine 24) was tried via the same
   peeling loop: killed at 150 s. *)

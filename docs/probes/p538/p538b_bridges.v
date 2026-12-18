(* p538b_bridges.v - the candidate-tree section landing text (Denotation.v),
   compiled green against the installed kernel (rc=0, 184 s): cand_tree,
   Bridge_Choice2 / Bridge_Fair6 / Bridge_App5 / Bridge_Seq6, the br2
   congruence, and the arms.  The kernel-local tactics are re-declared here
   exactly as Denotation.v defines them; in the tree the file's own copies
   (and Denote_Choice, and the Eval.v lemmas via Require) are in scope. *)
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

(* the p537 fairness witness (stuck lane + prim lane, queue fuel 4): the
   bridge holds at denote fuel 6 / leaf fuel 5 - the arms sit at the 2-ary
   prim budget exactly as RewSound_Prim2 requires; at denote fuel 5 the add
   arm is still stuck (probe d_add4_stuck: fuel exhaustion answers
   sret SStuck).

   Composition note (measured, probe docs/probes/p538/): ctrees registers no
   Proper instance for br2 at wbisim or equ - setoid rewriting under a br2
   goal fails with UNDEFINED EVARS twice (searched for
   `Proper (equ eq ==> ?r ==> ?r) br2`).  The gap is closed the way ctrees'
   own coinduction proofs do it: a br2 congruence proved by final-chain
   coinduction, where the related-arm obligation discharges through the
   Coinduction library's `sub_gfp_Chain` (every gfp is a subrelation of
   every chain element).  Arms are normalized at the equ level in isolated
   top-level goals, where the corpus t1_norm peeling has no br2 in the
   context and therefore no Proper lookups. *)
Definition fair4_expr : Expr :=
  Choice (Glob xH) (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])).

Example fair4_queue : eval_run 4 fair4_expr
  = (Glob xH) :: (Ret (VInt 5)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

(* Denote_Choice re-declared verbatim from Denotation.v *)
Lemma Denote_Choice : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Choice e1 e2) (S f) ≈ br2 (denE rho e1 f) (denE rho e2 f).
Proof. intros. kernel_cbn; reflexivity. Qed.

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

Lemma add5_closeE :
  denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5
    ≅ sret (SOk (VInt 5)).
Proof. t1_eq. reflexivity. Qed.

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

(* single-candidate determinate instances: the prim App and the two-lane
   Seq.  Both queue collapses are pinned by vm_compute (eval_run fires the
   prim App at its first tick; eval_run collapses the Seq after both arms
   have fired).  On the denotation side the arms must sit at the exact S^5
   2-ary prim budget: measured wall (probe docs/probes/p538/) - kernel_cbn
   on a prim App whose arm fuel exceeds the exact budget no longer
   terminates in the measured budgets (fuel 5 arm: 16 s; fuel 6,7,8: >= 60 s
   no completion; same for the foldprim variant), while the same arms at
   the exact budget normalize in seconds to minutes.  Hence the App bridge
   lands at fuel 5 and the Seq bridge at fuel 6 (its two arms exactly at 5),
   and the three-layer oo-spine stays open below: its first aligning fuel
   (7) puts the sub arm at 6, beyond the wall; at fuel 6 the readings are
   genuinely different (queue [Ret (VInt 8)] where the uniform-fuel
   denotation is sret SStuck - pinned in the probe). *)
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

(* measured cost: 146 s single lemma (the two arms normalize at the exact
   S^5 budget); the corpus t1_norm peeling, no br2 in the context *)
Lemma seq2_closeE6 : denE nil seq2 6 ≅ sret (SOk (VInt 20)).
Proof. unfold seq2. t1_eq. reflexivity. Qed.

Lemma ret20_closeE6 : denE nil (Ret (VInt 20)) 6 ≅ sret (SOk (VInt 20)).
Proof. t1_eq. reflexivity. Qed.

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

Print Assumptions Bridge_Choice2.
Print Assumptions Bridge_Fair6.
Print Assumptions Bridge_App5.
Print Assumptions Bridge_Seq6.

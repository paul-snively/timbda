From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

(* ---------- the spine+Choice fragment (increment 10, T8 step 5) ---------- *)
Inductive frag : Expr -> Prop :=
| FragRet  : forall (v : Val), frag (Ret v)
| FragGlob : forall (g : ident), frag (Glob g)
| FragFail : frag Fail
| FragChoice : forall (e1 e2 : Expr), frag e1 -> frag e2 -> frag (Choice e1 e2).

Definition is_atom (e : Expr) : bool :=
  match e with
  | Ret _ | Glob _ | Fail => true
  | _ => false
  end.

(* candidate flattening: what cand_bag computes on the fragment *)
Fixpoint flatten (e : Expr) : list Expr :=
  match e with
  | Choice e1 e2 => flatten e1 ++ flatten e2
  | _ => e :: @nil Expr
  end.

Fixpoint flatten_l (q : list Expr) : list Expr :=
  match q with
  | nil => @nil Expr
  | e :: r => flatten e ++ flatten_l r
  end.

Lemma flatten_l_concat : forall q : list Expr, flatten_l q = concat (map flatten q).
Proof.
  induction q; cbn [flatten_l map app concat].
  - reflexivity.
  - rewrite IHq. reflexivity.
Qed.

(* 1. cand_bag agrees with flatten on the fragment *)
Lemma cand_bag_frag : forall e, frag e -> cand_bag e = flatten e.
Proof.
  intros e H. induction H.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. rewrite IHfrag1, IHfrag2. reflexivity.
Qed.

Lemma map_cand_bag_frag : forall q : list Expr, Forall frag q ->
  map cand_bag q = map flatten q.
Proof.
  induction q; intros Hq.
  - reflexivity.
  - cbn [map]. rewrite (cand_bag_frag a (Forall_inv Hq)).
    f_equal. apply IHq. exact (Forall_inv_tail Hq).
Qed.

(* 2. atomic lanes never step: no head redex, no descent arm *)
Lemma step_any_atom : forall bnd e, is_atom e = true -> step_any_f bnd e = None.
Proof.
  intros bnd e He. destruct bnd.
  + cbn [step_any_f]. reflexivity.
  + destruct e; cbn [step_any_f head_redex] in *; try reflexivity; discriminate He.
Qed.

(* 3. the queue's split of a Choice lane, independent of the tick budget *)
Definition split_lane (e : Expr) : list Expr :=
  match e with
  | Choice a b => a :: b :: @nil Expr
  | _ => e :: @nil Expr
  end.

Lemma lane_step_frag : forall bnd e, frag e -> lane_step bnd e = split_lane e.
Proof.
  intros bnd e H. induction H.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd (Ret v)) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd (Glob g)) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd Fail) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. reflexivity.
Qed.

Lemma map_lane_step_frag : forall bnd q, Forall frag q ->
  map (lane_step bnd) q = map split_lane q.
Proof.
  induction q; intros Hq.
  - reflexivity.
  - cbn [map]. rewrite (lane_step_frag bnd a (Forall_inv Hq)).
    f_equal. apply IHq. exact (Forall_inv_tail Hq).
Qed.

(* 4. splitting preserves the fragment and its flattening *)
Lemma frag_split : forall e, frag e -> Forall frag (split_lane e).
Proof.
  intros e H. induction H; cbn [split_lane].
  - constructor; [apply FragRet | constructor].
  - constructor; [apply FragGlob | constructor].
  - constructor; [apply FragFail | constructor].
  - constructor; [exact H | constructor; [exact H0 | constructor]].
Qed.

Lemma frag_split_preserves : forall q, Forall frag q ->
  Forall frag (concat (map split_lane q)).
Proof.
  induction q; intros Hq; cbn [map concat].
  - constructor.
  - apply Forall_app. split.
    + apply frag_split. apply (Forall_inv Hq).
    + apply IHq. exact (Forall_inv_tail Hq).
Qed.

Lemma flatten_l_split : forall q : list Expr,
  flatten_l (concat (map split_lane q)) = flatten_l q.
Proof.
  induction q; cbn [flatten_l map concat].
  - reflexivity.
  - destruct a; cbn [split_lane flatten flatten_l app]; rewrite IHq;
    try rewrite app_assoc; reflexivity.
Qed.

(* 5. THE queue-side adequacy: candidate sets are time-invariant on the
   fragment - no fuel hypothesis at all *)
Lemma sched_frag : forall (k : nat) (q : list Expr), Forall frag q ->
  sched k q = flatten_l q.
Proof.
  induction k; intros q Hq.
  - cbn [sched]. rewrite (map_cand_bag_frag q Hq).
    symmetry. apply flatten_l_concat.
  - cbn [sched]. rewrite (map_lane_step_frag (S k) q Hq).
    rewrite <- flatten_l_split. apply IHk. apply frag_split_preserves. exact Hq.
Qed.

Lemma app_nil_expr : forall l : list Expr, l ++ @nil Expr = l.
Proof.
  induction l; [reflexivity | cbn [app]; rewrite IHl; reflexivity].
Qed.

Theorem eval_run_frag : forall (k : nat) (e : Expr), frag e ->
  eval_run k e = flatten e.
Proof.
  intros k e He. unfold eval_run.
  rewrite (sched_frag k (e :: @nil Expr)).
  + cbn [flatten_l]. apply app_nil_expr.
  + constructor; [exact He | constructor].
Qed.

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.
Require Import Lia.

(* ===== part 1: the queue side (p543c) ===== *)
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

Lemma step_any_atom : forall bnd e, is_atom e = true -> step_any_f bnd e = None.
Proof.
  intros bnd e He. destruct bnd.
  + cbn [step_any_f]. reflexivity.
  + destruct e; cbn [step_any_f head_redex] in *; try reflexivity; discriminate He.
Qed.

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

Lemma app_nil_expr : forall l : list Expr, l ++ @nil Expr = l.
Proof.
  induction l; [reflexivity | cbn [app]; rewrite IHl; reflexivity].
Qed.

Lemma sched_frag : forall (k : nat) (q : list Expr), Forall frag q ->
  sched k q = flatten_l q.
Proof.
  induction k; intros q Hq.
  - cbn [sched]. rewrite (map_cand_bag_frag q Hq).
    symmetry. apply flatten_l_concat.
  - cbn [sched]. rewrite (map_lane_step_frag (S k) q Hq).
    rewrite <- flatten_l_split. apply IHk. apply frag_split_preserves. exact Hq.
Qed.

Theorem eval_run_frag : forall (k : nat) (e : Expr), frag e ->
  eval_run k e = flatten e.
Proof.
  intros k e He. unfold eval_run.
  rewrite (sched_frag k (e :: @nil Expr)).
  + cbn [flatten_l]. apply app_nil_expr.
  + constructor; [exact He | constructor].
Qed.

(* ===== part 2: the denotation side ===== *)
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

(* the left-nested bracketing closes at the TOP level with Br2_Assoc_W *)
(* the left-nested bracketing: closes at the TOP level with Br2_Assoc_W.
   Fuel peeling uses the definitional denE_choice_E, not cbn, so the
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

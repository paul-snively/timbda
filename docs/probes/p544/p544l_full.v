(* p544l (increment 11 full probe): the GENERAL binary-frag adequacy.
   Over all of frag (FragChoice with arbitrary frag arms - any binary
   Choice tree), denotation fuel F >= den_fuel e (tree depth, max over
   both arms), leaf fuel G >= 1, EVERY queue fuel k:

     denE nil e F  ~  cand_tree (eval_run k e) G   (~ at the strong level!)

   Composition: definitional peels (denE_choice_E, cand_tree_cons_eq) as
   Leibniz rewrites; the arm move is ctrees' native branch congruence
   sbisim_br_id applied pointwise; the single rebracketing is ctrees'
   br2_assoc at ~; structural reasoning (refl/trans at ~) resolves through
   Coinduction.tower's chain_gfp canonical structure against SBisim's
   refl_sb / square_sb instances.  No new coinduction anywhere. *)
From Stdlib Require Import ZArith List.
From Stdlib Require Import Lia.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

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

Lemma cand_tree_join_S : forall (a : Expr) (rest l2 : list Expr) (G : nat),
  l2 <> @nil Expr ->
  br2 (cand_tree (a :: rest) G) (cand_tree l2 G)
    ~ cand_tree (a :: (rest ++ l2)) G.
Proof.
  (* revert a so the IH is quantified over the head: the cons case needs
     it instantiated at the SECOND head c, not the fixed a *)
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

(* witnesses: a balanced 4-leaf tree and a left-deep 4-leaf tree *)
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

Print Assumptions frag_adequacy_S.
Print Assumptions frag_adequacy.

(* p544b (increment 11 probe): the candidate join at the equ level.
   br2 (cand_tree (a::rest) G) (cand_tree l2 G) ≅ cand_tree (a :: rest ++ l2) G
   for nonempty l2 - pure left-congruence induction over the definitional
   cons peel cand_tree_cons_eq; no assoc is needed anywhere, and the
   statement never reaches the cand_tree nil branch (sret SFail). *)
From Stdlib Require Import ZArith List.
From Stdlib Require Import Lia.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import EquNotations.
Import CTreeNotations.
Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma br2_congr_l_E : forall (t u v : ctree void1 B2 SResult),
  u ≅ v -> br2 u t ≅ br2 v t.
Proof.
  intros t u v H. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - apply (sub_gfp_Chain S); exact H.
  - reflexivity.
Qed.

Lemma flatten_frag_nonnil : forall e, frag e -> flatten e <> @nil Expr.
Proof.
  induction 1 as [v | g | | e1 e2 H1 IH1 H2 IH2].
  - cbn [flatten]; discriminate.
  - cbn [flatten]; discriminate.
  - cbn [flatten]; discriminate.
  - cbn [flatten]. intros Hnil. exfalso. apply IH1.
    apply (proj1 (app_eq_nil _ _ Hnil)).
Qed.

Lemma cand_tree_join_E : forall (a : Expr) (rest l2 : list Expr) (G : nat),
  l2 <> @nil Expr ->
  br2 (cand_tree (a :: rest) G) (cand_tree l2 G)
    ≅ cand_tree (a :: (rest ++ l2)) G.
Proof.
  intros a rest l2 G H2. destruct rest as [ | c rest'].
  - destruct l2 as [ | c2 l2'].
    + exfalso. apply H2. reflexivity.
    + cbn [app cand_tree]. reflexivity.
  - rewrite (cand_tree_cons_eq a c rest' G).
    cbn [app]. rewrite (cand_tree_cons_eq a c (rest' ++ l2) G).
    apply br2_congr_l_E. apply (cand_tree_join_E c rest' l2 G H2).
Qed.

Print Assumptions cand_tree_join_E.

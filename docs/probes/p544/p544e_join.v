(* p544e (increment 11 probe): the candidate join at the STRONG level.
   LHS is left-nested (br2 over two candidate trees), the queue-side RHS
   cand_tree is right-nested; the single rebracketing step is ctrees' own
   br2_assoc (SBisim.v:1319, ~ level), the peels are the definitional
   cand_tree_cons_eq (Leibniz rewrite - no Proper lookup), the arm move
   is br2_congr_r_S.  The statement never reaches cand_tree's nil branch
   (sret SFail). *)
From Stdlib Require Import ZArith List.
From Stdlib Require Import Lia.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim SBisimAlt.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma br2_congr_r_S : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - reflexivity.
  - apply (sub_gfp_Chain S); exact H.
Qed.

Lemma cand_tree_join_S : forall (a : Expr) (rest l2 : list Expr) (G : nat),
  l2 <> @nil Expr ->
  br2 (cand_tree (a :: rest) G) (cand_tree l2 G)
    ~ cand_tree (a :: (rest ++ l2)) G.
Proof.
  intros a rest l2 G H2. destruct rest as [ | c rest'].
  - destruct l2 as [ | c2 l2'].
    + exfalso. apply H2. reflexivity.
    + cbn [app cand_tree]. reflexivity.
  - rewrite (cand_tree_cons_eq a c rest' G).
    cbn [app]. rewrite (cand_tree_cons_eq a c (rest' ++ l2) G).
    transitivity (br2 (denE nil a G)
                     (br2 (cand_tree (c :: rest') G) (cand_tree l2 G))).
    + apply br2_assoc.
    + apply br2_congr_r_S. apply (cand_tree_join_S c rest' l2 G H2).
Qed.

Print Assumptions cand_tree_join_S.

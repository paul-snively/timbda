(* p544i (increment 11 probe): sbisim br2 congruence via ctrees' own game
   idiom (the same one-liner ctrees uses for br2_assoc/commut/idem). *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma br2_congr_r_S : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H. play; inv_trans; eauto 7 with trans.
Qed.

Lemma br2_congr2_S : forall (t u t' u' : ctree void1 B2 SResult),
  t ~ t' -> u ~ u' -> br2 t u ~ br2 t' u'.
Proof.
  intros t u t' u' H1 H2. play; inv_trans; eauto 7 with trans.
Qed.

Print Assumptions br2_congr_r_S.
Print Assumptions br2_congr2_S.

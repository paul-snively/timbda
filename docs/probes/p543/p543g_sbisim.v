From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

Check sbisim_wbisim_subrelation.

(* sbisim reflexivity *)
Goal forall (t : ctree void1 B2 SResult), t ~ t.
Proof. intros. reflexivity. Qed.

(* sbisim-level br2 congruence, right argument *)
Lemma exp_br2_congr_r_S : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H. unfold br2.
  play; inv_trans; eauto 7 with trans.
Qed.

(* sbisim-level br2 congruence, left argument *)
Lemma exp_br2_congr_l_S : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 u t ~ br2 v t.
Proof.
  intros t u v H. unfold br2.
  play; inv_trans; eauto 7 with trans.
Qed.

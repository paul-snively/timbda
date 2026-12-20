From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

(* equ-level left congruence for br2: the kernel has the right one *)
Lemma exp_br2_congr_l_E : forall (t u v : ctree void1 B2 SResult),
  u ≅ v -> br2 u t ≅ br2 v t.
Proof.
  intros t u v H. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - reflexivity.
  - apply (sub_gfp_Chain S); exact H.
Qed.

(* equ-level associativity of br2 *)
Lemma exp_br2_assoc_E : forall (t u v : ctree void1 B2 SResult),
  br2 (br2 t u) v ≅ br2 t (br2 u v).
Proof.
  intros t u v. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - apply (sub_gfp_Chain S). apply br2_commut.
  - apply (sub_gfp_Chain S). apply br2_idem.
Abort.

(* sbisim-level congruence, ctrees' SBisim tactic idiom *)
Lemma exp_br2_congr_r_S : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H. unfold br2.
  play; inv_trans; eauto 7 with trans.
Qed.

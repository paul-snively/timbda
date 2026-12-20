(* p544d (increment 11 probe): the br2 congruences at the STRONG level.
   decision 33(d) said ctrees carries no wbisim-level br2 congruence; this
   probe tests whether the final-chain coinduction pattern (the landed
   equ-level br2_congr_r_E's method) transfers to `~` (sbisim = gfp sb). *)
From Stdlib Require Import ZArith List.
From Stdlib Require Import Lia.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim SBisimAlt.  (* SBisimAlt: Reflexive/Transitive instances for ~ *)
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

(* one coinduction discharging BOTH arms: the two-sided congruence *)
Lemma br2_congr2_S : forall (t u t' u' : ctree void1 B2 SResult),
  t ~ t' -> u ~ u' -> br2 t u ~ br2 t' u'.
Proof.
  intros t u t' u' H1 H2. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - apply (sub_gfp_Chain S); exact H1.
  - apply (sub_gfp_Chain S); exact H2.
Qed.

Print Assumptions br2_congr_r_S.
Print Assumptions br2_congr2_S.

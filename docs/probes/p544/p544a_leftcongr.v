(* p544a (increment 11 probe, 2026-12-20): the equ-level left congruence
   companion named by decision 33(b), and the two-sided congruence built
   from the landed right one by transitivity.  Against the landing-13
   kernel, so br2_congr_r_E is the landed statement, not a copy. *)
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

(* mirror of the landed br2_congr_r_E: bullet order follows the
   `if b then t else u` arm mapping - the LEFT arm (true) now carries H *)
Lemma br2_congr_l_E : forall (t u v : ctree void1 B2 SResult),
  u ≅ v -> br2 u t ≅ br2 v t.
Proof.
  intros t u v H. unfold br2.
  coinduction S CIH.
  constructor; intros b; destruct b; cbn.
  - apply (sub_gfp_Chain S); exact H.
  - reflexivity.
Qed.

Lemma br2_congr2_E : forall (t u t' u' : ctree void1 B2 SResult),
  t ≅ t' -> u ≅ u' -> br2 t u ≅ br2 t' u'.
Proof.
  intros t u t' u' H1 H2.
  transitivity (br2 t' u).
  - apply br2_congr_l_E; exact H1.
  - apply br2_congr_r_E; exact H2.
Qed.

Print Assumptions br2_congr_l_E.
Print Assumptions br2_congr2_E.

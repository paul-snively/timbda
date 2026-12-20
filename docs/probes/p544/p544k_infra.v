(* p544k (increment 11 probe): the structural typeclasses at the ~ level.
   Coinduction.tower: gfp = inf C and chain_gfp is a canonical Chain with
   elem := gfp, so SBisim's refl_sb / square_sb instances should resolve
   Reflexive/Transitive (sbisim eq). *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma refl_sb : forall (t : ctree void1 B2 SResult), t ~ t.
Proof. intros t. reflexivity. Qed.

Lemma trans_sb : forall (t u v : ctree void1 B2 SResult),
  t ~ u -> u ~ v -> t ~ v.
Proof. intros t u v H1 H2. transitivity u; assumption. Qed.

Lemma sym_sb : forall (t u : ctree void1 B2 SResult), t ~ u -> u ~ t.
Proof. intros t u H. now symmetry. Qed.

(* the two-sided congruence via ctrees' native branch congruence *)
Lemma br2_congr2_S : forall (t u t' u' : ctree void1 B2 SResult),
  t ~ t' -> u ~ u' -> br2 t u ~ br2 t' u'.
Proof.
  intros t u t' u' H1 H2. unfold br2.
  apply sbisim_br_id. intros b; destruct b; assumption.
Qed.

Print Assumptions br2_congr2_S.

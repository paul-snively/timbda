From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

Lemma exp_a : forall (t u v : ctree void1 B2 SResult), u ~ v -> br2 t u ~ br2 t v.
Proof. intros t u v H. unfold br2. play. Show. Abort.

Lemma exp_b : forall (t u v : ctree void1 B2 SResult), u ~ v -> br2 t u ~ br2 t v.
Proof. intros t u v H. unfold br2. coinduction S CIH. Show. Abort.

Lemma exp_c : forall (t u v : ctree void1 B2 SResult), u ~ v -> br2 t u ~ br2 t v.
Proof. intros t u v H. unfold br2. coinduction S CIH. constructor. Show. Abort.

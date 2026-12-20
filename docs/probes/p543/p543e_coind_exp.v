From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

Lemma exp1 : forall (t u v : ctree void1 B2 SResult), u ≈ v -> br2 t u ≈ br2 t v.
Proof.
  intros t u v H.
  unfold wbisim; coinduction S CIH.
  Show.
  Abort.

Lemma exp2 : forall (t u v : ctree void1 B2 SResult), u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H.
  coinduction S CIH.
  Show.
  Abort.

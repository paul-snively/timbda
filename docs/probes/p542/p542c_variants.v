From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.

Definition e_loop2 : Expr := Iter IAll (Block nil (Ret (VInt 1))) (Ret (VTup [VInt 2])).

Lemma den_loop_a : denE nil e_loop2 (S (S (S 0))) ≅ sret (SOk (VTup [VInt 1; VInt 2])).
Proof.
  unfold e_loop2.
  rewrite Denote_Iter_E.
  Show.
  admit.
Qed.

Lemma den_loop_b :
  denE nil (Iter IAll (Block nil (Ret (VInt 1))) (Ret (VTup [VInt 2]))) (S (S (S 0)))
  ≅ sret (SOk (VTup [VInt 1; VInt 2])).
Proof.
  rewrite Denote_Iter_E.
  Show.
  admit.
Qed.

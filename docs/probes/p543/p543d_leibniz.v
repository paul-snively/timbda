From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.
Require Import Lia.

(* (1) Does Leibniz rewriting reach inside br2 under a wbisim goal? *)
Goal forall (t u v : ctree void1 B2 SResult), u = v -> br2 t u ≈ br2 t v.
Proof. intros t u v H. rewrite H. reflexivity. Qed.

Goal forall (t u v : ctree void1 B2 SResult), t = v -> br2 t u ≈ br2 v u.
Proof. intros t u v H. rewrite H. reflexivity. Qed.

Goal forall (t1 t2 u v : ctree void1 B2 SResult), t1 = t2 -> u = v ->
  br2 t1 u ≈ br2 t2 v.
Proof. intros. rewrite H, H0. reflexivity. Qed.

(* (2) atomic denotations at nil env: fuel-independent as Leibniz equalities *)
Lemma denE_ret_nil_fuel : forall (v : Val) (f g : nat),
  denE nil (Ret v) (S f) = denE nil (Ret v) (S g).
Proof. intros. reflexivity. Qed.

Lemma denE_glob_nil : forall (g : ident) (f : nat),
  denE nil (Glob g) f = sret SStuck.
Proof. intros. destruct f; cbn [denE]; reflexivity. Qed.

Lemma denE_fail_nil_fuel : forall (f g : nat),
  denE nil Fail (S f) = denE nil Fail (S g).
Proof. intros. reflexivity. Qed.

(* (3) the same at the equ level (sanity: both transports available) *)
Goal forall (v : Val) (f : nat), denE nil (Ret v) (S f) ≅ sret (SOk (closeV 0 nil v)).
Proof. intros. cbn [denE]. reflexivity. Qed.

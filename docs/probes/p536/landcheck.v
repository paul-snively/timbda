(* p536 landcheck: the exact lemma statements and proofs destined for
   Denotation.v - all with Qed (this file must compile clean). *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Lemma RewSound_IterFail : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S (S f))) ≈ denE rho e (S (S f)).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterFail_Seq : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterFail_Eq : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterAll : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S (S f))))).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterAll_Glob : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S (S f))))).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterAll_Delay : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S (S f))))).
Proof. intros. t1_norm; reflexivity. Qed.

Lemma RewSound_IterIf : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof.
  intros rho v e2 f H.
  apply equ_wbisim_subrelation. kernel_cbn.
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
  rewrite (closeV_lit rho v H). rewrite (closeV_lit rho v H).
  reflexivity.
Qed.

Lemma RewSound_IterFor : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e])) (S f).
Proof. intros. t1_norm; reflexivity. Qed.

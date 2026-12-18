(* p536 measurement 6: fuel-pair sweep for the open-e iter rows.
   CLOSED/WALL markers; all proofs Abort (no claims). *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Ltac attempt :=
  first [ intros; t1_norm; reflexivity; idtac "CLOSED"
        | idtac "WALL" ].

Example IA_2_2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. attempt. Abort.

Example IA_2_3 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S f))).
Proof. attempt. Abort.

Example IA_2_4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example IA_2_5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example IA_2_6 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example IA_3_2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. attempt. Abort.

Example IA_3_3 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S f))).
Proof. attempt. Abort.

Example IA_3_4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example IA_3_5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example IA_3_6 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example IA_4_2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. attempt. Abort.

Example IA_4_3 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S f))).
Proof. attempt. Abort.

Example IA_4_4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example IA_4_5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example IA_4_6 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example IA_5_2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S f)))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. attempt. Abort.

Example IA_5_3 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S f)))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S f))).
Proof. attempt. Abort.

Example IA_5_4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S f)))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example IA_5_5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S f)))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example IA_5_6 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S f)))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example IA_6_2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S (S f))))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. attempt. Abort.

Example IA_6_3 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S (S f))))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S f))).
Proof. attempt. Abort.

Example IA_6_4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S (S f))))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example IA_6_5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S (S f))))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example IA_6_6 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S (S (S f))))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example II_2_2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S f))
    ≈ denE rho (Block nil (Block nil e1)) (S (S f)).
Proof. attempt. Abort.

Example II_2_3 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S f))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example II_2_4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S f))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S f)))).
Proof. attempt. Abort.

Example II_2_5 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S f))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example II_2_6 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S f))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example II_3_2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S f)).
Proof. attempt. Abort.

Example II_3_3 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example II_3_4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S f)))).
Proof. attempt. Abort.

Example II_3_5 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example II_3_6 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example II_4_2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S f)).
Proof. attempt. Abort.

Example II_4_3 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example II_4_4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S f)))).
Proof. attempt. Abort.

Example II_4_5 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example II_4_6 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example II_5_2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S f)))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S f)).
Proof. attempt. Abort.

Example II_5_3 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S f)))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example II_5_4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S f)))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S f)))).
Proof. attempt. Abort.

Example II_5_5 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S f)))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example II_5_6 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S f)))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

Example II_6_2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S (S f))))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S f)).
Proof. attempt. Abort.

Example II_6_3 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S (S f))))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example II_6_4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S (S f))))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S f)))).
Proof. attempt. Abort.

Example II_6_5 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S (S f))))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S f))))).
Proof. attempt. Abort.

Example II_6_6 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S (S (S f))))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S (S (S (S f)))))).
Proof. attempt. Abort.

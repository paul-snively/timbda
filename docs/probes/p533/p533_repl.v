Require Import Timbda.Syntax Timbda.Semantics Timbda.Compile Timbda.Checks.
From Stdlib Require Import ZArith List.
Import ListNotations.
Definition div0 : Expr :=
  App (Ret (VPrim PDiv)) (TupE [Ret (VInt 1); Ret (VInt 0)]).
Definition c1 : Expr := Choice (Ret (VInt 1)) div0.
Definition c2 : Expr := Choice div0 (Ret (VInt 2)).
Definition c3 : Expr := Choice (Ret (VInt 3)) div0.
Definition p3 : Expr := Seq (Seq c1 c2) c3.
Eval cbv in one_choice_site p3.
Eval cbv in peek_result p3 50.
Eval cbv in e_fuel p3.

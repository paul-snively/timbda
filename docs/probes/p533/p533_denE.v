Require Import Timbda.Syntax Timbda.Semantics.
From CTree Require Import CTree Eq.
From Stdlib Require Import ZArith List.
Import ListNotations.
Definition capture_program : Expr :=
  Timbda.Syntax.App (Timbda.Syntax.App
      (Timbda.Syntax.Ret (VLam TAny (Timbda.Syntax.Ret (VLam TAny
        (Timbda.Syntax.Block [(TAny, Some (VVar 1))]
             (Timbda.Syntax.Ret (VVar 0)))))))
      (Timbda.Syntax.Ret (VInt 7)))
    (Timbda.Syntax.Ret (VInt 8)).
Eval cbv in (match observe (denE nil capture_program 12%nat) with
  | @RetF _ _ _ _ (SOk (VVar 1)) => true
  | @RetF _ _ _ _ (SOk (VInt 7)) => false
  | _ => false end).
Definition capture_add : Expr :=
  Timbda.Syntax.App (Timbda.Syntax.Ret (VPrim PAdd))
    (Timbda.Syntax.TupE [capture_program; Timbda.Syntax.Ret (VInt 8)]).
Eval cbv in (match observe (denE nil capture_add 12%nat) with
  | @RetF _ _ _ _ SStuck => true
  | _ => false end).

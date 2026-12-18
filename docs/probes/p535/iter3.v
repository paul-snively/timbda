(* p535 measurement 3: cand_bag on the two amended-corpus normal forms. *)
From Stdlib Require Import ZArith List.
Require Import Timbda.Syntax Timbda.Eval.
Import ListNotations.

Compute cand_bag (App (Ret (VPrim PCons))
  (TupE [Block [(TInt, @None Val)] (Ret (VInt 1)); Ret (VInt 2)])).
Compute cand_bag (Block [(TAny, @None Val)]
  (App (Ret (VPrim PCons2))
     (TupE [TupE [Ret (VVar 0); Block [(TInt, @None Val)] (Ret (VInt 1))];
             Ret (VInt 2)]))).

(* p535 measurement 2: the three corpus iter cases against the LANDED kernel
   (Timbda.Eval.head_redex / norm with the Fig 13 arms).  Fuel 24 = corpus
   default. *)
From Stdlib Require Import ZArith List.
Require Import Timbda.Syntax Timbda.Eval.
Import ListNotations.

Compute head_redex (Iter IAll (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2))).
Compute norm 24 (Iter IAll (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2))).
Compute head_redex (Iter IFor (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2))).
Compute norm 24 (Iter IFor (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2))).
Compute head_redex (Iter IAll (Ret (VTup [VInt 1])) (Ret (VInt 2))).
Compute norm 24 (Iter IAll (Ret (VTup [VInt 1])) (Ret (VInt 2))).
Compute head_redex (Iter IIf (Ret (VInt 1)) (Ret (VInt 2))).
Compute norm 24 (Iter IIf (Ret (VInt 1)) (Ret (VInt 2))).

(* p536 measurement 13: the evaluator side of the iter soundness increment -
   which instances the matcher actually fires.  All Compute/Print, no claims. *)

From Stdlib Require Import ZArith List.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.
Import ListNotations.

(* the stuck-sibling instance: does the matcher fire IterFail there? *)
Compute head_redex (Iter IAll (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail))
                             (Ret (VInt 2))).

(* the HC_SeqR instance discharged by RewSound_IterFail_Seq *)
Compute head_redex (Iter IAll (Block nil (Seq Fail (Ret (VInt 5)))) (Ret (VInt 7))).

(* the HC_EqL valued-sibling instance discharged by RewSound_IterFail_Eq *)
Compute head_redex (Iter IFor (Block nil (Unify (Ret (VInt 7)) Fail)) (Ret (VInt 9))).

(* the delay-body IterAll instance discharged by RewSound_IterAll_Delay *)
Compute head_redex (Iter IAll (Block nil (Ret (VDelay (Ret (VInt 3))))) (Glob xH)).

(* the literal-body IterFor instance discharged by RewSound_IterFor *)
Compute head_redex (Iter IFor (Block nil (Ret (VInt 7))) (Glob xH)).

(* the decomp inventory of the stuck-sibling body *)
Compute decompCs (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail).

(* the VLam-body IterFor firing (the unsound family - does it fire?) *)
Compute head_redex (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))).

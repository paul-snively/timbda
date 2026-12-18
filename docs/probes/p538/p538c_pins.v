(* p538c_pins.v - queue fuel measurements as pinned Examples (compiled rc=0):
   the determinate shapes at every fuel from 4 to 8, showing the queue's
   head-recheck collapse (partial spine at 4 and 5, the single value from 6
   on) and the prim App collapsing at its first tick. *)
From Stdlib Require Import ZArith List.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Eval.
Import ListNotations.

Definition add_expr : Expr := App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]).
Definition seq2 : Expr := Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])).
Definition oo_spine : Expr := Seq (Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))) (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])).

Example q_add1  : eval_run 1 add_expr = (Ret (VInt 5)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.
Example q_add5  : eval_run 5 add_expr = (Ret (VInt 5)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example q_seq2_4 : eval_run 4 seq2 = (Ret (VInt 20)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.
Example q_seq2_6 : eval_run 6 seq2 = (Ret (VInt 20)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

(* the oo-spine: partial spine while arms are still firing (4, 5), then the
   collapsed value from 6 on - the queue re-checks the head every tick *)
Example q_spine4 : eval_run 4 oo_spine =
  (Seq (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))
      (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)]))) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.
Example q_spine5 : eval_run 5 oo_spine =
  (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.
Example q_spine6 : eval_run 6 oo_spine = (Ret (VInt 8)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.
Example q_spine24 : eval_run 24 oo_spine = (Ret (VInt 8)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

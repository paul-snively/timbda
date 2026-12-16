Require Import Timbda.Syntax Timbda.Semantics.
From Stdlib Require Import ZArith List.
Import ListNotations.

(* p533_expected: the DOCUMENTED-convention claims measured against the
   bugged kernel - every Example here FAILS at a6532be0 (rocq output
   recorded in the README).  This file is the counterparty the fix
   increments must turn green.  Run: `rocq c p533_expected.v`; each
   reflexivity fails with the unification diff quoted in the README. *)

Definition captured_slot : Expr :=
  Block [(TAny, Some (VVar 1))] (Ret (VVar 0)).

(* DESIGN-NOTES sec. 1: slot i cutoff d+i.  At d=1, VVar 1 must close: *)
Example p533x_closeE :
  closeE 1 [VInt 7] captured_slot = Block [(TAny, Some (VInt 7))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

(* a lambda closed under rho=[7] must substitute into its body's slots: *)
Definition outer_body : Expr :=
  Ret (VLam TAny (Block [(TAny, Some (VVar 1))] (Ret (VVar 0)))).

Example p533x_closeV :
  closeV 0 [VInt 7] (VLam TAny outer_body) =
    VLam TAny (Ret (VLam TAny (Block [(TAny, Some (VInt 7))] (Ret (VVar 0))))).
Proof. reflexivity. Qed.

(* liftE at nonzero depth shifts the slot reference exactly once: *)
Example p533x_liftE :
  liftE 1 1 captured_slot =
    Block [(TAny, Some (VVar 2))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

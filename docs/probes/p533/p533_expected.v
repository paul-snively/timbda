Require Import Timbda.Syntax Timbda.Semantics.
From Stdlib Require Import ZArith List.
Import ListNotations.

(* p533_expected: the DOCUMENTED-convention claims measured against the
   bugged kernel - every Example here FAILS at a6532be0 (rocq output
   recorded in the README).  This file is the counterparty the fix
   increments must turn green.  Run: `rocq c p533_expected.v`; each
   reflexivity fails with the unification diff quoted in the README.

   ---- AMENDMENT 2026-12-16 (fix increment, Coq-side landing) ----
   Re-run against the FIXED kernel:
   * `p533x_closeE` and `p533x_liftE` are now GREEN verbatim, and are pinned
     in the gate corpus (`coq/tests/KernelTest.v` family E, names
     `walker_closeE_slot_at_absolute_cutoff` / `walker_liftE_slot_at_absolute_cutoff`).
   * `p533x_closeV` was MIS-SPECIFIED by us, and it stays red for that
     reason, not a kernel reason.  As drafted, its term keeps BOTH lambdas
     inside the closed value (`VLam TAny (Ret (VLam TAny ...))`), so the
     slot reference `VVar 1` names the OUTERMOST lambda - a legitimate
     LOCAL binder that this `closeV` pass substitutes nothing for (rho=[7]
     is unused: the term is already closed).  Open residue is the CORRECT
     verdict there - the fixed kernel computes exactly the same open term
     the buggy kernel did (the draft never distinguished the two).  The
     capture shape the p533 trace actually exercised is the ONE-binder
     composition (`VLam TAny (Block ... )` closed under rho=[7]) - that
     pin is green and landed in family E as
     `closeV_capture_one_binder_up`.  Correction owned by us; the original
     Example text below is kept as the measurement record, unaltered. *)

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

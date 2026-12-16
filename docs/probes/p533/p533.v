Require Import Timbda.Syntax Timbda.Semantics Timbda.Compile Timbda.Checks.
From Stdlib Require Import ZArith List.
Import ListNotations.

(* p533: pins of the CURRENT (bugged) kernel state for issues #2 and #3,
   run against the built timbda-kernel derivation at a6532be0.  Every
   Example here closes by reflexivity - each one PINS THE DEFECT, house
   convention (the "should hold" claims live in p533_expected.v and are
   recorded as failures in the README). *)

(* ---------- issue #2: scan_sites / pick_site three-site bypass ---------- *)

Definition div0 : Expr :=
  App (Ret (VPrim PDiv)) (TupE [Ret (VInt 1); Ret (VInt 0)]).
Definition c1 : Expr := Choice (Ret (VInt 1)) div0.   (* left forced  *)
Definition c2 : Expr := Choice div0 (Ret (VInt 2)).   (* right forced *)
Definition c3 : Expr := Choice (Ret (VInt 3)) div0.   (* left forced  *)
Definition p3 : Expr := Seq (Seq c1 c2) c3.           (* three sites  *)

(* the Seq-prefix collapses the two-site Many into "zero": *)
Example p533_prefix_none :
  match scan_sites (e_fuel p3) (Seq c1 c2) with None => true | _ => false end = true.
Proof. reflexivity. Qed.

(* the third site is REVIVED as the "unique" site (existence pin; the
   exact term `Some (Ret (VInt 3), div0)` is shown by `Eval cbv` in
   p533_repl.v - a hand-derived exact-term pin mis-specified e_fuel p3
   at first contact and is kept out of the pins): *)
Example p533_scan_is_some :
  match one_choice_site p3 with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.

(* orientation reference for a lone site: *)
Example p533_lone : one_choice_site c3 = Some (Ret (VInt 3), div0).
Proof. reflexivity. Qed.

(* the false single site certifies one LEFT hint for every BrF: *)
Example p533_forced : peek_result p3 50 = Forced true.
Proof. reflexivity. Qed.

(* control: the documented two-site refusal still fires - three sites are
   the minimum that hides a Many inside a None: *)
Example p533_two_sites_trap : peek_result (Seq c1 c2) 50 = Trap.
Proof. reflexivity. Qed.

(* ---------- issue #3: Block slot cutoffs double-counted ---------- *)

Definition captured_slot : Expr :=
  Block [(TAny, Some (VVar 1))] (Ret (VVar 0)).

(* d=0 is a CORRECT residue (no slot binder layer; rho misses) - the
   corpus operates here, which is why it misses the defect: *)
Example p533_d0_residue :
  closeE 0 [VInt 7] captured_slot = Block [(TAny, Some (VVar 1))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

(* d=1: slot 0 sits at cutoff 1; VVar 1 is an outside binder and must
   close from rho.  The kernel uses cutoff 2*1+0 and leaves it open: *)
Example p533_closeE_double : closeE 1 [VInt 7] captured_slot = captured_slot.
Proof. reflexivity. Qed.

Example p533_liftE_double : liftE 1 1 captured_slot = captured_slot.
Proof. reflexivity. Qed.

Example p533_shrinkE_double : shrinkE 1 captured_slot = captured_slot.
Proof. reflexivity. Qed.

(* the leak chain, definitional: (1) closing a lambda carries its body's
   Block slots through closeE - the open slot survives into the stored
   VLam; (2) the app-time slot pre-pass (itself correctly cutoff-0 under
   the env) cannot recover the leaked variable: *)
Definition outer_body : Expr :=
  Ret (VLam TAny (Block [(TAny, Some (VVar 1))] (Ret (VVar 0)))).

Example p533_closeV_leaks :
  closeV 0 [VInt 7] (VLam TAny outer_body) =
    VLam TAny (Ret (VLam TAny (Block [(TAny, Some (VVar 1))] (Ret (VVar 0))))).
Proof. reflexivity. Qed.

Example p533_slots_residue :
  closeSlots [VInt 8] [(TAny, Some (VVar 1))] = Some [VVar 1; VInt 8].
Proof. reflexivity. Qed.

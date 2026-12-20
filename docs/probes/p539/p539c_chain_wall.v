(* Two measured facts about chains (2026-12-19).

   (1) The step lemma compiles ms-class (proved here, rc=0): *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation.
Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].

Lemma Denote_Seq_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Seq e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk _ => denE rho e2 f
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

(* (2) `rewrite` does not reach a `denE` occurrence inside a continuation
   lambda.  Measured transcript (p539dbg1 + the first p539o_fast compile,
   rc=1 "Tactic failure: Nothing to rewrite" on the fuel-6 mul arm placed
   under the `SOk _` branch): after `rewrite Denote_Seq_E` the goal shows

     r1 <-
     denE [] (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5;;
     match r1 with
     | SOk _ =>
         denE [] (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])) 5
     | SFail => sret SFail
     | SStuck => sret SStuck
     end ≅ sret (SOk (VInt 20))

   and `rewrite mul5_closeE` finds nothing.  The landed chains therefore peel
   first (bind_sret_l) and beta/iota-normalize (cbn [sret]) so the next arm
   sits AT THE HEAD before it is rewritten.  Honest note: `Show` output for a
   composed-pattern App net (rocq 9.1 composes the denE App-case match at
   elaboration) and the 90 s kills of the rewrite-then-kernel_cbn order are
   in the README transcript table. *)

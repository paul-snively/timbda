From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.
Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].
Ltac t1_norm := apply equ_wbisim_subrelation; kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
(* p542b - fuel alignment at the pinned IterChoice wall shape (increment 9). *)
Definition e_it : Expr :=
  Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)).
Definition lA : Expr := Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)).
Definition lB : Expr := Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7)).

Example q1 : eval_run 1 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q6 : eval_run 6 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.

Lemma bridge_iter_hc : forall (f : nat),
  denE nil e_it (S (S (S f))) ≈ cand_tree (eval_run 1 e_it) (S (S (S f))).
Proof.
  intros f. rewrite q1. cbn [cand_tree].
  transitivity (denE nil (Choice lA lB) (S (S (S (S f))))).
  - apply (RewSound_IterChoice IAll nil (Ret (VInt 3)) (Ret (VInt 1)) (Ret (VInt 7)) f).
  - apply equ_wbisim_subrelation. cbn [denE]. reflexivity.
Qed.

Lemma bridge_iter_hc6 : forall (f : nat),
  denE nil e_it (S (S (S f))) ≈ cand_tree (eval_run 6 e_it) (S (S (S f))).
Proof.
  intros f. rewrite q6. cbn [cand_tree].
  transitivity (denE nil (Choice lA lB) (S (S (S (S f))))).
  - apply (RewSound_IterChoice IAll nil (Ret (VInt 3)) (Ret (VInt 1)) (Ret (VInt 7)) f).
  - apply equ_wbisim_subrelation. cbn [denE]. reflexivity.
Qed.

(* a looping value candidate: iter-all with a tuple continuation answers cons *)
Definition e_loop : Expr := Iter IAll (Block nil (Ret (VInt 1))) (Ret (VTup [VInt 2])).

Example qloop1 : eval_run 1 e_loop
  = prim_app PCons [Block nil (Ret (VInt 1)); Ret (VTup [VInt 2])] :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma den_loop : denE nil e_loop (S (S (S 0))) ≅ sret (SOk (VTup [VInt 1; VInt 2])).
Proof.
  cbn [e_loop].
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret closeV prim_total prim_sres rev app].
  reflexivity.

  Show.
  rewrite Denote_Iter_E.
Abort.
Qed.

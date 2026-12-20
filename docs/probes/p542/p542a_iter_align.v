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
(* p542a - the named mid-loop iter wall revisited (increment 9 probe). *)
Definition e_it : Expr :=
  Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)).
Definition lA : Expr := Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)).
Definition lB : Expr := Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7)).

Example q0 : eval_run 0 e_it = e_it :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q1 : eval_run 1 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q2 : eval_run 2 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q3 : eval_run 3 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q6 : eval_run 6 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q12 : eval_run 12 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example q24 : eval_run 24 e_it = lA :: lB :: @nil Expr. Proof. vm_compute. reflexivity. Qed.
Example qbanA : eval_run 6 lA = lA :: @nil Expr. Proof. vm_compute. reflexivity. Qed.

(* denotation side: chain at symbolic fuel *)
Lemma den_it_choice : forall (f : nat),
  denE nil e_it (S (S (S f)))
  ≈ denE nil (Choice lA lB) (S (S (S f))).
Proof.
  intros f. apply RewSound_IterChoice.
Qed.

Lemma den_choice_open : forall (f : nat),
  denE nil (Choice lA lB) (S (S (S f)))
  ≅ br2 (denE nil lA (S (S f))) (denE nil lB (S (S f))).
Proof. intros. cbn [denE]. reflexivity. Qed.

(* the alignment attempt: denote fuel S^3, leaf fuel S^2, queue fuel 1 *)
Lemma bridge_iter_hc : forall (f : nat),
  denE nil e_it (S (S (S f)))
  ≈ cand_tree (eval_run 1 e_it) (S (S f)).
Proof.
  intros f.
  rewrite q1. cbn [cand_tree].
  apply equ_wbisim_subrelation.
  rewrite den_it_choice. apply equ_wbisim_subrelation.
  rewrite den_choice_open. f_equal.
  - apply equ_wbisim_subrelation. reflexivity.
  - reflexivity.
Qed.

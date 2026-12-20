From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics Timbda.Eval Timbda.RuleAst Timbda.Denotation.

(* fast row probe: same statements, cbv peeling (t1_norm with cbn replaced by cbv) *)
Lemma prim_total_PGt_true_helper : forall a b, Z.ltb b a = true -> True.
Proof. intros. split. Qed.
Lemma RewSound_DotDot : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PDotDot [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VTup (map VInt (seq_z a b)))) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_Gt1 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = true ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S (S f))))).
Proof. intros a b rho f H. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. rewrite bind_sret_l. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. rewrite (prim_total_PGt_true a b H). cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_total prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. reflexivity. Qed.

Lemma RewSound_Gt2 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = false ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof. intros a b rho f H. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. rewrite bind_sret_l. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. rewrite (prim_total_PGt_false a b H). cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_total prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]. reflexivity. Qed.

Lemma RewSound_PrimFail2 : forall (p : Prim) (v1 v2 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PFail ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_Prim2 : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret v) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_Add : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PAdd [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt (a + b))) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IterAll_Glob : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IterAll_Delay : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IterIf : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IterAll : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S (S f))))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IterFail_Eq : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_IsInt1 : forall (a : Z) (rho : env) (f : nat),
  denE rho (prim_app PIsInt [Ret (VInt a)]) (S (S (S (S f))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S f)))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.

Lemma RewSound_PrimFail1 : forall (p : Prim) (v0 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PFail ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
    ≈ denE rho Fail (S (S (S (S f)))).
Proof. intros. apply equ_wbisim_subrelation. cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]; repeat (first [ rewrite bind_sret_l | progress (cbv [denE denE_tup apply_c iter_step closeSlots closeV closeE prim_app prim_sres unify_top unify_seq sret root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb walkSlotsV anySlotsV negb andb rev app length fillC]) ]); reflexivity. Qed.


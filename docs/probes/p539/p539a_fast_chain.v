(* Probe p539o (2026-12-19): the fast chain architecture for increment 7 (T8
   step-3).  Equ-level companion rows + a symbolic-fuel Seq step lemma + a
   bounded rewrite chain; no fresh normalization of a concrete-fuel App net
   anywhere.  This file is the landing text; it also re-proves the two
   landed lemmas whose peels dominate the build (add5_closeE, seq2_closeE6)
   at ms-class cost, shadowing their names as a landcheck. *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import EquNotations.
Import CTreeNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics
  Timbda.Denotation Timbda.Eval.

(* Tactic re-declarations, delta lists verbatim from Denotation.v (Ltac
   export across Require is not assumed). *)
Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].
Ltac kernel_cbn_foldprim :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].
Ltac t1_eq := kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
Ltac t1_eq_fold := kernel_cbn_foldprim;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn_foldprim ]).

(* kernel prim-table pins (vm_compute, ms-class) *)
Lemma prim_total_PAdd_5 : prim_total PAdd [VInt 2; VInt 3] = PRes (VInt 5).
Proof. vm_compute. reflexivity. Qed.

Lemma prim_total_PMul_20 : prim_total PMul [VInt 4; VInt 5] = PRes (VInt 20).
Proof. vm_compute. reflexivity. Qed.

Lemma prim_total_PSub_8 : prim_total PSub [VInt 9; VInt 1] = PRes (VInt 8).
Proof. vm_compute. reflexivity. Qed.

(* Ret head, fuel-independent *)
Lemma denE_ret_closeE : forall (v : Val) (f : nat),
  denE nil (Ret v) (S f) ≅ sret (SOk (closeV 0 nil v)).
Proof. intros. rewrite denE_ret_S. reflexivity. Qed.

(* Equ companions of the Fig. 10 rows: the landed `RewSound_Prim2` peel verbatim,
   stated at `≅` (it covers every 2-ary prim, PAdd included) so the chains below rewrite with them.  Symbolic fuel:
   kernel_cbn stops at `f` and never materializes a concrete-fuel net, so the
   cbn match-lifting blow-up (docs/DESIGN-NOTES.md § 9, p539 d-series) does
   not fire. *)
Lemma Denote_Prim2_E : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≅ denE rho (Ret v) (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 v rho f Hprim. t1_eq_fold.
  rewrite Hprim. kernel_cbn. reflexivity.
Qed.

(* Symbolic-fuel step lemma for Seq (the Denote_Choice pattern). *)
Lemma Denote_Seq_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Seq e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk _ => denE rho e2 f
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

(* ---------- arms at budget fuels, as row instances ---------- *)

(* amended proof of the landed add5_closeE (was: t1_eq peel, 16 s class) *)
Lemma add5_closeE :
  denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5
    ≅ sret (SOk (VInt 5)).
Proof.
  change (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
    with (prim_app PAdd [Ret (VInt 2); Ret (VInt 3)]).
  rewrite (Denote_Prim2_E PAdd (VInt 2) (VInt 3) (VInt 5) nil 0 prim_total_PAdd_5).
  rewrite denE_ret_closeE. cbn [closeV Z.add]. reflexivity.
Qed.

Lemma mul5_closeE :
  denE nil (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])) 5
    ≅ sret (SOk (VInt 20)).
Proof.
  change (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))
    with (prim_app PMul [Ret (VInt 4); Ret (VInt 5)]).
  rewrite (Denote_Prim2_E PMul (VInt 4) (VInt 5) (VInt 20) nil 0 prim_total_PMul_20).
  rewrite denE_ret_closeE. cbn [closeV Z.mul]. reflexivity.
Qed.

Lemma sub6_closeE :
  denE nil (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])) 6
    ≅ sret (SOk (VInt 8)).
Proof.
  change (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)]))
    with (prim_app PSub [Ret (VInt 9); Ret (VInt 1)]).
  rewrite (Denote_Prim2_E PSub (VInt 9) (VInt 1) (VInt 8) nil 1 prim_total_PSub_8).
  rewrite denE_ret_closeE. cbn [closeV Z.sub]. reflexivity.
Qed.

(* amended proof of the landed ret20_closeE6 (was: t1_eq peel) *)
Lemma ret20_closeE6 : denE nil (Ret (VInt 20)) 6 ≅ sret (SOk (VInt 20)).
Proof. rewrite denE_ret_closeE. cbn [closeV]. reflexivity. Qed.

Lemma ret8_closeE7 : denE nil (Ret (VInt 8)) 7 ≅ sret (SOk (VInt 8)).
Proof. rewrite denE_ret_closeE. cbn [closeV]. reflexivity. Qed.

(* ---------- the Seq bridge at fuel 6, reproved as a chain (amendment of
   seq2_closeE6, measured 146 s as a plain peel) ---------- *)
Lemma seq2_closeE6 : denE nil seq2 6 ≅ sret (SOk (VInt 20)).
Proof.
  unfold seq2.
  rewrite Denote_Seq_E.
  rewrite add5_closeE.             (* head arm *)
  rewrite bind_sret_l.
  cbn [sret].                      (* beta + iota: mul arm exposed at the head *)
  rewrite mul5_closeE.
  reflexivity.
Qed.

(* ---------- the three-layer oo-spine at fuel 7 (T8 step-3) ---------- *)
Definition oo_spine : Expr :=
  Seq seq2 (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])).

Example oo7_queue : eval_run 7 oo_spine = (Ret (VInt 8)) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Lemma oo7_closeE : denE nil oo_spine 7 ≅ sret (SOk (VInt 8)).
Proof.
  unfold oo_spine.
  rewrite Denote_Seq_E.            (* spine -> bind (denE nil seq2 6) K *)
  rewrite seq2_closeE6.            (* head arm *)
  rewrite bind_sret_l.
  cbn [sret].                      (* beta + iota: sub arm exposed at the head *)
  rewrite sub6_closeE.
  reflexivity.
Qed.

Lemma Bridge_Spine7 :
  denE nil oo_spine 7 ≈ cand_tree (eval_run 7 oo_spine) 7.
Proof.
  change (eval_run 7 oo_spine) with ((Ret (VInt 8)) :: @nil Expr).
  cbn [cand_tree]. unfold oo_spine.
  apply equ_wbisim_subrelation.
  transitivity (sret (SOk (VInt 8))).
  - apply oo7_closeE.
  - symmetry. apply ret8_closeE7.
Qed.

Print Assumptions Denote_Prim2_E.
Print Assumptions Denote_Seq_E.
Print Assumptions seq2_closeE6.
Print Assumptions oo7_closeE.
Print Assumptions Bridge_Spine7.

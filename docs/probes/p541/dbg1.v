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
Ltac t1_norm := apply equ_wbisim_subrelation; kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).


(* ---------- increment-8 chain ingredients (probe p541, 2026-12-19) ----------
   symbolic-fuel step lemmas and pins; every proof is kernel_cbn/reflexivity on a
   one-layer goal (sub-ms).  rewrite-then-peel order: after each rewrite the next
   arm sits at the head, then bind_sret_l + beta/iota exposes it. *)

Lemma Denote_App_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (App e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk v1 =>
          match v1 with
          | VTup nil => sret SFail
          | _ =>
              denE rho e2 f >>= fun r2 =>
              match r2 with
              | SOk v2 => apply_c rho f v1 v2
              | SFail => sret SFail
              | SStuck => sret SStuck
              end
          end
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_TupE_E : forall (es : list Expr) (rho : env) (f : nat),
  denE rho (TupE es) (S f) ≅ denE_tup rho es nil f.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma denE_tup_nil_S : forall (acc : list Val) (rho : env) (f : nat),
  denE_tup rho nil acc (S f) = sret (SOk (VTup (rev acc))).
Proof. reflexivity. Qed.

Lemma denE_tup_cons_S : forall (e : Expr) (rest : list Expr) (acc : list Val) (rho : env) (f : nat),
  denE_tup rho (e :: rest) acc (S f)
  = denE rho e f >>= fun r =>
      match r with
      | SOk v => denE_tup rho rest (v :: acc) f
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. reflexivity. Qed.

Lemma Denote_Iter_E : forall (ic : IterComb) (b r : Expr) (rho : env) (f : nat),
  denE rho (Iter ic b r) (S f)
  ≅ denE rho b f >>= fun rb =>
      match rb with
      | SOk v => iter_step rho f ic v r
      | SFail => denE rho r f
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_IterStep_IAll_E : forall (v : Val) (r : Expr) (rho : env) (f : nat),
  iter_step rho (S f) IAll v r
  ≅ denE rho r f >>= fun rr =>
      match rr with
      | SOk rv => sret (prim_sres (prim_total PCons [v; rv]))
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_IterStep_IIf_E : forall (v : Val) (r : Expr) (rho : env) (f : nat),
  iter_step rho (S f) IIf v r
  ≅ match v with VDelay e1 => denE rho e1 f | _ => sret SStuck end.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Block_nil_E : forall (e : Expr) (rho : env) (f : nat),
  denE rho (Block nil e) (S f) ≅ denE rho e f.
Proof. intros. kernel_cbn. reflexivity. Qed.

Lemma Denote_Glob_E : forall (g : ident) (rho : env) (f : nat),
  denE rho (Glob g) f ≅ sret SStuck.
Proof. intros. destruct f; cbn; reflexivity. Qed.

Lemma Denote_Fail_E : forall (rho : env) (f : nat),
  denE rho Fail (S f) ≅ sret SFail.
Proof. intros. cbn. reflexivity. Qed.

Lemma Denote_Unify_E : forall (e1 e2 : Expr) (rho : env) (f : nat),
  denE rho (Unify e1 e2) (S f)
  ≅ denE rho e1 f >>= fun r1 =>
      match r1 with
      | SOk v1 =>
          denE rho e2 f >>= fun r2 =>
          match r2 with
          | SOk v2 => sret (unify_top v1 v2 f)
          | SFail => sret SFail
          | SStuck => sret SStuck
          end
      | SFail => sret SFail
      | SStuck => sret SStuck
      end.
Proof. intros. kernel_cbn. reflexivity. Qed.

(* generic prim-app equ companions at symbolic rho and symbolic fuel *)
Lemma Denote_Prim2_E : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
  ≅ denE rho (Ret v) (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 v rho f Hprim.
  change (prim_app p [Ret v1; Ret v2]) with (App (Ret (VPrim p)) (TupE [Ret v1; Ret v2])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_nil_S. cbn [apply_c rev app].
  Show.
  rewrite Hprim.

Abort.
Qed.

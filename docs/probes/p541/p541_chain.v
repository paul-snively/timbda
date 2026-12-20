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
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres]. rewrite denE_ret_S.
  reflexivity.
Qed.

Lemma Denote_Prim1_E : forall (p : Prim) (v0 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
  ≅ denE rho (Ret v) (S (S (S (S f)))).
Proof.
  intros p v0 v rho f Hprim.
  change (prim_app p [Ret v0]) with (App (Ret (VPrim p)) (TupE [Ret v0])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres]. rewrite denE_ret_S.
  reflexivity.
Qed.

Lemma Denote_Prim2_Fail_E : forall (p : Prim) (v1 v2 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PFail ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
  ≅ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 rho f Hprim.
  change (prim_app p [Ret v1; Ret v2]) with (App (Ret (VPrim p)) (TupE [Ret v1; Ret v2])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres denE].
  reflexivity.
Qed.

Lemma Denote_Prim1_Fail_E : forall (p : Prim) (v0 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PFail ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
  ≅ denE rho Fail (S (S (S (S f)))).
Proof.
  intros p v0 rho f Hprim.
  change (prim_app p [Ret v0]) with (App (Ret (VPrim p)) (TupE [Ret v0])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret]. rewrite denE_tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  rewrite Hprim. cbn [prim_sres denE].
  reflexivity.
Qed.

(* symbolic prim-table reflections for the concrete instance rows *)
Lemma prim_total_PAdd_sym : forall (a b : Z) (rho : env),
  prim_total PAdd [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PRes (closeV 0 rho (VInt (a + b))).
Proof. intros. cbn [prim_total closeV]. reflexivity. Qed.

Lemma prim_total_PGt_true_sym : forall (a b : Z) (rho : env),
  Z.ltb b a = true ->
  prim_total PGt [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PRes (closeV 0 rho (VInt a)).
Proof. intros a b rho H. cbn [prim_total closeV]. rewrite H. cbn. reflexivity. Qed.

Lemma prim_total_PGt_false_sym : forall (a b : Z) (rho : env),
  Z.ltb b a = false ->
  prim_total PGt [closeV 0 rho (VInt a); closeV 0 rho (VInt b)] = PFail.
Proof. intros a b rho H. cbn [prim_total closeV]. rewrite H. cbn. reflexivity. Qed.

Lemma prim_total_PIsInt_sym : forall (a : Z) (rho : env),
  prim_total PIsInt [closeV 0 rho (VInt a)] = PRes (closeV 0 rho (VInt a)).
Proof. intros. cbn [prim_total closeV]. reflexivity. Qed.

Lemma prim_total_PDotDot_sym : forall (a b : Z) (rho : env),
  prim_total PDotDot [closeV 0 rho (VInt a); closeV 0 rho (VInt b)]
    = PRes (closeV 0 rho (VTup (map VInt (seq_z a b)))).
Proof. intros. cbn [prim_total closeV]. rewrite closeV_map_VInt. reflexivity. Qed.

Lemma RewSound_Add : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PAdd [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt (a + b))) (S (S (S (S (S f))))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PAdd (VInt a) (VInt b) (VInt (a + b)) rho f (prim_total_PAdd_sym a b rho)).
  reflexivity.
Qed.

Lemma RewSound_Gt1 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = true ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S (S f))))).
Proof.
  intros a b rho f H. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PGt (VInt a) (VInt b) (VInt a) rho f (prim_total_PGt_true_sym a b rho H)).
  reflexivity.
Qed.

Lemma RewSound_Gt2 : forall (a b : Z) (rho : env) (f : nat),
  Z.ltb b a = false ->
  denE rho (prim_app PGt [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros a b rho f H. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_Fail_E PGt (VInt a) (VInt b) rho f (prim_total_PGt_false_sym a b rho H)).
  reflexivity.
Qed.

Lemma RewSound_IsInt1 : forall (a : Z) (rho : env) (f : nat),
  denE rho (prim_app PIsInt [Ret (VInt a)]) (S (S (S (S f))))
    ≈ denE rho (Ret (VInt a)) (S (S (S (S f)))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_E PIsInt (VInt a) (VInt a) rho f (prim_total_PIsInt_sym a rho)).
  reflexivity.
Qed.

Lemma RewSound_Prim2 : forall (p : Prim) (v1 v2 v : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PRes (closeV 0 rho v) ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret v) (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 v rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E p v1 v2 v rho f Hprim).
  reflexivity.
Qed.

Lemma RewSound_PrimFail1 : forall (p : Prim) (v0 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v0] = PFail ->
  denE rho (prim_app p [Ret v0]) (S (S (S (S f))))
    ≈ denE rho Fail (S (S (S (S f)))).
Proof.
  intros p v0 rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim1_Fail_E p v0 rho f Hprim).
  reflexivity.
Qed.

Lemma RewSound_PrimFail2 : forall (p : Prim) (v1 v2 : Val) (rho : env) (f : nat),
  prim_total p [closeV 0 rho v1; closeV 0 rho v2] = PFail ->
  denE rho (prim_app p [Ret v1; Ret v2]) (S (S (S (S (S f)))))
    ≈ denE rho Fail (S (S (S (S (S f))))).
Proof.
  intros p v1 v2 rho f Hprim. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_Fail_E p v1 v2 rho f Hprim).
  reflexivity.
Qed.

Lemma RewSound_DotDot : forall (a b : Z) (rho : env) (f : nat),
  denE rho (prim_app PDotDot [Ret (VInt a); Ret (VInt b)]) (S (S (S (S (S f)))))
    ≈ denE rho (Ret (VTup (map VInt (seq_z a b)))) (S (S (S (S (S f))))).
Proof.
  intros. apply equ_wbisim_subrelation.
  rewrite (Denote_Prim2_E PDotDot (VInt a) (VInt b) (VTup (map VInt (seq_z a b))) rho f (prim_total_PDotDot_sym a b rho)).
  reflexivity.
Qed.

Lemma RewSound_IterAll : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S (S f))))).
Proof.
  intros rho v w f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret v); Ret w]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret v); Ret w])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite denE_tup_cons_S. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite denE_tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

Lemma RewSound_IterFail_Eq : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof.
  intros ic rho v e f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite Denote_Unify_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite Denote_Fail_E. rewrite bind_sret_l. cbn [sret].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

Lemma RewSound_IterAll_Glob : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S (S f))))).
Proof.
  intros rho v g f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite Denote_Glob_E. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret v); Glob g]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret v); Glob g])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite denE_tup_cons_S. rewrite Denote_Glob_E. rewrite bind_sret_l. cbn [sret].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

Lemma RewSound_IterAll_Delay : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S (S f))))).
Proof.
  intros rho e1 w f. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IAll_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  change (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) with (App (Ret (VPrim PCons)) (TupE [Block nil (Ret (VDelay e1)); Ret w])).
  rewrite Denote_App_E. rewrite denE_ret_S. rewrite bind_sret_l. cbn [closeV].
  rewrite Denote_TupE_E. rewrite denE_tup_cons_S. rewrite Denote_Block_nil_E.
  rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite denE_tup_cons_S. rewrite denE_ret_S. rewrite bind_sret_l. cbn [sret].
  rewrite denE_tup_nil_S. cbn [apply_c rev app].
  rewrite bind_sret_l. cbn [sret].
  reflexivity.
Qed.

Lemma RewSound_IterIf : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof.
  intros rho v e2 f H. apply equ_wbisim_subrelation.
  rewrite Denote_Iter_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite bind_sret_l. cbn [sret].
  rewrite Denote_IterStep_IIf_E. cbn [closeV closeE]. rewrite denE_ret_S.
  rewrite (closeV_lit rho v H). rewrite (closeV_lit rho v H).
  rewrite Denote_Block_nil_E. rewrite Denote_Block_nil_E. rewrite denE_ret_S.
  rewrite (closeV_lit rho v H).
  reflexivity.
Qed.

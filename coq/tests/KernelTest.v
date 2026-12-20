(* Timbda-0 kernel tests (M0 gate of docs/PLAN.md § 5: "T1 for ~12 core rules").
   Five families:
   A. every discharged T1 row instantiates its `Rew` ctor (ctor <-> soundness
      pair per rule); plus witnesses that the deferred rows' ctors are
      inhabited (their RewSound_* statements are M3 targets, Denotation.v header);
   B. RewSound_* applied to concrete kernel terms (fuel transfers as stated);
   C. rw_step context-closure witnesses and the br2 candidate-set bridge;
   D. the Eval.v head table: selection, the Fig. 9 taxonomy agreement
      (stuck lambda/variable pairs, lines 441-445), and normalization probes.
   E. the T8 step 2 work-queue scheduler (Eval.v eval_run): candidate sets
      run as queue data - candidate growth, lane retention, bag-pin agreements.
   Zero `Admitted` in the kernel theory, and Timbda introduces no axioms; every
   `≈`-level lemma inherits exactly one stdlib axiom, `Eqdep.Eq_rect_eq.eq_rect_eq`,
   from the vendored ctrees Program machinery (docs/RULES-AUDIT.md § 6); the Print
   Assumptions commands at the end of this file print that status at build time.

   Constructor witnesses are written with `@`-prefixes so their arity never
   depends on Coq's automatic implicit-argument insertion. *)

From Stdlib Require Import ZArith List.
(* No direct Stdlib.Bool import: its level-40 `&&&` notation clashes with the
   ctrees chain (see Denotation.v header); Bool arrives transitively.
   `Z.neq` witnesses below use `discriminate` on the pinned integer literals
   rather than `lia`, to keep this file's notation environment identical to
   Denotation.v's. *)
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Import CTreeNotations.
Local Open Scope ctree_scope.

Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval.
Require Import Timbda.RuleAst.   (* generated RuleID/selected_rows (M1 item 1) *)

(* ---------- A. ctor <-> discharged-rule pairs ---------- *)

Example ctor_Seq      : Rew (Seq (Ret VUnit) Fail) Fail := @RewSeq VUnit Fail.
Example ctor_Norm1    : Rew (Unify (Ret VUnit) (Seq Fail Fail))
                            (Seq Fail (Unify (Ret VUnit) Fail)) :=
  @RewNorm1 VUnit Fail Fail.
Example ctor_Norm2    : Rew (Unify (Ret VUnit) (Unify Fail Fail))
                            (Seq (Unify (Ret VUnit) Fail) (Unify (Ret VUnit) Fail)) :=
  @RewNorm2 VUnit Fail Fail.
Example ctor_Norm3    : Rew (Unify (Seq Fail Fail) Fail)
                            (Seq Fail (Unify Fail Fail)) :=
  @RewNorm3 Fail Fail Fail.
Example ctor_Norm4    : Rew (Unify (Unify (Ret VUnit) Fail) Fail)
                            (Seq (Unify (Ret VUnit) Fail) (Unify (Ret VUnit) Fail)) :=
  @RewNorm4 VUnit Fail Fail.
Example ctor_Norm5    : Rew (Seq (Seq Fail Fail) Fail)
                            (Seq Fail (Seq Fail Fail)) :=
  @RewNorm5 Fail Fail Fail.
Example ctor_EqK1     : Rew (Unify (Ret (VInt 42)) (Ret (VInt 42))) (Ret (VInt 42)) :=
  @RewEqK1 (VInt 42) eq_refl.
Example ctor_EqK2     : Rew (Unify (Ret (VInt 1)) (Ret (VInt 2))) Fail :=
  @RewEqK2 (VInt 1) (VInt 2) eq_refl eq_refl ltac:(intros Heq; discriminate).
Example ctor_EqTup2   : Rew (Unify (Ret (VTup [VUnit])) (Ret (VTup [VUnit; VUnit]))) Fail :=
  @RewEqTup2 [VUnit] [VUnit; VUnit] ltac:(intros H; cbn [length] in H; discriminate).
Example ctor_EqFail   : Rew (Unify (Ret VUnit) (Ret (VInt 3))) Fail :=
  @RewEqFail VUnit (VInt 3) eq_refl.
Example ctor_BetaT0   : Rew (App (Ret (VTup nil)) (TupE [Ret VTrue])) Fail :=
  @RewBetaT0 (TupE [Ret VTrue]).
Example ctor_Add      : Rew (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) (Ret (VInt 42)) :=
  @RewAdd 7 35.
Example ctor_Gt1      : Rew (prim_app PGt [Ret (VInt 5); Ret (VInt 2)]) (Ret (VInt 5)) :=
  @RewGt1 5 2 eq_refl.
Example ctor_Gt2      : Rew (prim_app PGt [Ret (VInt 2); Ret (VInt 5)]) Fail :=
  @RewGt2 2 5 eq_refl.
Example ctor_IsInt1   : Rew (prim_app PIsInt [Ret (VInt 5)]) (Ret (VInt 5)) :=
  @RewIsInt1 5.
Example ctor_IsInt2   : Rew (prim_app PIsInt [Ret VTrue]) Fail :=
  @RewIsInt2 VTrue eq_refl.
Example ctor_Cons     : Rew (prim_app PCons [Ret VTrue; Ret (VTup [VUnit])])
                            (Ret (VTup [VTrue; VUnit])) :=
  @RewCons VTrue [VUnit].
Example ctor_DotDot   : Rew (prim_app PDotDot [Ret (VInt 1); Ret (VInt 3)])
                            (Ret (VTup (map VInt (seq_z 1 3)))) :=
  @RewDotDot 1 3.
(* The row above cannot see the range's endpoints, so pin the materialisation
   itself: `lo..hi` is inclusive (paper line 459; pinned Red.hs:1384 `[i <-
   [l..h]]`) and empty when lo > hi.  Found by the corpus corner - see
   docs/DESIGN-NOTES.md sec. 8. *)
Example dotdot_range_inclusive :
  prim_total PDotDot [VInt 1; VInt 3] = PRes (VTup [VInt 1; VInt 2; VInt 3]) :=
  eq_refl.
Example dotdot_single_element :
  prim_total PDotDot [VInt 2; VInt 2] = PRes (VTup [VInt 2]) := eq_refl.
Example dotdot_descending_empty :
  prim_total PDotDot [VInt 5; VInt 2] = PRes (VTup (@nil Val)) := eq_refl.
Example ctor_Prim     : Rew (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) (Ret (VInt 42)) :=
  @RewPrim PAdd [VInt 7; VInt 35] (VInt 42) eq_refl.
Example ctor_PrimFail : Rew (prim_app PIsInt [Ret VTrue]) Fail :=
  @RewPrimFail PIsInt [VTrue] eq_refl.
Example ctor_HpAlpha  : Rew (Block [(TAny, Some VUnit)] Fail) (Block [(TAny, Some VUnit)] Fail) :=
  @RewHpAlpha [(TAny, Some VUnit)] Fail.
Example ctor_LamAlpha : Rew (Ret (VLam TAny (Glob xH))) (Ret (VLam TAny (Glob xH))) :=
  @RewLamAlpha TAny (Glob xH).

(* Deferred-row ctor witnesses (soundness statements are M3 targets). *)

Example ctor_BetaL :
  Rew (App (Ret (VLam TAny (Glob xH))) (Ret VUnit))
      (Block [(TAny, @None Val)] (Seq (Unify (Ret (VVar 0)) (Ret VUnit)) (Glob xH))) :=
  @RewBetaL TAny (Glob xH) (Ret VUnit).

Example ctor_BetaT :
  Rew (App (Ret (VTup [VUnit; VTrue])) (Ret VUnit))
      (Block [(@TAny, @None Val)]
             (Seq (Unify (Ret (VVar 0)) (Ret VUnit))
                  (Choice (Block nil (Seq (Unify (Ret (VVar 0)) (Ret (VInt 0)))
                                          (Ret (liftV 1 0 VUnit))))
                          (Block nil (Seq (Unify (Ret (VVar 0)) (Ret (VInt 1)))
                                          (Ret (liftV 1 0 VTrue))))))) :=
  @RewBetaT [VUnit; VTrue] (Ret VUnit) ltac:(intros H; discriminate).

Example ctor_EqTup1 :
  Rew (Unify (Ret (VTup [VUnit])) (Ret (VTup [VUnit])))
      (Seq (Unify (Ret VUnit) (Ret VUnit)) (Ret (VTup [VUnit]))) :=
  @RewEqTup1 [VUnit] [VUnit] eq_refl.

Example ctor_Subst :
  Rew (Block [(TAny, Some VUnit)] (Ret (VVar 0)))
      (Block [(TAny, Some VUnit)] (Ret VUnit)) :=
  @RewSubst [(TAny, Some VUnit)] 0 VUnit HS_Hole eq_refl.

Example ctor_Gc1 :
  (* dropSlot of the only slot + shrinkE of the body: the RHS normalizes to the
     empty-block term `Block [] Fail` (docs/DESIGN-NOTES.md, Fig. 8 GC1). *)
  Rew (Block [(TAny, Some VUnit)] Fail) (Block [] Fail) :=
  @RewGc1 [(TAny, Some VUnit)] 0 Fail
    ltac:(intros H; cbv in H; discriminate)
    ltac:(cbv; reflexivity).

Example ctor_PromoteL :
  Rew (Block [(TAny, @None Val)] (Unify (Ret (VVar 0)) (Ret VUnit)))
      (Block [(TAny, Some VUnit)] (Ret VUnit)) :=
  @RewPromoteL [(TAny, @None Val)] 0 HC_Hole VUnit
    ltac:(cbv; reflexivity)
    ltac:(cbv; reflexivity)
    ltac:(cbv; reflexivity).

Example ctor_PromoteR :
  Rew (Block [(TAny, @None Val)] (Unify (Ret VUnit) (Ret (VVar 0))))
      (Block [(TAny, Some VUnit)] (Ret VUnit)) :=
  @RewPromoteR [(TAny, @None Val)] 0 HC_Hole VUnit
    ltac:(cbv; reflexivity)
    ltac:(cbv; reflexivity)
    ltac:(cbv; reflexivity).

Example ctor_IterFail  : Rew (Iter IAll (Block nil Fail) Fail) Fail :=
  @RewIterFail IAll nil HC_Hole Fail.
Example ctor_IterChoice :
  Rew (Iter IAll (Block nil (Choice Fail Fail)) Fail)
      (Choice (Iter IAll (Block nil (Block nil Fail)) Fail)
              (Iter IAll (Block nil (Block nil Fail)) Fail)) :=
  @RewIterChoice IAll nil HC_Hole Fail Fail Fail
    ltac:(cbv; reflexivity).
Example ctor_IterIf    : Rew (Iter IIf (Block nil (Ret (VDelay Fail))) Fail)
                             (Block nil (Block nil Fail)) :=
  @RewIterIf nil Fail Fail.
Example ctor_IterAll   : Rew (Iter IAll (Block nil (Ret VUnit)) Fail)
                             (prim_app PCons [Block nil (Ret VUnit); Fail]) :=
  @RewIterAll nil VUnit Fail.
Example ctor_IterFor   : Rew (Iter IFor (Block nil (Ret VUnit)) Fail)
                             (Block [(@TAny, @None Val)]
                                    (prim_app PCons2
                                      [TupE [Ret (VVar 0); Block nil (Ret VUnit)]; Fail])) :=
  @RewIterFor nil VUnit Fail.

(* ---------- B. RewSound_* applied to concrete kernel terms (discharged rows) *)

Example sound_Seq :
  denE nil (Seq (Ret VUnit) Fail) (S (S 2)) ≈ denE nil Fail (S 2) :=
  RewSound_Seq VUnit Fail nil 2.

Example sound_BetaT0 :
  denE nil (App (Ret (VTup nil)) (TupE [Ret VTrue])) (S (S 1))
    ≈ denE nil Fail (S (S 1)) :=
  RewSound_BetaT0 (TupE [Ret VTrue]) nil 1.

Example sound_EqK1_int :
  denE nil (Unify (Ret (VInt 42)) (Ret (VInt 42))) (S (S 8))
    ≈ denE nil (Ret (VInt 42)) (S (S 8)) :=
  RewSound_EqK1 (VInt 42) nil 8 eq_refl.

Example sound_EqK1_unit :
  denE nil (Unify (Ret VUnit) (Ret VUnit)) (S (S 8))
    ≈ denE nil (Ret VUnit) (S (S 8)) :=
  RewSound_EqK1 VUnit nil 8 eq_refl.

Example sound_EqK1_false :
  denE nil (Unify (Ret VFalse) (Ret VFalse)) (S (S 8))
    ≈ denE nil (Ret VFalse) (S (S 8)) :=
  RewSound_EqK1 VFalse nil 8 eq_refl.

Example sound_EqK2_int :
  denE nil (Unify (Ret (VInt 1)) (Ret (VInt 2))) (S (S 3))
    ≈ denE nil Fail (S (S 3)) :=
  RewSound_EqK2 (VInt 1) (VInt 2) nil 3 eq_refl eq_refl
    ltac:(intros Heq; discriminate).

Example sound_EqK2_cross :
  denE nil (Unify (Ret VTrue) (Ret (VInt 1))) (S (S 3))
    ≈ denE nil Fail (S (S 3)) :=
  RewSound_EqK2 VTrue (VInt 1) nil 3 eq_refl eq_refl
    ltac:(intros Heq; discriminate).

Example sound_EqTup2 :
  denE nil (Unify (Ret (VTup [VUnit])) (Ret (VTup [VUnit; VUnit]))) (S (S 1))
    ≈ denE nil Fail (S (S 1)) :=
  RewSound_EqTup2 [VUnit] [VUnit; VUnit] nil 1
    ltac:(intros Heq; cbn [length] in Heq; discriminate).

Example sound_EqFail :
  denE nil (Unify (Ret VUnit) (Ret (VInt 3))) (S (S 1))
    ≈ denE nil Fail (S (S 1)) :=
  RewSound_EqFail VUnit (VInt 3) nil 1 eq_refl.

Example sound_Add :
  denE nil (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VInt 42)) (S (S (S (S (S 2))))) :=
  RewSound_Add 7 35 nil 2.

Example sound_Gt1 :
  denE nil (prim_app PGt [Ret (VInt 5); Ret (VInt 2)]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VInt 5)) (S (S (S (S (S 2))))) :=
  RewSound_Gt1 5 2 nil 2 eq_refl.

Example sound_Gt2 :
  denE nil (prim_app PGt [Ret (VInt 2); Ret (VInt 5)]) (S (S (S (S (S 2)))))
    ≈ denE nil Fail (S (S (S (S (S 2))))) :=
  RewSound_Gt2 2 5 nil 2 eq_refl.

Example sound_IsInt1 :
  denE nil (prim_app PIsInt [Ret (VInt 5)]) (S (S (S (S 1))))
    ≈ denE nil (Ret (VInt 5)) (S (S (S (S 1)))) :=
  RewSound_IsInt1 5 nil 1.

Example sound_IsInt2 :
  denE nil (prim_app PIsInt [Ret VTrue]) (S (S (S (S 1))))
    ≈ denE nil Fail (S (S (S (S 1)))) :=
  RewSound_IsInt2 VTrue nil 1 eq_refl.

Example sound_Cons :
  denE nil (prim_app PCons [Ret VTrue; Ret (VTup [VUnit])]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VTup [VTrue; VUnit])) (S (S (S (S (S 2))))) :=
  RewSound_Cons VTrue [VUnit] nil 2.

Example sound_DotDot :
  denE nil (prim_app PDotDot [Ret (VInt 1); Ret (VInt 3)]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VTup (map VInt (seq_z 1 3)))) (S (S (S (S (S 2))))) :=
  RewSound_DotDot 1 3 nil 2.

(* PrimSchema rows, at the two arities the kernel prim_total table uses.  The
   hypothesis is the closed instance (Denotation.v convention G1); `eq_refl`
   checks it because every value here is already a literal. *)
Example t1_prim1_isint :
  denE nil (prim_app PIsInt [Ret (VInt 5)]) (S (S (S (S 1))))
    ≈ denE nil (Ret (VInt 5)) (S (S (S (S 1)))) :=
  @RewSound_Prim1 PIsInt (VInt 5) (VInt 5) nil 1 eq_refl.

Example t1_prim2_add :
  denE nil (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VInt 42)) (S (S (S (S (S 2))))) :=
  @RewSound_Prim2 PAdd (VInt 7) (VInt 35) (VInt 42) nil 2 eq_refl.

Example t1_prim2_dotdot :
  denE nil (prim_app PDotDot [Ret (VInt 1); Ret (VInt 3)]) (S (S (S (S (S 2)))))
    ≈ denE nil (Ret (VTup (map VInt (seq_z 1 3)))) (S (S (S (S (S 2))))) :=
  @RewSound_Prim2 PDotDot (VInt 1) (VInt 3) (VTup (map VInt (seq_z 1 3))) nil 2 eq_refl.

Example t1_primfail1_isint :
  denE nil (prim_app PIsInt [Ret VTrue]) (S (S (S (S 1))))
    ≈ denE nil Fail (S (S (S (S 1)))) :=
  @RewSound_PrimFail1 PIsInt VTrue nil 1 eq_refl.

Example t1_primfail2_gt :
  denE nil (prim_app PGt [Ret (VInt 2); Ret (VInt 5)]) (S (S (S (S (S 2)))))
    ≈ denE nil Fail (S (S (S (S (S 2))))) :=
  @RewSound_PrimFail2 PGt (VInt 2) (VInt 5) nil 2 eq_refl.

Example sound_HpAlpha :
  denE nil (Block [(TAny, Some VUnit)] Fail) 4 ≈ denE nil (Block [(TAny, Some VUnit)] Fail) 4 :=
  RewSound_HpAlpha [(TAny, Some VUnit)] Fail nil 4.

Example sound_LamAlpha :
  denE nil (Ret (VLam TAny (Glob xH))) 4 ≈ denE nil (Ret (VLam TAny (Glob xH))) 4 :=
  RewSound_LamAlpha TAny (Glob xH) nil 4.

(* ---------- C. choice = br2 (candidate-set bridge, T2 seeds) ---------- *)

Example choice_denote :
  denE nil (Choice Fail (Unify (Ret VUnit) (Ret VUnit))) (S 3)
    ≈ br2 (denE nil Fail 3) (denE nil (Unify (Ret VUnit) (Ret VUnit)) 3) :=
  Denote_Choice Fail (Unify (Ret VUnit) (Ret VUnit)) nil 3.

Example choice_comm : forall (t u : ctree void1 B2 SResult), br2 t u ≈ br2 u t :=
  Br2_Commut_W.

Example choice_assoc : forall (t u v : ctree void1 B2 SResult),
  br2 (br2 t u) v ≈ br2 t (br2 u v) := Br2_Assoc_W.

Example choice_idem : forall (t : ctree void1 B2 SResult), br2 t t ≈ t :=
  Br2_Idem_W.

Example choice_stuck_unit : forall (t : ctree void1 B2 SResult), br2 Stuck t ≈ t :=
  Br2_StuckL_W.

(* ---------- rw_step context-closure witnesses ---------- *)

Example rw_here_demo : rewrites (Seq (Ret VUnit) Fail) Fail :=
  @rw_here (Seq (Ret VUnit) Fail) Fail (@RewSeq VUnit Fail).

Example rw_ctx_demo :
  rewrites (Seq (Seq (Ret VUnit) Fail) Fail) (Seq Fail Fail) :=
  @rw_ctx (HC_SeqR HC_Hole Fail) (Seq (Ret VUnit) Fail) Fail rw_here_demo.

Example rw_blk_demo :
  rewrites (Block [(TAny, Some VUnit)] (Seq (Ret VTrue) Fail))
           (Block [(TAny, Some VUnit)] Fail) :=
  @rw_blk [(TAny, Some VUnit)] (Seq (Ret VTrue) Fail) Fail
    (@rw_here (Seq (Ret VTrue) Fail) Fail (@RewSeq VTrue Fail)).

(* ---------- D. Eval head table probes (evaluation strategy) ---------- *)

Example head_seq   : head_redex (Seq (Ret VUnit) Fail) = Some (R_Seq, Fail).
Proof. reflexivity. Qed.
Example head_norm5 : head_redex (Seq (Seq Fail Fail) Fail) =
  Some (R_Norm5, Seq Fail (Seq Fail Fail)).
Proof. reflexivity. Qed.
Example head_eqk2  : head_redex (Unify (Ret (VInt 1)) (Ret (VInt 2))) = Some (R_EqK2, Fail).
Proof. reflexivity. Qed.
Example head_eqtup1 : head_redex (Unify (Ret (VTup [VUnit])) (Ret (VTup [VUnit]))) =
  Some (R_EqTup1, Seq (Unify (Ret VUnit) (Ret VUnit)) (Ret (VTup [VUnit]))).
Proof. reflexivity. Qed.
Example head_add   : head_redex (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) =
  Some (R_Prim, Ret (VInt 42)).
Proof. reflexivity. Qed.
Example head_isint_fail : head_redex (prim_app PIsInt [Ret VTrue]) = Some (R_PrimFail, Fail).
Proof. reflexivity. Qed.
Example head_betat0 : head_redex (App (Ret (VTup nil)) Fail) = Some (R_BetaT0, Fail).
Proof. reflexivity. Qed.

(* Fig. 9 note (lines 441-445): lambda=lambda and var=var have no rule: *)
Example head_stuck_lam_lam :
  head_redex (Unify (Ret (VLam TAny (Glob xH))) (Ret (VLam TAny (Glob xH)))) = None.
Proof. reflexivity. Qed.
Example head_stuck_var_var :
  head_redex (Unify (Ret (VVar 3)) (Ret (VVar 3))) = None.
Proof. reflexivity. Qed.
Example head_stuck_delay_delay :
  head_redex (Unify (Ret (VDelay Fail)) (Ret (VDelay Fail))) = None.
Proof. reflexivity. Qed.
(* VUnit vs VInt is a *literal pair* (both sides take EqK2 in the head table);
   EqFail is what fires when a literal meets a non-literal root: *)
Example head_eqfail_unit_lam :
  head_redex (Unify (Ret VUnit) (Ret (VLam TAny (Glob xH)))) = Some (R_EqFail, Fail).
Proof. reflexivity. Qed.

Example norm_add : norm 10 (prim_app PAdd [Ret (VInt 7); Ret (VInt 35)]) = Ret (VInt 42).
Proof. reflexivity. Qed.
Example norm_seq_pair : norm 10 (Seq (Seq (Ret VUnit) (Ret VTrue)) Fail) = Fail.
Proof. reflexivity. Qed.
Example norm_beta_seq :
  norm 10 (App (Ret (VLam TAny (Glob xH))) (Ret VUnit))
    = Block [(TAny, Some VUnit)] (Glob xH).
Proof. reflexivity. Qed.

(* ---------- D2. Fig. 8 slot completion at a Block root (Subst / PromoteL / R)
   Every lhs/rhs pair below is the SAME pair section A proves as a constructor
   instance, so the probe reads: the head table's chosen rewrite is that
   constructor's rewrite - the walk through the body is the constructor's `S`/`C`
   context, not a private variant of it.  `..._is_ctor` witnesses `rewrites`
   (= rw_step, Rewriting.v) for the same pair. *)

Example head_subst_probe :
  head_redex (Block [(TAny, Some VUnit)] (Ret (VVar 0))) =
    Some (R_Subst, Block [(TAny, Some VUnit)] (Ret VUnit)).
Proof. reflexivity. Qed.

Example head_subst_is_ctor :
  rewrites (Block [(TInt, Some (VInt 5))] (Ret (VVar 0)))
           (Block [(TInt, Some (VInt 5))] (Ret (VInt 5))) :=
  @rw_here (Block [(TInt, Some (VInt 5))] (Ret (VVar 0)))
           (Block [(TInt, Some (VInt 5))] (Ret (VInt 5)))
           (@RewSubst [(TInt, Some (VInt 5))] 0 (VInt 5) HS_Hole eq_refl).

Example head_subst_deep_probe :
  head_redex (Block [(TInt, Some (VInt 5))] (Seq (Ret (VVar 0)) (Ret (VInt 1)))) =
    Some (R_Subst,
          Block [(TInt, Some (VInt 5))] (Seq (Ret (VInt 5)) (Ret (VInt 1)))).
Proof. reflexivity. Qed.

(* the walk descended through `S ; e`, i.e. k = HS_SeqR HS_Hole (Ret 1): *)
Example head_subst_deep_is_ctor :
  rewrites (Block [(TInt, Some (VInt 5))] (Seq (Ret (VVar 0)) (Ret (VInt 1))))
           (Block [(TInt, Some (VInt 5))] (Seq (Ret (VInt 5)) (Ret (VInt 1)))) :=
  @rw_here (Block [(TInt, Some (VInt 5))] (Seq (Ret (VVar 0)) (Ret (VInt 1))))
           (Block [(TInt, Some (VInt 5))] (Seq (Ret (VInt 5)) (Ret (VInt 1))))
           (@RewSubst [(TInt, Some (VInt 5))] 0 (VInt 5)
                      (HS_SeqR HS_Hole (Ret (VInt 1))) eq_refl).

Example head_promote_l_probe :
  head_redex (Block [(TAny, @None Val)] (Unify (Ret (VVar 0)) (Ret VUnit))) =
    Some (R_PromoteL, Block [(TAny, Some VUnit)] (Ret VUnit)).
Proof. reflexivity. Qed.

Example head_promote_l_is_ctor :
  rewrites (Block [(TAny, @None Val)] (Unify (Ret (VVar 0)) (Ret VUnit)))
           (Block [(TAny, Some VUnit)] (Ret VUnit)) :=
  @rw_here (Block [(TAny, @None Val)] (Unify (Ret (VVar 0)) (Ret VUnit)))
           (Block [(TAny, Some VUnit)] (Ret VUnit))
           (@RewPromoteL [(TAny, @None Val)] 0 HC_Hole VUnit
             ltac:(cbv; reflexivity) ltac:(cbv; reflexivity)
             ltac:(cbv; reflexivity)).

(* the walk descended through `C ; e`, i.e. k = HC_SeqR HC_Hole (Glob xH): *)
Example head_promote_l_deep_probe :
  head_redex (Block [(TAny, @None Val)]
               (Seq (Unify (Ret (VVar 0)) (Ret VUnit)) (Glob xH))) =
    Some (R_PromoteL, Block [(TAny, Some VUnit)] (Seq (Ret VUnit) (Glob xH))).
Proof. reflexivity. Qed.

Example head_promote_l_deep_is_ctor :
  rewrites (Block [(TAny, @None Val)]
             (Seq (Unify (Ret (VVar 0)) (Ret VUnit)) (Glob xH)))
           (Block [(TAny, Some VUnit)] (Seq (Ret VUnit) (Glob xH))) :=
  @rw_here (Block [(TAny, @None Val)]
             (Seq (Unify (Ret (VVar 0)) (Ret VUnit)) (Glob xH)))
           (Block [(TAny, Some VUnit)] (Seq (Ret VUnit) (Glob xH)))
           (@RewPromoteL [(TAny, @None Val)] 0 (HC_SeqR HC_Hole (Glob xH)) VUnit
             ltac:(cbv; reflexivity) ltac:(cbv; reflexivity)
             ltac:(cbv; reflexivity)).

Example head_promote_r_probe :
  head_redex (Block [(TAny, @None Val)] (Unify (Ret VUnit) (Ret (VVar 0)))) =
    Some (R_PromoteR, Block [(TAny, Some VUnit)] (Ret VUnit)).
Proof. reflexivity. Qed.

Example head_promote_r_is_ctor :
  rewrites (Block [(TAny, @None Val)] (Unify (Ret VUnit) (Ret (VVar 0))))
           (Block [(TAny, Some VUnit)] (Ret VUnit)) :=
  @rw_here (Block [(TAny, @None Val)] (Unify (Ret VUnit) (Ret (VVar 0))))
           (Block [(TAny, Some VUnit)] (Ret VUnit))
           (@RewPromoteR [(TAny, @None Val)] 0 HC_Hole VUnit
             ltac:(cbv; reflexivity) ltac:(cbv; reflexivity)
             ltac:(cbv; reflexivity)).

(* Guards, each of which blocks the row (and the walk then descends instead):
     - promote needs `exists x{}`: a *valued* slot is not promotable, and the walk
       descends to the Subst redex inside the same unification (Fig. 8 line 412);
     - `promote_ok` (fvsol(v) # the block's own slots): `x = y` with both sides
       locally bound has no row, the case the paper rules a swap out for (425-428);
     - `promote_hp_ok` (the M0 identity restriction on hp[v/x]): slot 1's value
       mentions slot 0, so binding slot 0 to 7 would change an existing entry. *)
Example head_promote_blocked_by_valued_slot :
  head_redex (Block [(TInt, Some (VInt 5))] (Unify (Ret (VVar 0)) (Ret (VInt 7)))) =
    Some (R_Subst,
          Block [(TInt, Some (VInt 5))] (Unify (Ret (VInt 5)) (Ret (VInt 7)))).
Proof. reflexivity. Qed.

Example head_promote_blocked_by_occurs :
  head_redex (Block [(TAny, @None Val); (TAny, @None Val)]
               (Unify (Ret (VVar 0)) (Ret (VVar 1)))) = None.
Proof. reflexivity. Qed.

Example head_promote_blocked_by_heap_refs :
  head_redex (Block [(TAny, @None Val); (TInt, Some (VVar 0))]
               (Unify (Ret (VVar 1)) (Ret (VInt 7)))) = None.
Proof. reflexivity. Qed.

(* A declared slot with nothing to bind is stuck, not failed: Subst needs `x v`. *)
Example norm_declared_slot_stuck :
  norm 10 (Block [(TAny, @None Val)] (Ret (VVar 0))) =
    Block [(TAny, @None Val)] (Ret (VVar 0)).
Proof. reflexivity. Qed.

Example norm_subst_then_eqk2 :
  norm 10 (Block [(TInt, Some (VInt 5))] (Unify (Ret (VVar 0)) (Ret (VInt 7)))) =
    Block [(TInt, Some (VInt 5))] Fail.
Proof. reflexivity. Qed.

(* Two slots: body index 1 is slot 0 (declared), index 0 is slot 1 (valued).  The
   promote fills slot 0; the Subst then reads slot 1 through its *new* body index. *)
Example norm_promote_then_subst_two_slots :
  norm 10 (Block [(TAny, @None Val); (TInt, Some (VInt 9))]
            (Seq (Unify (Ret (VVar 1)) (Ret (VInt 7))) (Ret (VVar 0)))) =
    Block [(TAny, Some (VInt 7)); (TInt, Some (VInt 9))] (Ret (VInt 9)).
Proof. reflexivity. Qed.

(* Adequacy corner the deferred rows used to sit in: beta now lands on a value under
   a complete heap instead of stopping at `x = v`.  What M0 can actually check here is
   the *evaluator's* shape, and that is what these two probes pin
   (docs/RULES-AUDIT.md sec. 3, class C1).

   The `denote`-level version of this claim is deliberately NOT asserted, because an
   earlier version of this file asserted it wrongly.  The probe was
   `denote e 24 = denote (norm 24 e) 24` for the term below, and three ways of proving
   it were measured on the pinned toolchain (rocq 9.1.1, this file's own dependencies):
     - `reflexivity`, fuel 24: 0.37 s, `Error: Unable to unify` the two `denote ... 24`
       terms - so it is not a convertibility fact either;
     - `vm_compute`, fuel 4: 3.3 s, `Attempt to save an incomplete proof` - the bytecode
       machine cannot decide it;
     - `vm_compute`, fuel 24: >300 s, pressed against a 1.2 GiB cgroup cap with 540,907
       `memory.high` throttle events and never finished.  Run unbounded, this single
       Example is what pushed the kernel compile to 54 GiB (measured: /usr/bin/time
       maxrss 56,588,736 kB) before the OOM killer terminated it and displaced the
       machine's other services.  See docs/DESIGN-NOTES.md sec. 4.1.
   The cause is the fuel bookkeeping, not the beta step: `denote` is fuel-indexed, so
   `denote e 24` still has to perform the evaluation that `norm 24 e` has already
   performed - the two sides sit at different depths.  Adequacy is not an `=` between two
   ctrees terms at equal fuel; it is `Wbisim (denote (norm k e) k') (denote e k)` with a
   fuel transfer (docs/PLAN.md sec. 3, T8), and for BetaL/BetaT/Subst/PromoteL/PromoteR
   that statement is exactly the C1-deferred obligation.  A failed computation here would
   have been a fake proof, so it stays a deferral - with its measurement attached. *)

Example norm_beta_is_value :
  norm 10 (App (Ret (VLam TAny (Ret (VVar 0)))) (Ret (VInt 7))) =
    Block [(TAny, Some (VInt 7))] (Ret (VInt 7)).
Proof. reflexivity. Qed.

Example norm_beta_body_constant :
  norm 10 (App (Ret (VLam TAny (Ret (VInt 3)))) (Ret (VInt 7))) =
    Block [(TAny, Some (VInt 7))] (Ret (VInt 3)).
Proof. reflexivity. Qed.

(* ---------- D3. Fig. 13 iter rows at an Iter root (T8 step 1, 2026-12-17;
   probe docs/probes/p535/ measured every form below against the same machinery)
   The pins record the matcher's measured behavior: ctor-order decomposition
   search, guard refusal (HC_AppR), guard *search* (a failing SeqL cut moves to
   the next ctor-order cut), IterFail-before-IterChoice on an ambiguous body,
   no re-fire into the juxtaposed `block{b}` candidates (the loop's candidate
   re-entry is the denotation's reading, not a row sequence), and the
   comb-routed direct-fill rows.  Selected is not proved: these are head-table
   selection pins; the rows' RewSound_* lemmas stay deferred (RULES-AUDIT sec. 1). *)

(* IterFail: direct hole, and through a SeqR peel *)
Example iter_fail_direct :
  head_redex (Iter IAll (Block nil Fail) (Ret (VInt 1))) = Some (R_IterFail, Ret (VInt 1)).
Proof. reflexivity. Qed.
Example iter_fail_seqr_peel :
  head_redex (Iter IAll (Block nil (Seq Fail (Ret (VInt 7)))) (Ret (VInt 1))) =
    Some (R_IterFail, Ret (VInt 1)).
Proof. reflexivity. Qed.

(* IterChoice at the direct hole: one firing juxtaposes the two candidate iters
   (the p534 printed form), and the candidates do NOT re-fire at fuel 2 - the
   inner body is a `block{b}`, which the CtxC walk does not enter (probe c3f2) *)
Example iter_choice_hole_one_step :
  norm 1 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    Choice (Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)))
           (Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7))).
Proof. reflexivity. Qed.
Example iter_choice_no_refire_fuel2 :
  norm 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    Choice (Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)))
           (Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7))).
Proof. reflexivity. Qed.

(* The SeqR-leg instance whose juxtaposed soundness the probe docs/probes/p534/
   proved (k = HC_SeqR _ Fail, slots = nil, Abort-stated as a probe; landed as
   `RewSound_IterChoice` only at the HC_Hole instance, Denotation.v): the same
   shape the kernel selects *)
Example iter_choice_seqr_leg :
  norm 1 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) (Ret (VInt 7))))
                (Glob xH)) =
    Choice (Iter IAll (Block nil (Seq (Block nil (Ret (VInt 3))) (Ret (VInt 7)))) (Glob xH))
           (Iter IAll (Block nil (Seq (Block nil (Ret (VInt 1))) (Ret (VInt 7)))) (Glob xH)).
Proof. reflexivity. Qed.

(* Guard refusal (HC_AppR fails leftChoiceFreeC) and the guard-search fallthrough
   to the SeqR cut (SeqL fails, SeqR passes; Syntax.v HC_SeqL gates on the
   choice-freeness of the *sibling*, which here is a Choice) *)
Example iter_choice_appr_guard_refused :
  head_redex (Iter IAll (Block nil (App (Choice (Ret (VInt 3)) (Ret (VInt 1)))
                                        (Ret (VInt 2)))) (Ret (VInt 7))) = None.
Proof. reflexivity. Qed.
Example iter_choice_guard_search_seqr :
  head_redex (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                        (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7))) =
    Some (R_IterChoice,
          Choice (Iter IAll (Block nil (Seq (Block nil (Ret (VInt 1)))
                                            (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7)))
                 (Iter IAll (Block nil (Seq (Block nil (Ret (VInt 2)))
                                            (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7)))).
Proof. reflexivity. Qed.

(* Ambiguity: `Seq (Choice ... ) Fail` admits both readings; ctor order (Eval.v
   matcher section) picks IterFail.  Output-neutral at ≈: the choice candidates
   both fail through the bind and collapse by Br2_Idem_W (Denotation.v). *)
Example iter_fail_wins_ctor_order :
  head_redex (Iter IAll (Block nil (Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) Fail))
                        (Ret (VInt 7))) = Some (R_IterFail, Ret (VInt 7)).
Proof. reflexivity. Qed.

(* Direct-fill rows: IterIf is comb-pinned (a bare-ret body stays stuck - corpus
   `iter_if_value_operand_is_stuck`); IAll treats a delay body as a value (c11);
   the IterFor row declares its fresh None slot (c10, corpus `iter_ifor_fires`);
   the IFor comb reaches IterChoice through the same guard-checked row (c12). *)
Example iter_if_delay_shape :
  norm 1 (Iter IIf (Block nil (Ret (VDelay (Ret (VInt 3))))) (Ret (VInt 0))) =
    Block nil (Block nil (Ret (VInt 3))).
Proof. reflexivity. Qed.
Example iter_all_delay_body_is_a_value :
  head_redex (Iter IAll (Block nil (Ret (VDelay (Ret (VInt 3))))) (Ret (VInt 1))) =
    Some (R_IterAll,
          prim_app PCons [Block nil (Ret (VDelay (Ret (VInt 3)))); Ret (VInt 1)]).
Proof. reflexivity. Qed.
Example iter_all_open_cons :
  norm 1 (Iter IAll (Block nil (Ret (VInt 7))) (Glob xH)) =
    prim_app PCons [Block nil (Ret (VInt 7)); Glob xH].
Proof. reflexivity. Qed.
Example iter_for_fresh_slot :
  norm 1 (Iter IFor (Block nil (Ret (VInt 7))) (Glob xH)) =
    Block [(TAny, @None Val)]
      (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt 7))]; Glob xH]).
Proof. reflexivity. Qed.
Example iter_choice_fires_for_ifor_comb :
  head_redex (Iter IFor (Block nil (Choice (Ret (VInt 1)) (Ret (VInt 2)))) (Ret (VInt 7))) =
    Some (R_IterChoice,
          Choice (Iter IFor (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7)))
                 (Iter IFor (Block nil (Block nil (Ret (VInt 2)))) (Ret (VInt 7)))).
Proof. reflexivity. Qed.

(* The decomposition inventory itself (probe c13): ctor order puts the SeqL peel
   (focus Fail) before the SeqR peel (focus the Choice), and `Block` is not a
   leg (the block-wrapped candidates above are inert). *)
Example iter_decomp_ctor_order :
  decompCs (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2))) Fail) =
    [(HC_SeqL (Choice (Ret (VInt 1)) (Ret (VInt 2))) HC_Hole, Fail);
     (HC_SeqR HC_Hole Fail, Choice (Ret (VInt 1)) (Ret (VInt 2)))].
Proof. reflexivity. Qed.

(* ---------- iter-row soundness witnesses (probe docs/probes/p536/, 2026-12-18,
   PLAN decision 27) ----------
   The firings the RewSound_IterFail instance family discharges in coq/Denotation.v:
   the direct hole (`iter_fail_direct`) and the HC_SeqR peel (`iter_fail_seqr_peel`)
   are pinned above and land on the continuation; the HC_EqL peel with a valued
   sibling joins them here.  Each lands on the continuation - which is what the
   lemmas measure the denotation doing at the same instances (fuel pairs S^4/S^3
   for the peels). *)
Example iter_fail_eql_valued_sibling :
  head_redex (Iter IFor (Block nil (Unify (Ret (VInt 7)) Fail)) (Ret (VInt 9))) =
    Some (R_IterFail, Ret (VInt 9)).
Proof. reflexivity. Qed.

(* Measured NOT-sound firing family, pinned as a WALL witness (probe heads
   E1-E3): at an open-`None`-slot sibling the body's denotation is SStuck, not
   SFail - yet the HC_EqL leg is the ONLY decomposition and the matcher fires,
   landing on the continuation.  Ruled in PLAN decision 27: the firing stays
   legal (candidate legality is pattern-matching; a semantic guard would make
   the evaluator decide non-termination); what narrows is the row's soundness
   vocabulary - `RewSound_IterFail_Eq` states the valued-sibling instance. *)
Example iter_fail_stuck_sibling_wall :
  head_redex (Iter IAll
                (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail))
                (Ret (VInt 2))) =
    Some (R_IterFail, Ret (VInt 2)).
Proof. reflexivity. Qed.

(* IterFor fires at a VLam body too (probe E4/E5: lhs = cons of the applied
   body, contractum = the decision-3 stuck `exists x{}` block - a value/stuck
   divergence).  The discharged vocabulary is the literal-body instance
   (`RewSound_IterFor`, vacuous stuck/stuck); the x slot gets its meaning in
   the lowering, not here. *)
Example iter_for_lam_body_wall :
  head_redex (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))) =
    Some (R_IterFor,
          Block [(TAny, @None Val)]
            (prim_app PCons2 [TupE [Ret (VVar 0);
                    Block nil (Ret (VLam TAny (Ret (VInt 3))))]; Ret (VTup nil)])).
Proof. reflexivity. Qed.

(* ---------- candidate bag of a normal form (choice = br2, no splitting under a
   bind: docs/RULES-AUDIT.md sec. 3.4) ----------
   Notation trap (measured): with `CTreeNotations` imported, the one-element list
   `[ x ]` does NOT elaborate as a list - `[Block ...]` reads as a ctrees visible and
   Coq answers `The term ... has type "Expr" while it is expected to have type
   "car (tst ?n)"`.  Two-element bags `[a; b]` are fine, so this bites only on a
   singleton bag.  One-element bags are therefore written `x :: @nil Expr` here.
   (The generated corpus corner does not need this: corpus.py's header imports
   `ListNotations` and no ctrees notations.) *)

Example cand_bag_choice :
  cand_bag (Choice (Ret (VInt 42)) (Ret (VInt 1))) = [Ret (VInt 42); Ret (VInt 1)].
Proof. reflexivity. Qed.

Example cand_bag_through_valued_block :
  cand_bag (Block [(TAny, Some (VInt 7))] (Choice (Ret (VInt 3)) (Ret (VInt 1)))) =
    [Block [(TAny, Some (VInt 7))] (Ret (VInt 3));
     Block [(TAny, Some (VInt 7))] (Ret (VInt 1))].
Proof. reflexivity. Qed.

Example cand_bag_declared_block_is_a_leaf :
  cand_bag (Block [(TAny, @None Val)] (Choice (Ret (VInt 3)) (Ret (VInt 1)))) =
    Block [(TAny, @None Val)] (Choice (Ret (VInt 3)) (Ret (VInt 1))) :: @nil Expr.
Proof. reflexivity. Qed.

Example cand_bag_choice_under_seq_is_a_leaf :
  cand_bag (Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) (Ret (VInt 7))) =
    Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) (Ret (VInt 7)) :: @nil Expr.
Proof. reflexivity. Qed.

Example cand_bag_beta_candidate :
  cand_bag (norm 10 (Choice (App (Ret (VLam TAny (Ret (VInt 3)))) (Ret (VInt 7)))
                              (Ret (VInt 1)))) =
    [Block [(TAny, Some (VInt 7))] (Ret (VInt 3)); Ret (VInt 1)].
Proof. reflexivity. Qed.

(* ---------- E. Binder-walker cutoff pins (issue #3 fix, 2026-12-16; probe
   docs/probes/p533/).  The convention is documented in three places that now
   agree in CODE (Syntax.v's header rule; Semantics.v's closure-conversion
   header; Checks.v's `allSlotsV`): a block walked at entry cutoff d0 has slot
   i at cutoff d0+i - the walker counter IS the absolute cutoff.  The M0-era
   `liftE`/`shrinkE` (Syntax.v), `closeE` (Semantics.v) and `subE`
   (Rewriting.v - the fourth site, found by auditing every seeded walker, not
   from the issue report) callbacks added the outer `d` again, computing
   2*d+i.  p533 measured the consequence end-to-end: a CLOSED program whose
   denotation was a DANGLING variable.  These Examples are the counterparty
   pins the fix must satisfy; the `closeE` and `liftE` ones were recorded
   measured-FAILING in docs/probes/p533/p533_expected.v (whose `closeV` pin
   needed a correction at fix time - see the dated amendment in that file).
   The d=0 control is why the landed corpus never exposed the defect: at d=0
   the residue is CORRECTLY open.

   Notation trap this family discovered (measured 2026-12-16): with
   `Local Open Scope ctree_scope` active, the ctrees `Eq` import transitively
   exports RelationAlgebra's KAT bracket `Notation "[ p ]" := (inj p)`
   (kat.v:26; the `car (tst ?n)` of the parse error is its carrier binding,
   lattice.v:43).  A bare `[ ... ]` at a transparent-Definition argument
   (`closeE`, `closeV`) then does NOT resolve as a list: notation
   interpretation never unfolds `env` to see `list Val`.  Constructor
   positions (`TupE`, `Block`) are transparently typed and resolve
   correctly - which is why no landed pin was affected.  The env literals
   below are scope-pinned `%list`. *)

Definition captured_slot : Expr :=
  Block [(TAny, Some (VVar 1))] (Ret (VVar 0)).

Example walker_closeE_slot_at_absolute_cutoff :
  closeE 1 [VInt 7]%list captured_slot
  = Block [(TAny, Some (VInt 7))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

Example walker_closeE_d0_residue_correct :
  closeE 0 [VInt 7]%list captured_slot = captured_slot.
Proof. reflexivity. Qed.

Example walker_liftE_slot_at_absolute_cutoff :
  liftE 1 1 captured_slot
  = Block [(TAny, Some (VVar 2))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

Example walker_shrinkE_slot_at_absolute_cutoff :
  shrinkE 1 (Block [(TAny, Some (VVar 2))] (Ret (VVar 0)))
  = Block [(TAny, Some (VVar 1))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

Example walker_subE_slot_at_absolute_cutoff :
  subE 1 1 captured_slot = Block [(TAny, Some (VVar 0))] (Ret (VVar 0)).
Proof. reflexivity. Qed.

(* The single-binder capture shape: a slot initializer referring one layer
   ABOVE the block's own lambda closes through rho.  (The p533_expected.v
   draft pinned this two-lambdas deep instead - there the slot reference is a
   legitimate LOCAL binder and staying open is correct; the amendment in that
   file records the correction.) *)
Example closeV_capture_one_binder_up :
  closeV 0 [VInt 7]%list
    (VLam TAny (Block [(TAny, Some (VVar 1))] (Ret (VVar 0))))
  = VLam TAny (Block [(TAny, Some (VInt 7))] (Ret (VVar 0))).
Proof. reflexivity. Qed.

(* End-to-end (p533's `capture_program`): two applications, the block slot
   capturing the OUTER argument.  At the pre-fix pin the closed program
   evaluated to a dangling `VVar 1` (docs/probes/p533/p533.v) and its PAdd
   wrapper to `SStuck` (docs/probes/p533/p533_denE.v).  Measured now: the
   value 7, and 7 + 8. *)
Definition capture_program : Expr :=
  App (App (Ret (VLam TAny (Ret (VLam TAny captured_slot)))) (Ret (VInt 7)))
      (Ret (VInt 8)).

Definition capture_add : Expr :=
  App (Ret (VPrim PAdd)) (TupE [capture_program; Ret (VInt 8)]).

Example denE_capture_program_closed :
  match observe (denE nil capture_program 12%nat) with
  | @RetF _ _ _ _ r => r
  | _ => SFail
  end = SOk (VInt 7).
Proof. reflexivity. Qed.

Example denE_capture_add_evaluates :
  match observe (denE nil capture_add 12%nat) with
  | @RetF _ _ _ _ r => r
  | _ => SFail
  end = SOk (VInt 15).
Proof. reflexivity. Qed.

(* ---------- family E: the T8 step 2 work-queue scheduler (Eval.v
   eval_run; probe docs/probes/p537/, 2026-12-18, PLAN decision 28) ----------
   Candidate sets run as queue data: a fired Choice contractum joins the queue
   as two lanes (candidate growth), every tick maps over every lane (a stuck
   lane is KEPT while live lanes advance - the fairness witness), a closed lane
   contributes its cand_bag leaves (the heap-carrying valued-slot candidates),
   and the decision-27 WALL instances are RETAINED: the stuck-sibling IterFail
   firing lands on its continuation candidate, the IterFor VLam firing keeps
   its stuck `exists x{}` contractum - the queue follows the row, as ruled.
   Agreement pins: on every measured indeterminate shape and on the head-stuck
   corpus shapes (e_oo_blocks_fwd, the `iter_ifor_fires` term) the queue output
   equals the pinned `cand_bag (norm fuel e)` bag exactly.  The determinate
   divergence is pinned too: eval_run collapses the oo-spine to its value
   (head-after-fire) where oo_left_assoc_norm keeps the `Seq` spine - the
   collapsed candidate is the T4_sem single-candidate shape.  Singleton bags
   here follow this file's notation trap: `x :: @nil Expr`. *)

Definition e_oo_left : Expr :=
  Seq (Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
           (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])))
      (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])).

Definition e_oo_blocks_fwd : Expr :=
  Seq (Block [(TInt, Some (VInt 5))]
           (App (Ret (VPrim PAdd)) (TupE [Ret (VVar 0); Ret (VInt 1)])))
      (Block [(TInt, Some (VInt 7)); (TInt, Some (VInt 9))] (Ret (VVar 0))).

Example queue_fuel0_closes_with_bag :
  eval_run 0 (Choice (Ret (VInt 42)) (Ret (VInt 1))) = [Ret (VInt 42); Ret (VInt 1)].
Proof. vm_compute. reflexivity. Qed.

Example queue_choice_fork_two_lanes :
  eval_run 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    [Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7));
     Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7))].
Proof. vm_compute. reflexivity. Qed.

Example queue_fork_agrees_with_bag :
  eval_run 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    cand_bag (norm 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)))).
Proof. vm_compute. reflexivity. Qed.

Example queue_fairness_keeps_stuck_lane :
  eval_run 4 (Choice (Glob xH)
                     (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) =
    [Glob xH; Ret (VInt 5)].
Proof. vm_compute. reflexivity. Qed.

Example queue_nested_fork_matrix :
  eval_run 4 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                        (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7))) =
    [Iter IAll (Block nil (Seq (Block nil (Ret (VInt 1))) (Block nil (Ret (VInt 3))))) (Ret (VInt 7));
     Iter IAll (Block nil (Seq (Block nil (Ret (VInt 1))) (Block nil (Ret (VInt 1))))) (Ret (VInt 7));
     Iter IAll (Block nil (Seq (Block nil (Ret (VInt 2))) (Block nil (Ret (VInt 3))))) (Ret (VInt 7));
     Iter IAll (Block nil (Seq (Block nil (Ret (VInt 2))) (Block nil (Ret (VInt 1))))) (Ret (VInt 7))].
Proof. vm_compute. reflexivity. Qed.

Example queue_nested_agrees_with_bag :
  eval_run 4 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                        (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7))) =
    cand_bag (norm 4 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                                 (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7)))).
Proof. vm_compute. reflexivity. Qed.

Example queue_valued_block_carries_heap :
  eval_run 4 (Block [(TAny, Some (VInt 7))] (Choice (Ret (VInt 3)) (Ret (VInt 1)))) =
    [Block [(TAny, Some (VInt 7))] (Ret (VInt 3));
     Block [(TAny, Some (VInt 7))] (Ret (VInt 1))].
Proof. vm_compute. reflexivity. Qed.

Example queue_wall_stuck_sibling_lands_on_cont :
  eval_run 3 (Iter IAll
                (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail))
                (Ret (VInt 2))) =
    Ret (VInt 2) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example queue_wall_for_lam_contractum_kept :
  eval_run 3 (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))) =
    Block [(TAny, @None Val)]
      (App (Ret (VPrim PCons2))
         (TupE [TupE [Ret (VVar 0); Block nil (Ret (VLam TAny (Ret (VInt 3))))];
                 Ret (VTup nil)])) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

Example queue_blocks_fwd_agrees_with_pinned_bag :
  eval_run 24 e_oo_blocks_fwd = cand_bag (norm 24 e_oo_blocks_fwd).
Proof. vm_compute. reflexivity. Qed.

Example queue_ifor_fires_agrees_with_pinned_bag :
  eval_run 24 (Iter IFor (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2))) =
    cand_bag (norm 24 (Iter IFor (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2)))).
Proof. vm_compute. reflexivity. Qed.

(* The determinate-spine divergence, pinned on both readings: the queue
   collapses (head-after-fire) where oo_left_assoc_norm keeps the Seq spine. *)
Example queue_oo_left_collapses_to_value :
  eval_run 24 e_oo_left = Ret (VInt 8) :: @nil Expr.
Proof. vm_compute. reflexivity. Qed.

(* ---------- axiom audit (build-time evidence) ---------- *)

Print Assumptions RewSound_Seq.
Print Assumptions RewSound_EqK1.
Print Assumptions RewSound_EqK2.
Print Assumptions RewSound_EqTup2.
Print Assumptions RewSound_EqFail.
Print Assumptions RewSound_Add.
Print Assumptions RewSound_Gt1.
Print Assumptions RewSound_Gt2.
Print Assumptions RewSound_IsInt1.
Print Assumptions RewSound_IsInt2.
Print Assumptions RewSound_Cons.
Print Assumptions RewSound_DotDot.
Print Assumptions RewSound_BetaT0.
Print Assumptions RewSound_HpAlpha.
Print Assumptions RewSound_LamAlpha.
Print Assumptions Br2_Commut_W.
Print Assumptions Bind_Br2_Dist_E.
Print Assumptions Bind_Br2_Dist_W.
Print Assumptions RewSound_IterChoice.
Print Assumptions RewSound_Prim1.
Print Assumptions RewSound_Prim2.
Print Assumptions RewSound_PrimFail1.
Print Assumptions RewSound_PrimFail2.
Print Assumptions Denote_Choice.
Print Assumptions Br2_Idem_W.
Print Assumptions Br2_Assoc_W.
Print Assumptions Br2_StuckL_W.
Print Assumptions sched_is_leaf.
Print Assumptions eval_run_is_leaf.

(* family E continued (T8 step 3, 2026-12-18): the eval_run -> candidate-tree
   bridges (Denotation.v cand_tree section) close on the same single axiom as
   every other ≈ row - the ctrees coinduction/Program layer's Eqdep transport,
   cf. the Denotation.v header. *)
Print Assumptions Bridge_Choice2.
Print Assumptions Bridge_Fair6.
Print Assumptions Bridge_App5.
Print Assumptions Bridge_Seq6.

(* T8 step 3 close (2026-12-19, probe docs/probes/p539/, PLAN decision 30):
   the spine bridge and its chain components print the same single axiom. *)
Print Assumptions Denote_Prim2_E.
Print Assumptions Denote_Seq_E.
Print Assumptions Bridge_Spine7.

(* Increment 8 (2026-12-19, probe docs/probes/p541/, PLAN decision 31): rows
   re-proved as chains print the same single axiom. *)
Print Assumptions RewSound_IterAll_Glob.
Print Assumptions RewSound_IterIf.
Print Assumptions RewSound_DotDot.
Print Assumptions RewSound_Cons.
Print Assumptions Denote_Prim1_E.
Print Assumptions Bridge_IterHC.
Print Assumptions Bridge_IterLoop.

(* Increment 10 (2026-12-20, probe docs/probes/p543/, PLAN decision 33): the
   fragment adequacy - queue side (Eval.v) and spine side (Denotation.v) -
   prints the same single axiom. *)
Print Assumptions eval_run_frag.
Print Assumptions CSP_Adequacy.
Print Assumptions Bridge_LeftNest2.

(* Increment 11 (2026-12-20, probe docs/probes/p544/, PLAN decision 34): the
   general binary-Choice adequacy over all of frag - the sbisim-level theorem
   and its wbisim lift print the same single axiom. *)
Print Assumptions frag_adequacy_S.
Print Assumptions frag_adequacy.

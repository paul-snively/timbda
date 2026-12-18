(* p536 measurement 1: the four unproven iter rows' soundness at their FIRING
   instances (the instances the Eval.v matcher actually selects, slots = nil).
   Batch measurement pattern: each candidate is attempted; the log shows
   CLOSED/WALL markers; every proof ends with `Abort.` and claims nothing.
   The CLOSED candidates are re-landed with Qed (file sound2.v). *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Ltac attempt :=
  first [ t1_norm; reflexivity; idtac "CLOSED"
        | idtac "WALL" ].

(* ---------- A. IterFail at the direct hole (comb-general), slots = nil ---------- *)

Example A1 : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S f) ≈ denE rho e f.
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

Example A2 : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S f)) ≈ denE rho e (S f).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

Example A3 : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S (S f))) ≈ denE rho e (S (S f)).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* the peel instance the kernel fires (KernelTest D3: body Seq Fail c2) *)
Example A4 : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S f))) ≈ denE rho e (S (S f)).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* the Eq-peel instance with a PINNED VALUED sibling *)
Example A5 : forall (ic : IterComb) (rho : env) (v : Val) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) (Ret (VInt 2))) (S (S (S (S f))))
    ≈ denE rho (Ret (VInt 2)) (S (S (S (S f)))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* ---------- B. IterAll direct fill (the m0 corpus instance shape) ---------- *)

Example B1 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S f))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

Example B2 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* the c11 shape: a delay body is a value for IAll *)
Example B3 : forall (rho : env) (e1 e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); e]) (S (S (S (S f)))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* ---------- C. IterIf direct fill ---------- *)

Example C1 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

Example C2 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE rho e1 (S f).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* ---------- D. IterFor direct fill at a NON-function body value ---------- *)

Example D1 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret v)]; e]))
        (S (S (S (S f)))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* a function body value: lhs applies, RHS stays stuck at its None slot *)
Example D2 : forall (rho : env) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) e) (S (S (S (S f))))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0);
                Block nil (Ret (VLam TAny (Ret (VInt 3))))]; e]))
        (S (S (S (S f)))).
Proof. intros. first [ t1_norm; reflexivity; idtac "CLOSED" | idtac "WALL" ]. Abort.

(* ---------- E. concrete firing measurements (no claims, just output) ---------- *)

Compute denE nil (Iter IAll (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9)))
                                                  Fail)) (Ret (VInt 2))) 6.
Compute denE nil (Ret (VInt 2)) 6.
Compute denE nil (Iter IAll (Block nil (Unify (Ret (VInt 7)) Fail)) (Ret (VInt 2))) 6.
Compute denE nil (Iter IAll (Block nil (Ret (VDelay (Ret (VInt 3))))) (Ret (VTup nil))) 6.
Compute denE nil (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))) 6.
Compute denE nil (Block [(TAny, @None Val)]
  (prim_app PCons2 [TupE [Ret (VVar 0);
          Block nil (Ret (VLam TAny (Ret (VInt 3))))]; Ret (VTup nil)])) 6.

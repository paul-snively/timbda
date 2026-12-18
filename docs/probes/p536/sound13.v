(* p536 measurement 11: the landing battery - candidate lemma statements at
   their firing instances. CLOSED/WALL markers; proofs Abort. *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Ltac peel :=
  intros; apply equ_wbisim_subrelation; kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

Ltac attempt2 := first [ peel; reflexivity; idtac "CLOSED" | idtac "WALL" ].

Ltac attempt_lit :=
  first [ intros; apply equ_wbisim_subrelation; kernel_cbn;
          rewrite closeV_lit by assumption;
          repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]);
          reflexivity; idtac "CLOSED" | idtac "WALL" ].

(* IterAll, literal-value continuation at predicted pairs *)
Example IArw34 : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S f)))).
Proof. attempt2. Abort.

Example IArw45 : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S (S f))))).
Proof. attempt2. Abort.

(* IterAll, Glob continuation (iter_all_open_cons shape) *)
Example IAglob34 : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S f)))).
Proof. attempt2. Abort.

(* IterAll, delay body + literal continuation (iter_all_delay_body shape) *)
Example IBrw34 : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S f)))).
Proof. attempt2. Abort.

(* IterIf at a literal-delay body (iter_if_delay_shape family) *)
Example IIlit33 : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof. attempt_lit. Abort.

Example IIlit44 : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S (S f)))).
Proof. attempt_lit. Abort.

(* IterFail direct hole, higher fuels *)
Example IFh43 : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof. attempt2. Abort.

Example IFh54 : forall (ic : IterComb) (rho : env) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil Fail) e) (S (S (S (S (S f))))) ≈ denE rho e (S (S (S (S f)))).
Proof. attempt2. Abort.

(* IterFail Seq-peel at the pinned shape (Seq (Choice..) Fail) - br2 sibling *)
Example IFc43 : forall (ic : IterComb) (rho : env) (v1 v2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq (Choice v1 v2) Fail)) e) (S (S (S (S f))))
    ≈ denE rho e (S (S (S f))).
Proof. attempt2. Abort.

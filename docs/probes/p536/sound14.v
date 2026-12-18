(* p536 measurement 12: fuel fixes for the IterAll family + IIlit trace. *)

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

Example IAglob45 : forall (rho : env) (v : Val) (g : ident) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Glob g)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Glob g]) (S (S (S (S (S f))))).
Proof. attempt2. Abort.

Example IBrw45 : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S (S (S f))))).
Proof. attempt2. Abort.

Example IIlit33 : forall (rho : env) (v : Val) (e2 : Expr) (f : nat),
  is_lit_val v = true ->
  denE rho (Iter IIf (Block nil (Ret (VDelay (Ret v)))) e2) (S (S (S f)))
    ≈ denE rho (Block nil (Block nil (Ret v))) (S (S (S f))).
Proof.
  intros rho v e2 f H.
  apply equ_wbisim_subrelation.
  kernel_cbn.
  idtac "IIlit AFTER CBN:".
  Show.
  Abort.

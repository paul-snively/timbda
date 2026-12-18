From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Example IA32b : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S f)).
Proof.
  intros. apply equ_wbisim_subrelation. kernel_cbn.
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
  first [ rewrite bind_bind | idtac "NO BIND_BIND SITE" ].
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
  idtac "STAGE2 (after full peel + bind_bind):".
  Show.
  Abort.

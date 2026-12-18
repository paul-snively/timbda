(* p536 measurement 8: (a) library monad-law inventory reachable at the goal
   relation, (b) the IA32 end-state structure after t1_norm peeling. *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Search bind_ret_r.
Search bind_assoc.
Search "_ >>= ".

Example IA32 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S f).
Proof.
  intros. apply equ_wbisim_subrelation.
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
  idtac "IA32 END:".
  Show.
  Abort.

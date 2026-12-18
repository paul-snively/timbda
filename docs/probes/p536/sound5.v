(* p536 measurement 4: fuel-variant sweep for the WALL candidates + an A4
   end-state trace. Markers CLOSED/WALL; all proofs Abort (no claims). *)

From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Denotation Timbda.Eval Timbda.RuleAst.

Ltac attempt :=
  first [ intros; t1_norm; reflexivity; idtac "CLOSED"
        | idtac "WALL" ].

(* A4 variants: body Seq Fail c2 *)
Example A4a : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S (S f)))) ≈ denE rho e (S (S (S f))).
Proof. attempt. Abort.

Example A4b : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S f))) ≈ denE rho e (S f).
Proof. attempt. Abort.

(* B variants: IterAll direct fill *)
Example B4 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S f)))).
Proof. attempt. Abort.

Example B5 : forall (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) e) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); e]) (S (S (S (S (S f))))).
Proof. attempt. Abort.

(* IterFor at a literal body value (the corpus instance) *)
Example D3 : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e]))
        (S (S (S (S (S f))))).
Proof. attempt. Abort.

(* IterIf at nil env *)
Example C3 : forall (e1 e2 : Expr) (f : nat),
  denE nil (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE nil (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

Example C4 : forall (rho : env) (e1 e2 : Expr) (f : nat),
  denE rho (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S (S f))))
    ≈ denE rho (Block nil (Block nil e1)) (S (S (S f))).
Proof. attempt. Abort.

(* A4 end-state trace: after the full t1_norm peel, what is left on each side? *)
Example A4t : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S f))) ≈ denE rho e (S (S f)).
Proof.
  intros. apply equ_wbisim_subrelation.
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
  idtac "A4t END STATE:". Show.
  Abort.

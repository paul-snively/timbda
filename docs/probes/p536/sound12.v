(* p536 measurement 10: firing-instance candidates.
   CLOSED/WALL markers; all proofs Abort.  closeE_nil admitted (measurement
   only; landing proves it by standard induction). *)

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

(* IterAll with a literal-value continuation (the kernelTest/corpus family) *)
Example IArw32 : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S f)))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S f)).
Proof. attempt2. Abort.

Example IArw43 : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S f))).
Proof. attempt2. Abort.

Example IArw22 : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S (S f)))).
Proof. attempt2. Abort.

(* delay body (c11 shape) with literal continuation *)
Example IBrw43 : forall (rho : env) (e1 : Expr) (w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret (VDelay e1))) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret (VDelay e1)); Ret w]) (S (S (S f))).
Proof. attempt2. Abort.

(* IterFail: Eq-peel instance (k = HC_EqL), general valued sibling, general e *)
Example IFe43 : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S (S f))))
    ≈ denE rho e (S (S (S f))).
Proof. attempt2. Abort.

Example IFe32 : forall (ic : IterComb) (rho : env) (v : Val) (e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Unify (Ret v) Fail)) e) (S (S (S f)))
    ≈ denE rho e (S (S f)).
Proof. attempt2. Abort.

(* IterFail: Seq-peel instance (k = HC_SeqL), general e *)
Example IFs43 : forall (ic : IterComb) (rho : env) (c2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (Seq Fail c2)) e) (S (S (S (S f))))
    ≈ denE rho e (S (S (S f))).
Proof. attempt2. Abort.

(* IterIf at rho = nil via the closeE-at-nil helper *)
Lemma closeE_nil : forall e : Expr, closeE 0 nil e = e.
Admitted.

(* IArw43 end state: where does the literal-continuation peeling differ? *)
Example IArw43t : forall (rho : env) (v w : Val) (f : nat),
  denE rho (Iter IAll (Block nil (Ret v)) (Ret w)) (S (S (S (S f))))
    ≈ denE rho (prim_app PCons [Block nil (Ret v); Ret w]) (S (S (S f))).
Proof.
  peel.
  idtac "IArw43 END:".
  Show.
  Abort.

Example II33 : forall (e1 e2 : Expr) (f : nat),
  denE nil (Iter IIf (Block nil (Ret (VDelay e1))) e2) (S (S (S f)))
    ≈ denE nil (Block nil (Block nil e1)) (S (S (S f))).
Proof.
  peel.
  first [ rewrite closeE_nil | idtac "(no closeE site)" ].
  first [ reflexivity; idtac "CLOSED" | idtac "WALL" ].
  Abort.

(* IterFor at a literal body value: both sides stuck at the exists-x slot *)
Example IFor31 : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e])) (S f).
Proof. attempt2. Abort.

Example IFor32 : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e])) (S (S f)).
Proof. attempt2. Abort.

Example IFor34 : forall (rho : env) (k : Z) (e : Expr) (f : nat),
  denE rho (Iter IFor (Block nil (Ret (VInt k))) e) (S (S (S f)))
    ≈ denE rho (Block [(TAny, @None Val)]
        (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VInt k))]; e])) (S (S (S (S f)))).
Proof. attempt2. Abort.

(* concrete heads: stuck-sibling firing + VLam-for divergence *)
Definition obs (x : ctree void1 B2 SResult) : option SResult :=
  match _observe x with RetF v => Some v | _ => None end.

Compute obs (denE nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail) 4).
Compute obs (denE nil (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail)) 4).
Compute obs (denE nil (Iter IAll (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail)) (Ret (VInt 2))) 4).
Compute obs (denE nil (Iter IAll (Block nil (Unify (Ret (VInt 7)) Fail)) (Ret (VInt 2))) 4).
Compute obs (denE nil (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))) 4).
Compute obs (denE nil (Block [(TAny, @None Val)]
  (prim_app PCons2 [TupE [Ret (VVar 0); Block nil (Ret (VLam TAny (Ret (VInt 3))))]; Ret (VTup nil)])) 4).

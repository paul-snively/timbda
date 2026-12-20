From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation Timbda.Eval.
Require Import Lia.

Inductive frag : Expr -> Prop :=
| FragRet  : forall (v : Val), frag (Ret v)
| FragGlob : forall (g : ident), frag (Glob g)
| FragFail : frag Fail
| FragChoice : forall (e1 e2 : Expr), frag e1 -> frag e2 -> frag (Choice e1 e2).

Definition is_atom (e : Expr) : bool :=
  match e with
  | Ret _ | Glob _ | Fail => true
  | _ => false
  end.

Fixpoint flatten (e : Expr) : list Expr :=
  match e with
  | Choice e1 e2 => flatten e1 ++ flatten e2
  | _ => e :: @nil Expr
  end.

Inductive cspine : Expr -> Prop :=
| CSPRet  : forall v, cspine (Ret v)
| CSPGlob : forall g, cspine (Glob g)
| CSPFail : cspine Fail
| CSPCons : forall a r, is_atom a = true -> cspine r -> cspine (Choice a r).

Lemma flatten_atom : forall e, is_atom e = true -> flatten e = e :: @nil Expr.
Proof.
  intros e He. destruct e; cbn in He; try discriminate He; cbn [flatten]; reflexivity.
Qed.

Lemma cspine_flatten_spec : forall e, cspine e ->
  exists c rest, flatten e = c :: rest.
Proof.
  intros e He. induction He as [ v | g | | a r Ha Hr IH ].
  - exists (Ret v), (@nil Expr). reflexivity.
  - exists (Glob g), (@nil Expr). reflexivity.
  - exists Fail, (@nil Expr). reflexivity.
  - destruct IH as [c [rest Hrest]].
    cbn [flatten]. rewrite (flatten_atom a Ha), Hrest. cbn [app].
    exists a, (c :: rest). reflexivity.
Qed.

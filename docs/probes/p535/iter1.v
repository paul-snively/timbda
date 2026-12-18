(* p535 draft: the CtxC matcher machinery + Fig 13 arms for coq/Eval.v's
   head table.  Measurement draft (not landed).  The installed Eval.v returns
   None for an Iter root (`| _ => None`), so wrapping head_redex here is
   EXACTLY the landing insertion ahead of that arm; norm2 mirrors norm. *)

From Stdlib Require Import ZArith Bool List.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.RuleAst Timbda.Eval.
Import ListNotations.

(* ---------- (1) CtxC decomposition search over an open body ----------
   fillC decompositions of e, ordered: direct (HC_Hole) first, then peels in
   CtxC ctor order (EqL, EqR, SeqL, SeqR, AppL, AppR), each ctor's quantified
   side read first.  Focus = any leaf reached through Seq/Unify/App legs; the
   ROW decides which foci it accepts (Fail / Choice).  `Block` is not a leg:
   the walk stops there, matching the ctor quantification (Syntax.v CtxC). *)
Fixpoint decompCs (e : Expr) : list (CtxC * Expr) :=
  match e with
  | Fail => [(HC_Hole, Fail)]
  | Choice _ _ => [(HC_Hole, e)]
  | Unify e1 e2 =>
      map (fun kr => (HC_EqL e1 (fst kr), snd kr)) (decompCs e2)
      ++ map (fun kr => (HC_EqR (fst kr) e2, snd kr)) (decompCs e1)
  | Seq e1 e2 =>
      map (fun kr => (HC_SeqL e1 (fst kr), snd kr)) (decompCs e2)
      ++ map (fun kr => (HC_SeqR (fst kr) e2, snd kr)) (decompCs e1)
  | App e1 e2 =>
      map (fun kr => (HC_AppL e1 (fst kr), snd kr)) (decompCs e2)
      ++ map (fun kr => (HC_AppR (fst kr) e2, snd kr)) (decompCs e1)
  | _ => nil
  end.

(* first decomposition whose focus is Fail *)
Fixpoint first_fail (ks : list (CtxC * Expr)) : option CtxC :=
  match ks with
  | nil => None
  | (k, Fail) :: rest => Some k
  | _ :: rest => first_fail rest
  end.

(* first decomposition whose focus is a Choice AND whose context passes
   leftChoiceFreeC - guard-search: a failing decomposition never reopens the
   search at shallower cuts, it just moves to the next ctor-order cut *)
Fixpoint first_choice (ks : list (CtxC * Expr)) : option (CtxC * Expr * Expr) :=
  match ks with
  | nil => None
  | (k, Choice e1 e2) :: rest =>
      if leftChoiceFreeC k then Some (k, e1, e2) else first_choice rest
  | _ :: rest => first_choice rest
  end.

(* ---------- (2) the Fig 13 arm (ctor order: Fail, Choice, then the
   direct-fill rows If, All, For) ---------- *)
Definition iter_direct (ic : IterComb) (slots : list (Ty * option Val))
    (body cont : Expr) : option (RuleID * Expr) :=
  match body with
  | Ret (VDelay e1) =>
      match ic with
      | IIf => Some (R_IterIf, Block nil (Block slots e1))
      | IAll => Some (R_IterAll, prim_app PCons [Block slots (Ret (VDelay e1)); cont])
      | IFor => Some (R_IterFor, Block [(TAny, @None Val)]
                           (prim_app PCons2 [TupE [Ret (VVar 0);
                                   liftE 1 0 (Block slots (Ret (VDelay e1)))];
                                   liftE 1 0 cont]))
      end
  | Ret v =>
      match ic with
      | IAll => Some (R_IterAll, prim_app PCons [Block slots (Ret v); cont])
      | IFor => Some (R_IterFor, Block [(TAny, @None Val)]
                           (prim_app PCons2 [TupE [Ret (VVar 0);
                                   liftE 1 0 (Block slots (Ret v))];
                                   liftE 1 0 cont]))
      | IIf  => None
      end
  | _ => None
  end.

Definition iter_redex (ic : IterComb) (slots : list (Ty * option Val))
    (body cont : Expr) : option (RuleID * Expr) :=
  match first_fail (decompCs body) with
  | Some _ => Some (R_IterFail, cont)
  | None =>
    match first_choice (decompCs body) with
    | Some (k, e1, e2) =>
        Some (R_IterChoice,
              Choice (Iter ic (Block slots (fillC k (Block nil e1))) cont)
                     (Iter ic (Block slots (fillC k (Block nil e2))) cont))
    | None => iter_direct ic slots body cont
    end
  end.

(* ---------- (3) the landing-equivalent head table + norm ---------- *)
Definition head_redex2 (e : Expr) : option (RuleID * Expr) :=
  match e with
  | Iter ic (Block slots body) cont => iter_redex ic slots body cont
  | _ => head_redex e
  end.

Fixpoint norm2 (fuel : nat) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | S n =>
      match head_redex2 e with
      | Some (_ , e') => norm2 n e'
      | None =>
          match e with
          | Glob g => Glob g
          | Ret v => Ret v
          | App e1 e2 => App (norm2 n e1) (norm2 n e2)
          | TupE es => TupE (map (norm2 n) es)
          | Seq e1 e2 => Seq (norm2 n e1) (norm2 n e2)
          | Unify e1 e2 => Unify (norm2 n e1) (norm2 n e2)
          | Choice e1 e2 => Choice (norm2 n e1) (norm2 n e2)
          | Block slots body => Block slots (norm2 n body)
          | Iter ic b r => Iter ic (norm2 n b) (norm2 n r)
          | Fail => Fail
          end
      end
  end.

(* ---------- (4) measured cases ---------- *)

Compute iter_redex IAll nil Fail (Ret (VInt 1)).                                     (* c1 IterFail direct *)
Compute iter_redex IAll nil (Seq Fail (Ret (VInt 7))) (Ret (VInt 1)).               (* c2 IterFail via SeqR peel *)
Compute norm2 1 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))).  (* c3f1 juxtaposed one firing *)
Compute norm2 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))).  (* c3f2 inner IterAll refire *)
Compute norm2 1 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) (Ret (VInt 7)))) (Glob xH)). (* c4 probe-proved SeqR-leg shape *)
Compute iter_redex IAll nil (App (Choice (Ret (VInt 3)) (Ret (VInt 1))) (Ret (VInt 2))) (Ret (VInt 7)). (* c5 AppR guard refusal *)
Compute iter_redex IAll nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2))) (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)). (* c6 SeqL guard fails, SeqR passes *)
Compute iter_redex IAll nil (Seq (Choice (Ret (VInt 3)) (Ret (VInt 1))) Fail) (Ret (VInt 7)). (* c7 ambiguity: IterFail first in ctor order *)
Compute norm2 1 (Iter IIf (Block nil (Ret (VDelay (Ret (VInt 3))))) (Ret (VInt 0))).      (* c8 IterIf *)
Compute norm2 1 (Iter IAll (Block nil (Ret (VInt 7))) (Glob xH)).                          (* c9 IterAll direct *)
Compute norm2 1 (Iter IFor (Block nil (Ret (VInt 7))) (Glob xH)).                          (* c10 IterFor direct *)
Compute iter_redex IAll nil (Ret (VDelay (Ret (VInt 3)))) (Ret (VInt 1)).                  (* c11 all-with-delay body -> cons *)
Compute iter_redex IFor nil (Choice (Ret (VInt 1)) (Ret (VInt 2))) (Ret (VInt 7)).         (* c12 for-comb through IterChoice *)
Compute decompCs (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2))) Fail).                        (* c13 decomposition inventory *)

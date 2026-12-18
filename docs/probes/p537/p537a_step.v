(* p537a (2026-12-18): the lane step of the T8 step 2 work-queue scheduler.
   One tick of one candidate lane: the head table if a head redex exists,
   otherwise a deterministic left-to-right descent to the first buried redex
   (norm's congruence reads, turned into a single step instead of a fuel
   layer).

   Recursion-shape fact measured first: the guard checker REJECTS mutual
   Structural recursion for a nested list leg - both the lane search
   ("Recursive call to step_any has principal argument equal to x instead
   of xs") and even a textbook tree/forest size function fail the same
   product guard.  The kernel's own precedent (measured in Semantics.v) is
   the fuel-shared mutual idiom: closeV/closeE (Semantics.v:72/84) and
   denE/iter_step/denE_tup (215/291/323) all share a leading fuel argument.
   The scheduler therefore keeps the uniform-fuel idiom too: the lane step's
   DESCENT DEPTH is bounded by the scheduler's remaining fuel - at budget 1
   the step is head-only, at budget >= 1 + d it reaches redexes d levels
   down.  So a fuel-F queue sees exactly the deep positions a fuel-F norm
   can see; the difference is one step per tick with the head re-checked
   after every fire, not a fuel-charging descent layer.
   Measurement file; no claims. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Eval.

Fixpoint step_any_f (fuel : nat) (e : Expr) : option Expr :=
  match fuel with
  | 0 => None
  | S n =>
      match head_redex e with
      | Some (_, e') => Some e'
      | None =>
          match e with
          | App e1 e2 =>
              match step_any_f n e1 with
              | Some e1' => Some (App e1' e2)
              | None => match step_any_f n e2 with
                        | Some e2' => Some (App e1 e2')
                        | None => None
                        end
              end
          | TupE es => match step_es_f n es with
                       | Some es' => Some (TupE es')
                       | None => None
                       end
          | Seq e1 e2 =>
              match step_any_f n e1 with
              | Some e1' => Some (Seq e1' e2)
              | None => match step_any_f n e2 with
                        | Some e2' => Some (Seq e1 e2')
                        | None => None
                        end
              end
          | Unify e1 e2 =>
              match step_any_f n e1 with
              | Some e1' => Some (Unify e1' e2)
              | None => match step_any_f n e2 with
                        | Some e2' => Some (Unify e1 e2')
                        | None => None
                        end
              end
          | Choice e1 e2 =>
              match step_any_f n e1 with
              | Some e1' => Some (Choice e1' e2)
              | None => match step_any_f n e2 with
                        | Some e2' => Some (Choice e1 e2')
                        | None => None
                        end
              end
          | Block slots body =>
              match step_any_f n body with
              | Some body' => Some (Block slots body')
              | None => None
              end
          | Iter ic body cont =>
              match step_any_f n body with
              | Some body' => Some (Iter ic body' cont)
              | None => match step_any_f n cont with
                        | Some cont' => Some (Iter ic body cont')
                        | None => None
                        end
              end
          | _ => None
          end
      end
  end
with step_es_f (fuel : nat) (es : list Expr) : option (list Expr) :=
  match fuel with
  | 0 => None
  | S n =>
      match es with
      | nil => None
      | x :: xs =>
          match step_any_f n x with
          | Some x' => Some (x' :: xs)
          | None => match step_es_f n xs with
                    | Some xs' => Some (x :: xs')
                    | None => None
                    end
          end
      end
  end.

(* descent depth is fuel-bounded: budget 1 = head only *)
Example step_budget_head_only :
  step_any_f 1 (Block nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) = None.
Proof. vm_compute. reflexivity. Qed.

(* budget 2 reaches one level down *)
Example step_budget_reaches_depth1 :
  step_any_f 2 (Block nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) =
    Some (Block nil (Ret (VInt 5))).
Proof. vm_compute. reflexivity. Qed.

(* leftmost-first: one fire per tick (norm 2 would fire BOTH Seq children) *)
Example step_leftmost :
  step_any_f 8 (Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
                    (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))) =
    Some (Seq (Ret (VInt 5))
               (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))).
Proof. vm_compute. reflexivity. Qed.

(* a closed sibling does not block the descent (Glob arm: no children) *)
Example step_choice_descend :
  step_any_f 8 (Choice (Glob xH)
                        (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) =
    Some (Choice (Glob xH) (Ret (VInt 5))).
Proof. vm_compute. reflexivity. Qed.

(* head firings pass through unchanged (the head table is tried first) *)
Example step_head_iter_choice :
  step_any_f 8 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    Some (Choice (Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7)))
                  (Iter IAll (Block nil (Block nil (Ret (VInt 1)))) (Ret (VInt 7)))).
Proof. vm_compute. reflexivity. Qed.

(* closed lanes: the p535 inert candidate and the open cons *)
Example step_closed_inert_iter :
  step_any_f 8 (Iter IAll (Block nil (Block nil (Ret (VInt 3)))) (Ret (VInt 7))) = None.
Proof. vm_compute. reflexivity. Qed.

Example step_closed_open_cons :
  step_any_f 8 (prim_app PCons [Block nil (Ret (VInt 7)); Glob xH]) = None.
Proof. vm_compute. reflexivity. Qed.

(* the head-after-fire divergence in miniature: after the left child has landed,
   the head table fires R_Seq at the next tick; norm 24 of the same shape never
   re-checks the head at the descended spine (oo_left_assoc_norm keeps the Seq). *)
Example step_head_retry :
  step_any_f 8 (Seq (Ret (VInt 5)) (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))) =
    Some (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])).
Proof. vm_compute. reflexivity. Qed.

(* descent below a BetaL declaration block (the slot-completion chain the queue
   must walk with no head row at the Block root) - measured, not pinned *)
Definition beta_chain_probe :=
  step_any_f 12 (Block [(TInt, @None Val)]
                    (Seq (Unify (Ret (VVar 0)) (Ret (VInt 6))) (Ret (VVar 0)))).
Compute beta_chain_probe.

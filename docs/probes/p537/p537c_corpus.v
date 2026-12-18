(* p537c (2026-12-18): the queue on the CHECKER corpus - the terms whose
   cand_bag (norm 24 e) bags are already pinned (ChecksTest.v groups D and F,
   fuel 24).  The question is determinacy preservation: on a det_check term
   the queue must return a single candidate, and where the norm pin's normal
   form is already a head-stuck shape (block-headed Seqs, the stuck IFor
   contractum) it must return exactly the pinned candidate. *)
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

Definition lane_step (budget : nat) (e : Expr) : list Expr :=
  match e with
  | Choice a b => [a; b]
  | _ => match step_any_f budget e with
         | Some e' => [e']
         | None => cand_bag e
         end
  end.

Fixpoint sched (fuel : nat) (q : list Expr) : list Expr :=
  match fuel with
  | 0 => concat (map cand_bag q)
  | S n => sched n (concat (map (lane_step (S n)) q))
  end.

Definition eval_run (fuel : nat) (e : Expr) : list Expr := sched fuel [e].

Definition e_oo_blocks_fwd : Expr :=
  Seq (Block [(TInt, Some (VInt 5))]
           (App (Ret (VPrim PAdd)) (TupE [Ret (VVar 0); Ret (VInt 1)])))
      (Block [(TInt, Some (VInt 7)); (TInt, Some (VInt 9))] (Ret (VVar 0))).

Definition e_oo_blocks_rev : Expr :=
  Seq (Block [(TInt, Some (VInt 7)); (TInt, Some (VInt 9))] (Ret (VVar 0)))
      (Block [(TInt, Some (VInt 5))]
             (App (Ret (VPrim PAdd)) (TupE [Ret (VVar 0); Ret (VInt 1)]))).

Definition e_div_pp : Expr :=
  App (Ret (VPrim PDiv)) (TupE [Ret (VInt 7); Ret (VInt 2)]).

Definition e_ifor_fires : Expr :=
  Iter IFor (Block [(TInt, @None Val)] (Ret (VInt 1))) (Ret (VInt 2)).

(* block-headed Seqs are head-stuck for the kernel too (no `Seq (Ret v)` row),
   so the queue lands on exactly the pinned bag *)
Example queue_blocks_fwd_is_the_pinned_bag :
  eval_run 24 e_oo_blocks_fwd = cand_bag (norm 24 e_oo_blocks_fwd).
Proof. vm_compute. reflexivity. Qed.

Example queue_blocks_rev_is_the_pinned_bag :
  eval_run 24 e_oo_blocks_rev = cand_bag (norm 24 e_oo_blocks_rev).
Proof. vm_compute. reflexivity. Qed.

(* determinacy preservation on prim arithmetic *)
Example queue_div_singleton :
  eval_run 24 e_div_pp = [Ret (VInt 3)].
Proof. vm_compute. reflexivity. Qed.

(* the corpus `iter_ifor_fires` term: the queue lands on the stuck cons2
   contractum, the same single candidate the bag pin states *)
Example queue_ifor_fires_is_the_pinned_bag :
  eval_run 24 e_ifor_fires = cand_bag (norm 24 e_ifor_fires).
Proof. vm_compute. reflexivity. Qed.

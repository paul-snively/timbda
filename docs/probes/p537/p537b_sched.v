(* p537b (2026-12-18): the T8 step 2 work-queue scheduler itself.
   Candidate sets run AS DATA: the work queue is a list of lanes; a fired
   contractum that is a Choice joins the queue as two lanes (the kernel's
   juxtaposition becomes queue structure); a lane with no reachable step is
   CLOSED and contributes its cand_bag leaves - valued-block candidates keep
   their heap, exactly as the cand_bag ruling (decision 3's reading); after
   any tick the queue contains no top-level Choice node.
   Fairness: every tick maps over the whole queue, so every live lane takes
   a step in every tick and no lane starves; closed lanes stay as candidates.
   Fuel: at queue state k the lane-step descent budget is k (head-only at
   k = 1; a redex d levels down at k >= d + 1), uniform across lanes.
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

(* one tick of one lane: head or descent, else closure through cand_bag;
   a top-level Choice becomes two lanes - the candidate set is queue data *)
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

(* T8's eval_run side: candidate set as queue data *)
Definition eval_run (fuel : nat) (e : Expr) : list Expr := sched fuel [e].

(* ---------- measured runs ---------- *)

Definition e_oo_left : Expr :=
  Seq (Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
           (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)])))
      (App (Ret (VPrim PSub)) (TupE [Ret (VInt 9); Ret (VInt 1)])).

(* determinate corpus: the queue fully collapses the Seq spine the norm pin
   keeps - head-after-fire reads; compare oo_left_assoc_norm =
   Seq (Ret 5) (Seq (Ret 20) (Ret 8)).  The collapsed value is the T4_sem
   single-candidate shape (denote e (e_fuel e + k) ~ sret (SOk v)). *)
Compute eval_run 24 e_oo_left.

(* candidate growth: the IterChoice juxtaposition becomes two lanes and both
   close as candidates (the p535 inert block-wrapped iters). *)
Compute eval_run 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))).

(* cross-check against the old reading: same lanes as cand_bag (norm 2 ...) *)
Example queue_eq_bag_choice_fork :
  eval_run 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7))) =
    cand_bag (norm 2 (Iter IAll (Block nil (Choice (Ret (VInt 3)) (Ret (VInt 1)))) (Ret (VInt 7)))).
Proof. vm_compute. reflexivity. Qed.

(* fairness witness: a stuck lane is KEPT while the live lane advances *)
Example queue_fairness :
  eval_run 4 (Choice (Glob xH)
                     (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) =
    [Glob xH; Ret (VInt 5)].
Proof. vm_compute. reflexivity. Qed.

Example queue_fairness_bag_agree :
  eval_run 4 (Choice (Glob xH)
                     (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))) =
    cand_bag (norm 4 (Choice (Glob xH)
                             (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])))).
Proof. vm_compute. reflexivity. Qed.

(* nested candidate sets: the SeqR-cut fork fires again in each lane, so the
   queue grows as the candidate set does; compare iter_choice_guard_search_seqr *)
Compute eval_run 4
  (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                             (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7))).

Example queue_nested_bag_agree :
  eval_run 4 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                        (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7))) =
    cand_bag (norm 4 (Iter IAll (Block nil (Seq (Choice (Ret (VInt 1)) (Ret (VInt 2)))
                                                 (Choice (Ret (VInt 3)) (Ret (VInt 1))))) (Ret (VInt 7)))).
Proof. vm_compute. reflexivity. Qed.

(* heap-carrying candidates: a closed valued-slot block splits through its
   slots exactly as cand_bag does (decision 3's read-through) *)
Example queue_valued_block :
  eval_run 4 (Block [(TAny, Some (VInt 7))] (Choice (Ret (VInt 3)) (Ret (VInt 1)))) =
    [Block [(TAny, Some (VInt 7))] (Ret (VInt 3));
     Block [(TAny, Some (VInt 7))] (Ret (VInt 1))].
Proof. vm_compute. reflexivity. Qed.

(* the p536 stuck-sibling WALL instance (iter_fail_stuck_sibling_wall): the row
   FIRES and claims the continuation; the queue lands on the continuation
   candidate - the WALL is the denotation-side body reading, not queue loss. *)
Example queue_wall_stuck_sibling :
  eval_run 3 (Iter IAll
                (Block nil (Unify (Block [(TInt, @None Val)] (Ret (VInt 9))) Fail))
                (Ret (VInt 2))) =
    [Ret (VInt 2)].
Proof. vm_compute. reflexivity. Qed.

(* the p536 IterFor VLam WALL instance (iter_for_lam_body_wall): the firing
   contractum - the decision-3 stuck `exists x{}` block - is retained as the
   candidate, matching decision 27's "the contractum is the lowering shape". *)
Compute eval_run 3 (Iter IFor (Block nil (Ret (VLam TAny (Ret (VInt 3))))) (Ret (VTup nil))).

(* fuel 0: the candidate set of the un-started run = cand_bag of the term *)
Example queue_fuel0 :
  eval_run 0 (Choice (Ret (VInt 42)) (Ret (VInt 1))) = [Ret (VInt 42); Ret (VInt 1)].
Proof. vm_compute. reflexivity. Qed.

(* iter arm with no head row at the Block root (the open cons): the queue
   fires the iter row once and keeps the open cons as the candidate *)
Example queue_open_cons :
  eval_run 4 (Iter IAll (Block nil (Ret (VInt 7))) (Glob xH)) =
    [prim_app PCons [Block nil (Ret (VInt 7)); Glob xH]].
Proof. vm_compute. reflexivity. Qed.

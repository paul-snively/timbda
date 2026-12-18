(* p538a_decomp.v - the queue decomposition landing text (Eval.v), compiled
   green against the installed kernel (rc=0, rocq 9.1.1): four lemmas plus the
   fuel-counterexample pins choice_down_measured_left/right. *)
From Stdlib Require Import ZArith Bool List.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Eval.
Import ListNotations.

(* ---------- queue decomposition (2026-12-18, probe docs/probes/p538/) ----------
   The queue is homomorphic over append: candidate sets concatenate, because
   every lane receives the same per-tick budget regardless of queue position.
   The honest head-choice decomposition DECREASES the fuel: lane_step's
   Choice branch is structural (no redex fires in that tick), so the two new
   lanes run the REMAINING ticks - the exact mirror of Denote_Choice
   (Denotation.v), whose arms sit one fuel below the Choice node.  The
   fuel-preserving form is FALSE, measured: choice_down_measured_left pins a
   steppable lane kept UN-stepped by the fuel-1 head-choice run (free
   decomposition, then the fuel-0 tick closes the raw lanes through
   cand_bag), where eval_run 1 of the same lane fires it. *)

Lemma cand_bag_choice : forall a b,
  cand_bag (Choice a b) = cand_bag a ++ cand_bag b.
Proof. intros. reflexivity. Qed.

Lemma sched_append : forall f q1 q2,
  sched f (q1 ++ q2) = sched f q1 ++ sched f q2.
Proof.
  induction f as [| n IH]; intros q1 q2.
  - cbn [sched]. rewrite map_app, concat_app. reflexivity.
  - cbn [sched]. rewrite map_app, concat_app. rewrite IH. reflexivity.
Qed.

(* value lanes are inert candidates at every fuel *)
Lemma eval_run_ret : forall f v, eval_run f (Ret v) = [Ret v].
Proof.
  intros f v. induction f as [| n IH].
  - unfold eval_run. cbn [sched map concat cand_bag]. rewrite app_nil_r. reflexivity.
  - unfold eval_run in IH. unfold eval_run.
    cbn [sched map lane_step concat cand_bag step_any_f head_redex].
    rewrite app_nil_r. exact IH.
Qed.

Lemma eval_run_choice_down : forall f a b,
  eval_run (S f) (Choice a b) = eval_run f a ++ eval_run f b.
Proof.
  intros f a b. unfold eval_run. cbn [sched map lane_step concat].
  rewrite <- sched_append. reflexivity.
Qed.

Example choice_down_measured_left :
  eval_run 1 (Choice (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) (Glob xH)) =
    [App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]); Glob xH].
Proof. vm_compute. reflexivity. Qed.

Example choice_down_measured_right :
  eval_run 1 (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) = [Ret (VInt 5)].
Proof. vm_compute. reflexivity. Qed.

(* Fuel curve of the add arm (re-run anchor 2026-12-19; pre-restart p539f,
   raw log lost in the session-server restart, and consistent with the landed
   p538d entries seq2_stuck4 / arm5_closeE).  Stuck readings are stated at
   the equ level, closed by the fast peeling loop (the p538 idiom) -
   vm_compute cannot do this job: below budget the bind chain lands in the
   ctrees observation cofix, and Compute on the fuel-2 arm diverges
   (measured 2026-12-19, out of a 120 s budget).

   The curve: App decrements once for the head arm and once for the TupE
   node (`denE_tup rho es nil n` under the S n match), and denE_tup spends
   another unit per list element - so a 2-argument arm fires only at fuel
   >= S^5 0 = 5:  head at 4, TupE node at 4, legs at 3 and 2. *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim.
Import WBisimNotations. Import EquNotations. Import CTreeNotations. Import ListNotations.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.Denotation.
Ltac kernel_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].
Ltac t1_eq := kernel_cbn;
  repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).

Lemma add2_stuckE : denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 2
  ≅ sret SStuck.
Proof. t1_eq. reflexivity. Qed.

Lemma add3_stuckE : denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 3
  ≅ sret SStuck.
Proof. t1_eq. reflexivity. Qed.

Lemma add4_stuckE : denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 4
  ≅ sret SStuck.
Proof. t1_eq. reflexivity. Qed.

Lemma add5_closeE_curve :
  denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 5
    ≅ sret (SOk (VInt 5)).
Proof. t1_eq. reflexivity. Qed.

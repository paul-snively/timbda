(* p544h (increment 11 probe): the sbisim-level br2 congruences via ctrees'
   play machinery.  The sb chain is two-sided ([≲] forward + ss reverse),
   so the equ-level one-chain coinduction pattern is the wrong tool here;
   play sets up the bisimulation game and the arm hypothesis closes the
   matched branches. *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma dbg_congr2 : forall (t u t' u' : ctree void1 B2 SResult),
  t ~ t' -> u ~ u' -> br2 t u ~ br2 t' u'.
Proof.
  intros t u t' u' H1 H2.
  play.
  idtac "=== after play ===". Show.
  Abort.

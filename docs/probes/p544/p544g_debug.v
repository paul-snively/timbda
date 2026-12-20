(* p544g (increment 11 debug probe): goal archaeology for the coinduction
   pattern at the ~ level.  Shows printed goals, then admits. *)
From Stdlib Require Import ZArith List.
From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SBisim.
Import WBisimNotations. Import EquNotations. Import SBisimNotations.
Import CTreeNotations. Import ListNotations.
Local Open Scope ctree_scope.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.RewRules Timbda.Semantics
                Timbda.Eval Timbda.Denotation.

Lemma dbg_congr : forall (t u v : ctree void1 B2 SResult),
  u ~ v -> br2 t u ~ br2 t v.
Proof.
  intros t u v H. unfold br2.
  idtac "=== after unfold ===". Show.
  coinduction S CIH.
  idtac "=== after coinduction ===". Show.
  constructor.
  idtac "=== after constructor ===". Show.
  idtac "CIH ="; idtac.
  Abort.

Lemma dbg_refl : forall t, t ~ t.
Proof.
  intros t.
  idtac "=== goal ===". Show.
  unfold sbisim.
  idtac "=== unfolded ===". Show.
  Abort.

(* Timbda-0 kernel evaluator (coq/Extracted evaluator line of docs/PLAN.md § 5 M0:
   "extracted evaluator + T8 draft").  A pure, axiom-free Gallina function that
   performs head redex selection and fuel-bounded normalization over the
   Rewriting.v rule table; it is the Gallina corner of the differential
   triangle (Gallina evaluator <-> MLIR canonicalizer <-> augustss oracle) and
   will be Extraction'd to OCaml for the shared-corpus harness (M2).

   Selected head rows, in arm order - and the arm order IS the kernel's
   evaluation strategy.  The paper's Fig. 25 group vocabulary is a list of
   strategy *groups*; wiring it to a kernel `StrategyGroup`/`pick_redex`
   priority function is the M2/M3 obligation recorded in docs/VERSE-RULES.md
   sec. 5, and this file implements a fixed arm order instead:
     Seq, Norm1..Norm5            (Fig. 12, groups Seq/Assoc/Norm-star)
     EqK1, EqK2, EqTup1, EqTup2, EqFail   (Fig. 9 taxonomy below)
     BetaL, BetaT, BetaT0         (Fig. 11, groups Bind*, BetaT0 base case)
     R_Prim / R_PrimFail          (Fig. 10 schema rows; they dispatch the
        named ctor rows Add Gt1 Gt2 IsInt1 IsInt2 Cons DotDot through
        prim_total - one match here licenses all named rows for rewriting)
     Subst, PromoteL, PromoteR    (Fig. 8, "slot completion" section below:
        they fill the `x{}` slots beta-l/beta-t declare, which is what turns a
        beta canonical form from decision 3's SStuck into a value)
      IterFail, IterChoice, IterIf, IterAll, IterFor (Fig. 13, joined
         2026-12-17 - T8 step 1, probe docs/probes/p535/; the `B[C[...]]`
         decomposition the ctors quantify over is supplied by the "iter
         matcher" section below)
   Never selected: the identity rows HpAlpha/LamAlpha (renaming is
   representation-trivial under de Bruijn, Rewriting.v) and Gc1 (Fig. 8: the
   dropSlot/shrinkE reindexing computation lemma is its own audit row).
   Selection is not proof: the iter rows fire with their soundness still in
   the corner family (RewSound_IterChoice covers the measured instances,
   probe p534; the rest deferred) - exactly the state the Fig. 8 rows have
   carried since M0.

   The Eq branch uses exactly the root taxonomy of Rewriting.v (root_mismatch /
   no_eq_rule_pair) and the literal equality lit_eqb of Semantics.v, so the
   head table and the denotation agree on every term: where the head table
   returns None, unify_top in the denotation is SStuck; where it returns a
   Fail rhs, the denotation is SFail.  The Subst/promote arms are the recorded
   exception, and they go the other way: their lhs is a block with a `None`
   slot, which decision 3 reads as SStuck, while their rhs is a valued-slot
   block that evaluates.  That is exactly the C1 divergence docs/RULES-AUDIT.md
   sec. 1/3 records as the reason their `RewSound_*` lemmas are deferred (M3/T1
   evolving-heap semantics) - and it is why `norm` now reaches a value where it
   used to end stuck.

   BetaT0 relies on the Semantics.v decision-5 short-circuit (fail without
   forcing e).  BetaL/BetaT create `x{}` declared slots, and the promote rows
   are what close the `x = e` unification against them; before the promote arms
   a beta canonical form was stuck precisely at that unification.

   T8 draft (adequacy, to be discharged as a Lemma in M3):
     for every closed e and fuel >= the normalizing budget,
        denote (norm fuel e) fuel  ~=  denote e fuel
   - i.e. the strategy terminates to the same candidate tree.  It follows
   compositionally from the RewSound_* lemma family (15 discharged rows + 3 partial
   rows at their measured instances - IterChoice joined 2026-12-17 at k = HC_Hole /
   slots = nil - 17 deferred) plus a fuel-transfer side condition; the alpha rows never
   fire so they need no soundness input at all.
   (Amended 2026-12-18, T8 step 2: the candidate-set-as-data side `eval_run`
   landed - the scheduler section at the end of this file, probe
   docs/probes/p537/, PLAN decision 28; the draft above remains T8's adequacy
   statement, now with a second eval-side object to bridge.
   Amended 2026-12-18, T8 step 3: the eval_run -> candidate-tree bridge
   landed as four measured instances (Denotation.v cand_tree with
   Bridge_Choice2 / Bridge_Fair6 / Bridge_App5 / Bridge_Seq6) on top of the
   queue decomposition lemmas in this file (eval_run_ret, cand_bag_choice,
   sched_append, eval_run_choice_down); the general draft above stays open,
   and the measured walls (kernel_cbn normalization blows up past the exact
   S^5 prim budget; at fuel 6 the queue and the uniform-fuel denotation
   genuinely disagree on the oo-spine) are recorded in docs/probes/p538/,
   PLAN decision 29.) *)

From Stdlib Require Import ZArith Bool List.
Require Import Timbda.Syntax Timbda.Rewriting Timbda.Semantics Timbda.RuleAst.
Import ListNotations.

(* ---------- audit-aligned rule tags ---------- *)

(* The `Inductive RuleID` this section used to carry is generated now (M1 item
   1, docs/PLAN.md § 5.0): coq/RuleAst.v, one constructor per distinct
   `kernelTag` field of the ctor records in dialect/TimbdaRules.td, in
   TimbdaRuleAstOrder group order with the fig comments the records carry.
   The arm order below is the kernel's fixed selection strategy, unchanged;
   the generated group comments record the paper-figure alignment the audit
   lane re-checks. *)

(* ---------- redex recognisers for the selected head groups ---------- *)

(* Collect the value arguments of a canonical primop operand `TupE [Ret v1; ..]`
   (Semantics.v decision 5: a bare `Ret v` operand is the one-element list [v],
   matching the apply_c unpacking in the denotation). *)
Fixpoint rets_of (es : list Expr) : option (list Val) :=
  match es with
  | nil => Some (@nil Val)
  | Ret v :: rest => match rets_of rest with
                     | Some vs => Some (v :: vs)
                     | None => None
                     end
  | _ :: _ => None
  end.

Definition prim_operand_vals (arg : Expr) : option (list Val) :=
  match arg with
  | TupE es => rets_of es
  | Ret v => Some [v]
  | _ => None
  end.

(* ---------- slot completion at a Block root (Fig. 8: Subst, PromoteL, PromoteR)
   A Fig. 8 redex lives *inside* a block's body, so `body_walk` searches that body
   through exactly the two binder-free context grammars the constructors quantify
   over: `k : CtxS` for RewSubst, `k : CtxC` for RewPromoteL/R (Syntax.v).  Adding
   the parent node back on the way up is plugging with the composed context - a
   redex under `e ; C` is `fillS (HS_SeqR k e2) redex`, `Unify redex' e2` is the
   same term - so what `head_redex` returns is the constructor's right-hand side,
   not a hand-rolled variant of it (KernelTest.v section D proves the coincidence
   for all three rows).

   Barriers, inherited from the ctors and NOT widened here: no context hole through
   `TupE`, `Choice`, `Iter` or a nested `Block`, and no descent into a `VLam` /
   `VDelay` value.  That is the recorded narrowing relative to the pinned oracle's
   deep substitution (verse-semantics `Red.hs:1059`), and it is what the audit
   records `Subst-Deep` and the deferred `IterChoice` context-hole matcher are
   about (docs/RULES-AUDIT.md sec. 2, 3.4).

   Slot index rule (Rewriting.v slot conventions): a body-position index i names the
   block's slot p = slot_of_body_idx n i = n - 1 - i exactly when i < n; i >= n is an
   enclosing binder and no Fig. 8 row applies to it.

   Guards, taken verbatim from the ctors: Subst needs `slot_value_at slots p = Some v`
   (the paper's `x v`, a *valued* heap entry, line 412); the promote rows need p to be
   declared-only (`exists X,x{hp}`), `promote_ok` (the value mentions no slot of its own
   block, so it survives the move to slot position) and `promote_hp_ok` (`hp[v/x]`
   restricted to the identity - the Tier-2 evolving-heap obligation, M3/T1).

   Strategy inside one block body - a kernel decision, recorded as one, not a paper
   claim: these rows are searched before that body's Fig. 9-12 rows; each position is
   tried PromoteL, then PromoteR, then Subst-at-node, then the descent.  A Subst and a
   promote can never compete for the same slot (a slot is valued or declared-only, not
   both), so only their *positions* matter: when a promote redex matches a node but its
   guard fails, the walk still descends through that node's children, which is how
   `x{hp, x v}. C[x = v']` becomes a Subst redex instead. *)

Definition slot_of_body_idx (n i : nat) : nat := n - 1 - i.

Definition promote_guard (n : nat) (slots : list (Ty * option Val)) (p : nat)
    (v : Val) : bool :=
  match slot_value_at slots p with
  | Some _ => false              (* RewPromoteL/R quantify over `exists X,x{hp}` *)
  | None   => promote_ok n v && promote_hp_ok slots p
  end.

Definition mk_promote (r : RuleID) (n : nat) (slots : list (Ty * option Val))
    (i : nat) (v : Val) : option (RuleID * list (Ty * option Val) * Expr) :=
  if Nat.ltb i n && promote_guard n slots (slot_of_body_idx n i) v
  then let p := slot_of_body_idx n i in
       Some (r, fillSlot p (bodyToSlotV n p v) slots, Ret v)
  else None.

(* The two directions are tested as two patterns, not as two match arms: a term
   `x = y` whose left side is out of slot range must still be able to fire
   promote-r with the value on the left (paper line 417), which arm shadowing
   would silently lose.  Order within the same unification: PromoteL then
   PromoteR, i.e. constructor order. *)
Definition promote_dir (r : RuleID) (n : nat) (slots : list (Ty * option Val))
    (e1 e2 : Expr) : option (RuleID * list (Ty * option Val) * Expr) :=
  match r with
  | R_PromoteL => match e1, e2 with
                  | Ret (VVar i), Ret v => mk_promote R_PromoteL n slots i v
                  | _, _ => None
                  end
  | R_PromoteR => match e1, e2 with
                  | Ret v, Ret (VVar i) => mk_promote R_PromoteR n slots i v
                  | _, _ => None
                  end
  | _ => None
  end.

Definition promote_here (n : nat) (slots : list (Ty * option Val)) (body : Expr)
  : option (RuleID * list (Ty * option Val) * Expr) :=
  match body with
  | Unify e1 e2 =>
      match promote_dir R_PromoteL n slots e1 e2 with
      | Some st => Some st
      | None => promote_dir R_PromoteR n slots e1 e2
      end
  | _ => None
  end.

Definition subst_here (n : nat) (slots : list (Ty * option Val)) (body : Expr)
  : option (RuleID * list (Ty * option Val) * Expr) :=
  match body with
  | Ret (VVar i) =>
      if Nat.ltb i n then
        let p := slot_of_body_idx n i in
        match slot_value_at slots p with
        | Some v => Some (R_Subst, slots, Ret (slotValueFromBody n p v))
        | None   => None                    (* `x{}` is declared, not `x v` *)
        end
      else None                             (* index escapes this block's slots *)
  | _ => None
  end.

Fixpoint body_walk (n : nat) (slots : list (Ty * option Val)) (body : Expr)
  : option (RuleID * list (Ty * option Val) * Expr) :=
  match promote_here n slots body with
  | Some st => Some st
  | None => match subst_here n slots body with
            | Some st => Some st
            | None => match body with
                      | Unify e1 e2 =>
                          match body_walk n slots e1 with
                          | Some (r, sl, e1') => Some (r, sl, Unify e1' e2)
                          | None => match body_walk n slots e2 with
                                    | Some (r, sl, e2') => Some (r, sl, Unify e1 e2')
                                    | None => None
                                    end
                          end
                      | Seq e1 e2 =>
                          match body_walk n slots e1 with
                          | Some (r, sl, e1') => Some (r, sl, Seq e1' e2)
                          | None => match body_walk n slots e2 with
                                    | Some (r, sl, e2') => Some (r, sl, Seq e1 e2')
                                    | None => None
                                    end
                          end
                      | App e1 e2 =>
                          match body_walk n slots e1 with
                          | Some (r, sl, e1') => Some (r, sl, App e1' e2)
                          | None => match body_walk n slots e2 with
                                    | Some (r, sl, e2') => Some (r, sl, App e1 e2')
                                    | None => None
                                    end
                          end
                      | _ => None           (* Tuple/Choice/Iter/Block/VLam: no hole *)
                      end
            end
  end.

Definition block_redex (slots : list (Ty * option Val)) (body : Expr)
  : option (RuleID * Expr) :=
  match body_walk (length slots) slots body with
  | Some (r, slots', body') => Some (r, Block slots' body')
  | None => None
  end.

(* ---------- iter matcher (Fig. 13 `B[C[...]]` decomposition; landed 2026-12-17,
   T8 step 1, probe docs/probes/p535/) ----------
   The Fig. 13 ctors (RewRules.v) quantify `k : CtxC` inside the iter body:
   `Iter ic (Block slots (fillC k focus)) e` with focus = Fail (IterFail), a
   guard-passing Choice (IterChoice), or - for the direct-fill rows If/All/For
   - no context at all: `Block slots (Ret ...)`.  The matcher enumerates the
   fillC decompositions of the body and lets the rows pick from the list.

   Strategy, recorded as a kernel decision (docs/DESIGN-NOTES.md sec. 9 family,
   not a paper claim):
   * decompCs enumerates in CtxC ctor order - direct (HC_Hole) first, then the
     peels EqL, EqR, SeqL, SeqR, AppL, AppR - each ctor's quantified side read
     first, recursion into the other.  `Block` is NOT a leg: the walk stops at
     it, matching the ctor quantification (Syntax.v CtxC), which is what makes
     IterChoice's `block{b1}` candidates inert to a re-fire (measured, probe
     p535 c3f2): the loop's candidate re-entry is the denotation's iter_step
     reading, not a row sequence.
   * IterFail takes the FIRST decomposition whose focus is Fail; IterChoice
     the first whose focus is a Choice AND whose context passes leftChoiceFreeC
     - a guard-failing cut moves the search to the next ctor-order cut; it
     never re-opens a shallower one.
   * Row competition at the same body follows ctor order (IterFail before
     IterChoice): a body like `Seq (Choice a b) Fail` takes the IterFail
     reading. Denotationally output-neutral - at ≈ the choice candidates both
     fail through the bind and collapse by Br2_Idem_W (Denotation.v; the same
     interchange family as probe p534), so the strategy picks between two
     readings the denotation identifies.
   * The VDelay shape routes by comb exactly as the ctors quantify: IIf takes
     the IterIf row; IAll/IFor treat `delay{e1}` as the value `Ret v` their
     rows accept (measured c11: cons over the delay value). *)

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
   leftChoiceFreeC (Syntax.v, Fig. 7 lines 381-386 + the AppR kernel
   extension) *)
Fixpoint first_choice (ks : list (CtxC * Expr)) : option (CtxC * Expr * Expr) :=
  match ks with
  | nil => None
  | (k, Choice e1 e2) :: rest =>
      if leftChoiceFreeC k then Some (k, e1, e2) else first_choice rest
  | _ :: rest => first_choice rest
  end.

(* the direct-fill rows: body is exactly `Block slots (Ret ...)`, no CtxC.
   The VDelay arm shadows the Ret v arm for the IIf comb only; for IAll/IFor
   a delay value IS a `Ret v` their ctors accept. *)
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

(* The row order is the RewRules.v ctor order (IterFail, IterChoice, IterIf,
   IterAll, IterFor); every RHS is the ctor's own right-hand side, verbatim. *)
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

(* Head redex table.  Arm order: Fig. 12 structural rows first (they de-clutter
   before any value matching), then the Fig. 9 taxonomy, then Fig. 11 beta, then
   Fig. 10 delta, then the Fig. 8 slot-completion walk at a Block root, then the
   Fig. 13 iter arm at an Iter root (records' rank 20-24).  Returns
   the selected rule tag and the rewritten term. *)

Definition head_redex (e : Expr) : option (RuleID * Expr) :=
  match e with
  (* ---- Fig. 12: structural / normalization rows ---- *)
  | Seq (Ret v) e2 => Some (R_Seq, e2)
  | Seq (Seq e1 e2) e3 => Some (R_Norm5, Seq e1 (Seq e2 e3))
  | Unify (Ret v) (Seq e1 e2) => Some (R_Norm1, Seq e1 (Unify (Ret v) e2))
  | Unify (Ret v) (Unify e1 e2) =>
      Some (R_Norm2, Seq (Unify (Ret v) e1) (Unify (Ret v) e2))
  | Unify (Seq e1 e2) e3 => Some (R_Norm3, Seq e1 (Unify e2 e3))
  | Unify (Unify (Ret v) e1) e2 =>
      Some (R_Norm4, Seq (Unify (Ret v) e1) (Unify (Ret v) e2))
  (* ---- Fig. 9: unification taxonomy ---- *)
  | Unify (Ret v1) (Ret v2) =>
      if is_lit_val v1 && is_lit_val v2 then
        if lit_eqb v1 v2 then Some (R_EqK1, Ret v1) else Some (R_EqK2, Fail)
      else match v1, v2 with
           | VTup vs, VTup ws =>
               if Nat.eqb (length vs) (length ws)
               then Some (R_EqTup1, eq_seq vs ws (Ret (VTup vs)))
               else Some (R_EqTup2, Fail)
           | _, _ =>
               if root_mismatch v1 v2
               then Some (R_EqFail, Fail) else None
           end
  (* ---- Fig. 11: beta rows ---- *)
  | App (Ret (VLam t b)) e2 =>
      Some (R_BetaL, Block [(t, @None Val)]
                      (Seq (Unify (Ret (VVar 0)) (liftE 1 0 e2)) b))
  | App (Ret (VTup (v0 :: vs))) e2 =>
      Some (R_BetaT, Block [(@TAny, @None Val)]
                      (Seq (Unify (Ret (VVar 0)) (liftE 1 0 e2))
                           (choice_list (beta_t_cands 0 (v0 :: vs)))))
  | App (Ret (VTup nil)) _ => Some (R_BetaT0, Fail)
  (* ---- Fig. 10: delta via the schema rows (dispatches the named rows) ---- *)
  | App (Ret (VPrim p)) arg =>
      match prim_operand_vals arg with
      | Some vs => match prim_total p vs with
                   | PRes v => Some (R_Prim, Ret v)
                   | PFail => Some (R_PrimFail, Fail)
                   | PStuck => None
                   end
      | None => None
      end
  (* ---- Fig. 8: slot completion *inside* a block body (Subst / PromoteL / R) ---- *)
  | Block slots body => block_redex slots body
  (* ---- Fig. 13: iteration rows at an Iter root (CtxC matcher above) ---- *)
  | Iter ic (Block slots body) cont => iter_redex ic slots body cont
  | _ => None
  end.

(* ---------- fuel-bounded normalization (uniform-fuel idiom) ---------- *)

Fixpoint norm (fuel : nat) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | S n =>
      match head_redex e with
      | Some (_ , e') => norm n e'
      | None =>
          match e with
          | Glob g => Glob g
          | Ret v => Ret v
          | App e1 e2 => App (norm n e1) (norm n e2)
          | TupE es => TupE (map (norm n) es)
          | Seq e1 e2 => Seq (norm n e1) (norm n e2)
          | Unify e1 e2 => Unify (norm n e1) (norm n e2)
          | Choice e1 e2 => Choice (norm n e1) (norm n e2)
          | Block slots body => Block slots (norm n body)
          | Iter ic b r => Iter ic (norm n b) (norm n r)
          | Fail => Fail
          end
      end
  end.

(* ---------- candidate bag of a normal form (choice = the denotation's br2) ----
   `Choice` has no rewrite row in Figs. 9-12: candidate bags are a denotation-side
   object (T2: kernel `Choice` extracts to `br2`, Denotation.v).  What the evaluator
   CAN expose honestly is which alternatives a normal form actually offers:

     * a `Choice` node splits, recursively - the outermost alternatives;
     * a block whose slots are all valued is read through, exactly as `closeSlots`
       reads it in the denotation (Semantics.v decision 3), and each alternative is
       handed back under the same slot list - a candidate carries the heap it was
       produced under;
     * a block with a `None` slot is a leaf (decision 3's SStuck), as is anything
       else - including a choice sitting under a `Seq`, an `=` or an `Iter`.

   Not splitting under Seq/= is not an oversight: moving a choice across a bind *is*
   the interchange law IterChoice's ctrees-side content stands for - kernel-side
   since 2026-12-17 as `Bind_Br2_Dist_W` (Denotation.v; probe docs/probes/p534/),
   and the juxtaposed row now fires it at an Iter root.  A firing row is still not
   a reading: `cand_bag` claims only what the kernel has rules for on the normal
   form, and the corpus asserts it case by case. *)

Fixpoint all_slots_valued (slots : list (Ty * option Val)) : bool :=
  match slots with
  | nil => true
  | (_, Some _) :: rest => all_slots_valued rest
  | (_, None) :: _ => false
  end.

Fixpoint cand_bag (e : Expr) : list Expr :=
  match e with
  | Choice e1 e2 => cand_bag e1 ++ cand_bag e2
  | Block slots body =>
      if all_slots_valued slots
      then map (fun b => Block slots b) (cand_bag body)
      else [Block slots body]
  | _ => [e]
  end.

(* ---------- candidate sets as queue data: the T8 step 2 scheduler ----------
   Landed 2026-12-18 (probe docs/probes/p537/, PLAN decision 28).  `norm` is
   one strategy on one term.  T8 (docs/PLAN.md sec. 3 item 8) asks for a
   scheduler whose candidate set is DATA: `eval_run fuel e` returns a list of
   candidate leaves and runs the whole candidate set in lockstep.

     * The queue is a list of lanes; every tick maps over every lane, so a
       live lane steps in every tick and no candidate starves - fairness by
       construction (witness pinned as queue_fairness_keeps_stuck_lane).
     * A fired contractum that is a Choice joins the queue as two lanes: the
       juxtaposed IterChoice row (Fig. 13, printed form) becomes queue
       structure, not a node.  After the closing pass no output candidate is
       a Choice node: `eval_run_is_leaf`.
     * A lane with no step reachable in its budget CLOSES through cand_bag,
       so closed candidates keep the decision-3 readings: valued-slot blocks
       split through their slots (each candidate carries the heap it was
       produced under), open-slot blocks and everything else stay leaves.
     * Fuel: at queue state k the lane-step descent budget is k - head-only
       at k = 1, a depth-d redex at k >= d + 1 - uniform across lanes, the
       kernel's uniform-fuel idiom (norm, Denotation.v's fuel accounting).

   The lane step mirrors norm's reads one fire at a time: head table first,
   else a left-to-right descent to the first buried redex (norm's congruence
   arms, descent charged to the tick budget instead of re-normalizing every
   child per layer).  Two honest strategy divergences from norm, measured
   (p537) and pinned: the head is re-checked after every fire, so a landed
   child lets R_Seq fire where norm never re-checks a descended spine (the
   oo-family collapses to its single value, the T4_sem candidate shape
   `denote e (e_fuel e + k) ~ sret (SOk v)`, while the corpus bag pins keep
   their `Seq` spine); and a multi-sibling fire layer becomes one fire per
   tick.  On every measured INDETERMINATE shape (the HC_Hole IterChoice fork
   - 2 candidates; the guard-search SeqR nested fork - 4) and on the
   head-stuck corpus shapes (e_oo_blocks_fwd, iter_ifor_fires) the queue
   output equals `cand_bag (norm fuel e)` exactly; the corpus pins are
   untouched.

   Recursion-shape fact (measured, probe p537a): mutual Structural recursion
   with a nested list leg is REJECTED by the guard checker - the product
   guard answers "principal argument equal to x instead of xs" for the lane
   search, and even a textbook tree/forest size function fails the same
   way.  The scheduler therefore follows the kernel's own fuel-shared mutual
   idiom (Semantics.v: closeV/closeE at lines 72/84, denE/iter_step/denE_tup
   at 215/291/323), with the shared recursion argument in front.

   Not claimed here (T8 proper, docs/PLAN.md sec. 3 item 8): the adequacy
   statement candidate_set (eval_run e) = candidate_set (sem e) as a Wbisim
   against the ctrees denotation.  The scheduler lands measurement-pinned.
   Iter re-entry remains the denotation's `iter_step` reading - the head
   table has no loop row (measured since probe p535): the queue fires each
   row once per lane visit and closes what remains, which is decision 26(e)'s
   interleave fact. *)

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

(* One tick of one lane.  A top-level Choice lane is two lanes: after any
   tick the queue itself carries the candidate set as list structure. *)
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

(* T8's eval_run side (docs/PLAN.md sec. 3 item 8), fuel-bounded: the
   candidate set IS the returned list. *)
Definition eval_run (fuel : nat) (e : Expr) : list Expr := sched fuel [e].

Definition is_choice (e : Expr) : bool :=
  match e with Choice _ _ => true | _ => false end.

Definition is_leaf (e : Expr) : bool := negb (is_choice e).

(* two rewriting helpers for the leaf lemmas *)
Lemma forallb_is_leaf_app : forall (l1 l2 : list Expr),
  forallb is_leaf (l1 ++ l2) = (forallb is_leaf l1 && forallb is_leaf l2)%bool.
Proof.
  induction l1; intros l2; cbn [app forallb].
  - reflexivity.
  - rewrite IHl1. destruct (is_leaf a); destruct (forallb is_leaf l1);
    destruct (forallb is_leaf l2); reflexivity.
Qed.

Lemma forallb_map_is_leaf : forall (sl : list (Ty * option Val)) (l : list Expr),
  forallb is_leaf (map (Block sl) l) = true.
Proof.
  induction l; intros; cbn [map forallb]; try reflexivity.
  rewrite IHl. reflexivity.
Qed.

(* Closing through cand_bag fully splits the candidate set: every cand_bag
   leaf is leafish (no top-level Choice). *)
Lemma cand_bag_is_leaf : forall e, forallb is_leaf (cand_bag e) = true.
Proof.
  induction e; cbn [cand_bag]; try reflexivity.
  - (* Choice: the two recursive bags *)
    rewrite forallb_is_leaf_app.
    repeat match goal with
      | H : forallb is_leaf (cand_bag _) = true |- _ => rewrite H
    end.
    reflexivity.
  - (* Block: the valued-slot split or the open leaf *)
    match goal with
      |- context[all_slots_valued ?sl] => destruct (all_slots_valued sl)
    end;
    first [rewrite forallb_map_is_leaf; reflexivity | reflexivity].
Qed.

(* A queue closed through cand_bag is a bag of leaves. *)
Lemma map_cand_bag_is_leaf : forall q,
  forallb is_leaf (concat (map cand_bag q)) = true.
Proof.
  induction q; cbn [concat map]; try reflexivity.
  rewrite forallb_is_leaf_app.
  rewrite cand_bag_is_leaf.
  rewrite IHq. reflexivity.
Qed.

(* The scheduler output is always a bag of candidates, never a Choice node. *)
Lemma sched_is_leaf : forall fuel q, forallb is_leaf (sched fuel q) = true.
Proof.
  induction fuel; intros q.
  - cbn [sched]. apply map_cand_bag_is_leaf.
  - cbn [sched]. apply IHfuel.
Qed.

Lemma eval_run_is_leaf : forall fuel e, forallb is_leaf (eval_run fuel e) = true.
Proof.
  intros fuel e. unfold eval_run. apply sched_is_leaf.
Qed.

(* ---------- queue decomposition (T8 step 3, 2026-12-18, probe docs/probes/p538/) ----------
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

(* ---------- T8 step 5: the decidable spine+Choice fragment, queue side
   (increment 10, 2026-12-20, probe docs/probes/p543/, PLAN decision 33) ----------
   The fragment `frag` is the Ret/Glob/Fail atoms closed under Choice - the
   shapes whose candidate sets the queue decides without ever consulting the
   rule table (atoms have no head redex: step_any_atom; a Choice lane just
   splits: lane_step_frag).  On the fragment the whole evaluator collapses to
   the definitional flattening `flatten`, and `eval_run` is TIME-INVARIANT:
   the queue adequacy below carries NO fuel hypothesis on k (the generalization
   of decision 32(a)'s measured fuel pins k = 1, 6, 24).  The denotation-side
   half of the adequacy (candidate spines vs cand_tree) lands in Denotation.v.
   All proofs are induction over frag/Forall, ms-class. *)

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

(* candidate flattening: what cand_bag computes on the fragment *)
Fixpoint flatten (e : Expr) : list Expr :=
  match e with
  | Choice e1 e2 => flatten e1 ++ flatten e2
  | _ => e :: @nil Expr
  end.

Fixpoint flatten_l (q : list Expr) : list Expr :=
  match q with
  | nil => @nil Expr
  | e :: r => flatten e ++ flatten_l r
  end.

Lemma flatten_l_concat : forall q : list Expr, flatten_l q = concat (map flatten q).
Proof.
  induction q; cbn [flatten_l map app concat].
  - reflexivity.
  - rewrite IHq. reflexivity.
Qed.

(* 1. cand_bag agrees with flatten on the fragment *)
Lemma cand_bag_frag : forall e, frag e -> cand_bag e = flatten e.
Proof.
  intros e H. induction H.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. reflexivity.
  - cbn [cand_bag flatten]. rewrite IHfrag1, IHfrag2. reflexivity.
Qed.

Lemma map_cand_bag_frag : forall q : list Expr, Forall frag q ->
  map cand_bag q = map flatten q.
Proof.
  induction q; intros Hq.
  - reflexivity.
  - cbn [map]. rewrite (cand_bag_frag a (Forall_inv Hq)).
    f_equal. apply IHq. exact (Forall_inv_tail Hq).
Qed.

(* 2. atomic lanes never step: no head redex, no descent arm *)
Lemma step_any_atom : forall bnd e, is_atom e = true -> step_any_f bnd e = None.
Proof.
  intros bnd e He. destruct bnd.
  + cbn [step_any_f]. reflexivity.
  + destruct e; cbn [step_any_f head_redex] in *; try reflexivity; discriminate He.
Qed.

(* 3. the queue's split of a Choice lane, independent of the tick budget *)
Definition split_lane (e : Expr) : list Expr :=
  match e with
  | Choice a b => a :: b :: @nil Expr
  | _ => e :: @nil Expr
  end.

Lemma lane_step_frag : forall bnd e, frag e -> lane_step bnd e = split_lane e.
Proof.
  intros bnd e H. induction H.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd (Ret v)) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd (Glob g)) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. rewrite (step_any_atom bnd Fail) by reflexivity. reflexivity.
  - cbn [lane_step split_lane]. reflexivity.
Qed.

Lemma map_lane_step_frag : forall bnd q, Forall frag q ->
  map (lane_step bnd) q = map split_lane q.
Proof.
  induction q; intros Hq.
  - reflexivity.
  - cbn [map]. rewrite (lane_step_frag bnd a (Forall_inv Hq)).
    f_equal. apply IHq. exact (Forall_inv_tail Hq).
Qed.

(* 4. splitting preserves the fragment and its flattening *)
Lemma frag_split : forall e, frag e -> Forall frag (split_lane e).
Proof.
  intros e H. induction H; cbn [split_lane].
  - constructor; [apply FragRet | constructor].
  - constructor; [apply FragGlob | constructor].
  - constructor; [apply FragFail | constructor].
  - constructor; [exact H | constructor; [exact H0 | constructor]].
Qed.

Lemma frag_split_preserves : forall q, Forall frag q ->
  Forall frag (concat (map split_lane q)).
Proof.
  induction q; intros Hq; cbn [map concat].
  - constructor.
  - apply Forall_app. split.
    + apply frag_split. apply (Forall_inv Hq).
    + apply IHq. exact (Forall_inv_tail Hq).
Qed.

Lemma flatten_l_split : forall q : list Expr,
  flatten_l (concat (map split_lane q)) = flatten_l q.
Proof.
  induction q; cbn [flatten_l map concat].
  - reflexivity.
  - destruct a; cbn [split_lane flatten flatten_l app]; rewrite IHq;
    try rewrite app_assoc; reflexivity.
Qed.

(* 5. THE queue-side adequacy: candidate sets are time-invariant on the
   fragment - no fuel hypothesis at all *)
Lemma sched_frag : forall (k : nat) (q : list Expr), Forall frag q ->
  sched k q = flatten_l q.
Proof.
  induction k; intros q Hq.
  - cbn [sched]. rewrite (map_cand_bag_frag q Hq).
    symmetry. apply flatten_l_concat.
  - cbn [sched]. rewrite (map_lane_step_frag (S k) q Hq).
    rewrite <- flatten_l_split. apply IHk. apply frag_split_preserves. exact Hq.
Qed.

Lemma app_nil_expr : forall l : list Expr, l ++ @nil Expr = l.
Proof.
  induction l; [reflexivity | cbn [app]; rewrite IHl; reflexivity].
Qed.

Theorem eval_run_frag : forall (k : nat) (e : Expr), frag e ->
  eval_run k e = flatten e.
Proof.
  intros k e He. unfold eval_run.
  rewrite (sched_frag k (e :: @nil Expr)).
  + cbn [flatten_l]. apply app_nil_expr.
  + constructor; [exact He | constructor].
Qed.

(* The strategy table for the M1 audit docs: which ctor rows the head table
   actually selects (R_Prim/R_PrimFail stand in for the named Fig. 10 rows;
   R_HpAlpha/R_LamAlpha/Gc1 never fire; the iter rows joined the head table on
   2026-12-17 with the CtxC matcher (T8 step 1, probe docs/probes/p535/).  Selection is not proof: R_BetaL/R_BetaT/R_Subst/R_PromoteL/
   R_PromoteR are selected while their RewSound_* lemmas stay deferred, which the
   audit table records row by row (docs/RULES-AUDIT.md sec. 1 `sel` column).
   The list itself is generated now: `selected_rows` rides coq/RuleAst.v,
   derived from the ctor rows' `selected`/`rank` fields. *)

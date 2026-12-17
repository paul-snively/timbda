(* p534_corner.v - the iter/choice corner, measured (2026-12-17, M3 first
   iter-row increment; wall inventory amended same day after the blind peel
   attempts c21/c25/c26/c28 timed out or failed, and the right-context rows
   closed via Bind_Br2_Dist2_E in c24).  Questions, in order:

   (1) the pinned ctrees shapes: `br2` as a DELAYED branch (`br` over the
       bifunctor branch2 - Core/CTreeDefinitions.v:123), and `bind`
       descending into a Br head (`bind_br`, Equ.v:913);

   (2) Bind_Br2_Dist - the bind/br2 interchange
         br2 t u >>= k  ~  /  ≅  /  ≈  br2 (t >>= k) (u >>= k)
       - the named law KernelTest.v says IterChoice leans on.  PROVED on all
       three planes:
         * at ~ by raw transitions (trans_bind_inv + trans_br21/22 +
           trans_bind_l/r + refl_sb lags) - the first measured route;
         * at ≅ by ORDINARY equ coinduction: `coinduction S CIH` +
           `constructor` + `destruct x; cbn; reflexivity` - which SUPERSEDES
           the Denotation.v corner note's claim that the ≈-route "needs
           ctrees' up-to-bind coinduction": the note correctly measured that
           the two branch2 children are extensionally but not syntactically
           equal (reflexivity cannot close), but the equ gfp itself closes
           the gap - no chain machinery needed (RULES-AUDIT § 4 amendment);
         * at ≈ by transport (equ_wbisim_subrelation).
       The DOUBLE-BIND (right bind-chain) variant
         br2 t u >>= k >>= l  ≅  br2 (t >>= k >>= l) (u >>= k >>= l)
       is proved the same way (two bind_br descents; after `destruct x; cbn`
       the pointwise children are syntactically equal).  It is the shape the
       juxtaposed right-context rows actually present after denE-normalization
       - a single `apply` closes each of them (4b, 4c).

   (3) the machinery inventory around those laws (measured, not assumed):
         * re-bracketing the bind chain by REWRITE - `rewrite bind_bind` or
           `setoid_rewrite bind_bind` - works at the ROOT position of the
           goal (the LHS side), but NOT inside the branch2 children of the
           RHS: plain `rewrite` finds no subterm there and the setoid route
           fails "UNDEFINED EVARS" demanding `Proper (equ ==> ?r0 ==> ?r)
           CTree.bind` / `... br2` instances the pinned ctrees does not
           register (c17/c28 transcripts).  Carrying the relation in the
           lemma does not help: `rewrite Bind_Br2_Dist_W` at ≈ walls
           identically because the rewrite search reaches the candidate-side
           occurrences UNDER the br2 head before any root spine (c29).  A
           Search over the pinned ctrees exports for br2 yields the ~-algebra
           only - br2_commut/assoc/idem/stuck_{l,r}/spin_{l,r}/is_stuck/merge
           - no congruence at equ/≈, no Proper instance (search2.log).
           Bind_Br2_Dist{,2}_E exist precisely to move the re-bracketing INTO
           a coinduction proof by `apply`, where no rewrite ever touches a
           branch2 child.
         * value peeling: `bind (sret x) k` does not reduce under cbn
           (bind is a cofixpoint), so peeling is the bind_sret_l rewrite;
           like bind_bind it is usable at goal ROOT positions only (measured
           on the SeqL row, c30: probe_cbn; cbn [c2]; rewrite bind_bind;
           rewrite bind_sret_l; probe_cbn flattens the LHS to
           `br2 (denE rho e1 f) (denE rho e2 f) >>= K`).  `cbn [c2]` must
           come AFTER probe_cbn: before it, c2 is buried under fillC/denE and
           cbn [c2] is a no-op (c27 dump); probe_cbn then leaves a stuck
           `match c2 with ...` at the bind head (c25 dump), which cbn [c2]
           reduces to the `sret (SOk ...)` head the peel needs.
         * the OUTER (pull-up) distributivity
             X >>= (fun v => br2 (a v) (b v)) ≈ br2 (X >>= a) (X >>= b)
           is needed when a LEFT prefix re-runs inside every candidate: the
           candidates are untransformable in-goal (branch2 children - see the
           first bullet), so LHS flattening alone never closes those rows.
           For a NON-value prefix (`Glob`) there is not even a peel: naive
           wbisim coinduction on the closed pair stalls on lag pairs
           (diag9/diag10 transcripts in the README); candidate repair is the
           up-to-bind chain generator (bind_chain_gen, WBisim.v:574 /
           SBisim.v:432) or a hand-proved br2 congruence at ≈ - corner
           plumbing, not M3 increment 2.

   (4) the concrete juxtaposed RewSound_IterChoice instances (decision 23 (b)
       canonical printed form), fuel-aligned per row (measured compile
       output):  k = HC_Hole PROVED (Bind_Br2_Dist_E); k = HC_SeqR and
       k = HC_EqR PROVED (Bind_Br2_Dist2_E, one apply each - the earlier
       "HC_EqR machinery wall" was the rewriting route's wall, not the row's);
       the LEFT-prefix rows - k = HC_SeqL and HC_EqL with value prefix, and
       the non-value-prefix pull-up shape - are stated with their measured
       walls and NOT claimed (Abort; nothing saved).

   Pinned ctrees: vellvm/ctrees cabcf9bf24b0f459204a7da19ac01b7697ff04e3
   (the flake input).  Compile (docs/probes/p534/README.md):
     K=$(nix build .#timbda-kernel --print-out-paths)
     nix develop .#rocq -c bash -c \
       'rocq c -Q $K/lib/coq/9.1/user-contrib/Timbda Timbda p534_corner.v'
 *)

From CTree Require Import CTree Eq.
From CTree.Eq Require Import WBisim SSim SBisim.
From Stdlib Require Import ZArith List.
Require Import Timbda.Syntax Timbda.Semantics Timbda.Rewriting Timbda.RewRules.

Import WBisimNotations.
Import EquNotations.
Import SBisimNotations.
Import CTreeNotations.
Import ListNotations.
Local Open Scope ctree_scope.

(* Same fixed delta list as Denotation.v's kernel_cbn, plus `fillC`. *)
Ltac probe_cbn :=
  cbn [denE denE_tup apply_c iter_step closeSlots closeV closeE
       prim_app prim_total prim_sres unify_top unify_seq sret
       root_of root_eqb no_eq_rule_pair is_lit_val is_int_val lit_eqb
       walkSlotsV anySlotsV negb andb rev app length fillC].

Definition c2 : Expr := Ret (VInt 1%Z).
Definition cg : Expr := Glob xH.   (* choiceFreeE cg = true (Syntax.v:274) *)

(* The Denotation.v bridge (l.95): `bind` is a cofixpoint and `bind (sret x) k`
   does NOT reduce under cbn - the value peeling is a rewrite, not a delta.
   Usable at goal ROOT positions only (header (3)); the SeqL wall narrative in
   (4d) uses it for the measured LHS flattening. *)
Lemma bind_sret_l {X Y : Type} (x : X) (k : X -> ctree void1 B2 Y) :
  sret x >>= k ≅ k x.
Proof. unfold sret. apply bind_ret_l. Qed.

(* ---------- (1) shapes ---------- *)

(* br2 is the DELAYED bifunctor branch (Core/CTreeDefinitions.v:123), NOT
   the strict brS2.  The WBisim.v remark ("with brD2 these relations hold
   up to strong bisimilarity; with brS2 not even up to weak") therefore
   APPLIES to the kernel's br2: the corner route exists at the pinned
   vintage. *)
Example shape_br2_delayed : forall (t u : ctree void1 B2 nat),
  br2 t u = br branch2 (fun b => if b : bool then t else u).
Proof. intros; reflexivity. Qed.

(* bind descends into the Br head at equ (library bind_br). *)
Example bind_descends_br2 : forall (t u : ctree void1 B2 nat) (k : nat -> ctree void1 B2 nat),
  br2 t u >>= k ≅ br branch2 (fun b => ((if b : bool then t else u) >>= k)).
Proof. intros. unfold br2. rewrite bind_br. reflexivity. Qed.

(* ---------- (2) Bind_Br2_Dist at ~, at ≅, at ≈, and the double-bind form ---------- *)

(* (2a) The interchange at strong bisim - first measured route.  trans_bind_inv
   splits bind steps into in-place descent vs value path; trans_br2_inv /
   trans_br21 / trans_br22 move through the DELAYED branch with the SAME label;
   trans_bind_l descends bind through a non-value step, trans_bind_r re-fires
   the value path; lag pairs (p', t1 >>= k) with p' ≅ t1 >>= k close by setoid
   rewrite + chain reflexivity (refl_sb, SBisim.v:348 - its Reflexive side goal
   needs `apply eq_Reflexive`; typeclasses eauto/eq_refl fail on it). *)
Lemma Bind_Br2_Dist_sb : forall (t u : ctree void1 B2 nat) (k : nat -> ctree void1 B2 nat),
  br2 t u >>= k ~ br2 (t >>= k) (u >>= k).
Proof.
  intros t u k.
  __coinduction_sbisim S CIH.
  split; cbn; intros l p' TR;
  [ apply trans_bind_inv in TR as [H1 | (v & HV & HU)];
    [ destruct H1 as (Hnv & t1 & HT1 & Heq);
      apply trans_br2_inv in HT1 as [HTt | HTu];
      [ do 2 eexists; split; [| split];
        [ eapply trans_br21; eapply trans_bind_l; eassumption; eassumption
        | rewrite Heq; apply refl_sb; apply eq_Reflexive | reflexivity ]
      | do 2 eexists; split; [| split];
        [ eapply trans_br22; eapply trans_bind_l; eassumption; eassumption
        | rewrite Heq; apply refl_sb; apply eq_Reflexive | reflexivity ] ]
    | apply trans_br2_inv in HV as [HVt | HVu];
      [ do 2 eexists; split; [| split];
        [ eapply trans_br21; eapply trans_bind_r; eassumption; eassumption
        | apply refl_sb; apply eq_Reflexive | reflexivity ]
      | do 2 eexists; split; [| split];
        [ eapply trans_br22; eapply trans_bind_r; eassumption; eassumption
        | apply refl_sb; apply eq_Reflexive | reflexivity ] ] ]
  | apply trans_br2_inv in TR as [TRt | TRu];
    [ apply trans_bind_inv in TRt as [H1 | (v & HV & HU)];
      [ destruct H1 as (Hnv & t1 & HT1 & Heq);
        do 2 eexists; split; [| split];
        [ eapply trans_bind_l; [ eassumption | eapply trans_br21; eassumption ]
        | rewrite <- Heq; apply refl_sb; apply eq_Reflexive | reflexivity ]
      | do 2 eexists; split; [| split];
        [ eapply trans_bind_r; [ eapply trans_br21; eassumption | eassumption ]
        | apply refl_sb; apply eq_Reflexive | reflexivity ] ]
    | apply trans_bind_inv in TRu as [H1 | (v & HV & HU)];
      [ destruct H1 as (Hnv & t1 & HT1 & Heq);
        do 2 eexists; split; [| split];
        [ eapply trans_bind_l; [ eassumption | eapply trans_br22; eassumption ]
        | rewrite <- Heq; apply refl_sb; apply eq_Reflexive | reflexivity ]
      | do 2 eexists; split; [| split];
        [ eapply trans_bind_r; [ eapply trans_br22; eassumption | eassumption ]
        | apply refl_sb; apply eq_Reflexive | reflexivity ] ] ] ].
Qed.

(* (2b) THE ROUTE THAT LANDS IN THE KERNEL: the interchange at equ.  The
   corner note (Denotation.v, superseded 2026-12-17) had measured correctly
   that after `unfold br2; rewrite bind_br; cbn` the goal is
     br branch2 (fun x => (if x then t else u) >>= k)
     ≅ br branch2 (fun b => if b then t >>= k else u >>= k)
   - the two children are extensionally equal under the bool binder, so
   `reflexivity` cannot close it.  But the equ gfp closes it directly:
   `coinduction S CIH; constructor` leaves the pointwise obligation
     forall x : bool, elem S ((if x then t else u) >>= k)
                       (if x then t >>= k else u >>= k)
   and `destruct x; cbn` makes both halves syntactically equal (chain
   reflexivity: Equivalence_et/refl_t, Equ.v:221).  No up-to-bind chain
   machinery is needed. *)
Lemma Bind_Br2_Dist_E : forall (X : Type) (t u : ctree void1 B2 X) (k : X -> ctree void1 B2 X),
  br2 t u >>= k ≅ br2 (t >>= k) (u >>= k).
Proof.
  intros X t u k.
  unfold br2. rewrite bind_br. cbn.
  coinduction S CIH.
  constructor; intros x; destruct x; cbn; reflexivity.
Qed.

(* ≈ transport of the equ form - the drop-in the kernel rows use when a goal
   is already at ≈. *)
Lemma Bind_Br2_Dist_W : forall (X : Type) (t u : ctree void1 B2 X) (k : X -> ctree void1 B2 X),
  br2 t u >>= k ≈ br2 (t >>= k) (u >>= k).
Proof. intros. apply equ_wbisim_subrelation. apply Bind_Br2_Dist_E. Qed.

(* (2c) the DOUBLE-BIND form - what the juxtaposed right-context rows actually
   present after probe_cbn: the LHS is `(br2 t u >>= k) >>= l` (bind-on-bind,
   fuel layer for the context plus the layer for the continuation e) and each
   candidate is `(t >>= k) >>= l`.  Two bind_br descents put both sides under
   `br branch2`; the pointwise obligations after `destruct x; cbn` are the
   syntactically identical `((t >>= k) >>= l)` - reflexivity closes, and NO
   rewrite ever reaches under the branch2 binder (the wall measured for the
   rewrite-based re-bracketing: header (3), first bullet). *)
Lemma Bind_Br2_Dist2_E : forall (X Y Z : Type) (t u : ctree void1 B2 X)
      (k : X -> ctree void1 B2 Y) (l : Y -> ctree void1 B2 Z),
  br2 t u >>= k >>= l ≅ br2 (t >>= k >>= l) (u >>= k >>= l).
Proof.
  intros X Y Z t u k l.
  unfold br2. rewrite bind_br. rewrite bind_br. cbn.
  coinduction S CIH.
  constructor; intros x; destruct x; cbn; reflexivity.
Qed.

Print Assumptions Bind_Br2_Dist_E.
Print Assumptions Bind_Br2_Dist_W.
Print Assumptions Bind_Br2_Dist2_E.

(* ---------- (3) the machinery inventory: see the header ---------- *)

(* ---------- (4) juxtaposed RewSound_IterChoice instances ----------
   Printed juxtaposition (VERSE-RULES § 3.4, dated amendment 2026-11-27 /
   probe p532; dialect side rewritten 2026-12-17):
     iter(ic){B[C[b1 b2]]}{e} -> {iter(ic){B[C[block{b1}]]}{e}} | {iter(ic)
       {B[C[block{b2}]]}{e}}   - the CHOICE bar stands on the OUTSIDE and
   each candidate forks the continuation.  (The M0-era nested transcription
   iter(b1){iter(b2){e}} was the misread: nested, e2 sits under three extra
   layers and no per-side fuel aligns the sides - lhs bag {cons[v1,e],
   cons[v2,e]} vs a single nested cons.  Juxtaposed, the RHS consumes
   EXACTLY one fuel more than the LHS - the outer Choice layer - and the
   shared continuation lands at the SAME fuel index on both sides.
   Measured, not assumed: the offsets below are the compile output.)

   At k = HC_Hole, slots = nil, denE-normalized (fuel S^3 f / S^4 f):
     LHS = (br2 (denE rho e1 f) (denE rho e2 f)) >>= K
     RHS = br2 (denE rho e1 f >>= K) (denE rho e2 f >>= K)
   with K identical on both sides - the iter continuation evaluating `e` at
   fuel f on both sides.  That is Bind_Br2_Dist_E verbatim.

   GENERAL `slots` (measured 2026-12-17, repl log c14): with `slots` a
   variable the pair is locked behind `match closeSlots rho slots with ...`
   and the row needs `destruct (closeSlots rho slots)` first.  The Some arm
   then closes with Bind_Br2_Dist_E exactly as below (measured: `apply
   Bind_Br2_Dist_E` discharged it with `slots`, `rho` general).  The None arm
   (decision 3's declared-block stuck) becomes `sret SStuck >>= K ≈ br2
   (sret SStuck >>= K) (sret SStuck >>= K)` - TRUE at ≈ (bind peeling +
   Br2_Idem_W) but FALSE at ≅ (a Br head cannot equ-match a value head), so
   the arm needs ≈-level plumbing this increment does not build.  Rows below
   are pinned at slots = nil; the general-slots leg stays with the corner. *)

Example iterchoice_juxtaposed_hole :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC HC_Hole (Choice e1 e2))) e) (S (S (S f)))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC HC_Hole (Block nil e1))) e)
                   (Iter ic (Block nil (fillC HC_Hole (Block nil e2))) e))
       (S (S (S (S f)))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  apply Bind_Br2_Dist_E.
Qed.

(* (4b) HC_SeqR (C = C ; e - leftChoiceFreeC passes through, Syntax.v:291):
   both sides land one fuel higher (S^4 f / S^5 f), e1/e2 stay aligned at f.
   After probe_cbn the goal IS the double-bind form (4b note at (2c)): the LHS
   bind-on-bind head and bind-on-bind candidates - `apply Bind_Br2_Dist2_E`
   closes it with NO rewriting at all.  (An earlier draft of this probe
   reached for `rewrite bind_bind` per candidate instead; the candidate-side
   rewrites hit the UNDEFINED EVARS wall - measured, header (3), superseded
   by this route.) *)
Example iterchoice_juxtaposed_seqr :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC (HC_SeqR HC_Hole c2) (Choice e1 e2))) e)
       (S (S (S (S f))))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC (HC_SeqR HC_Hole c2) (Block nil e1))) e)
                   (Iter ic (Block nil (fillC (HC_SeqR HC_Hole c2) (Block nil e2))) e))
       (S (S (S (S (S f))))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  apply Bind_Br2_Dist2_E.
Qed.

(* (4c) HC_EqR (C = C = e): the same double-bind pattern with `=` instead of
   `;` - the unify arm nests its result binds INSIDE the continuation
   closures, which `apply` treats as opaque parts of k and l.  PROVED the
   same way (measured 2026-12-17): the earlier "machinery wall" belonged to
   the rewrite-based re-bracketing attempt, not to the row. *)
Example iterchoice_juxtaposed_eqr :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC (HC_EqR HC_Hole c2) (Choice e1 e2))) e)
       (S (S (S (S f))))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC (HC_EqR HC_Hole c2) (Block nil e1))) e)
                   (Iter ic (Block nil (fillC (HC_EqR HC_Hole c2) (Block nil e2))) e))
       (S (S (S (S (S f))))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  apply Bind_Br2_Dist2_E.
Qed.

Print Assumptions iterchoice_juxtaposed_hole.
Print Assumptions iterchoice_juxtaposed_seqr.
Print Assumptions iterchoice_juxtaposed_eqr.

(* (4d) HC_SeqL and HC_EqL with VALUE prefix (C = c2 ; □ / c2 = □): stated,
   NOT claimed (Abort; nothing saved).  Normalized, the LHS head is the value
   prefix: `bind (bind (denE rho c2 f) K1) K2` with `denE rho c2 f` a stuck
   `match c2 with ...` until `cbn [c2]` runs AFTER probe_cbn.  The LHS side
   measures closable by ROOT rewrites only (c30): probe_cbn; cbn [c2];
   rewrite bind_bind (root, bind_bind matches the whole LHS spine); rewrite
   bind_sret_l (root again after re-bracketing); probe_cbn - the LHS flattens
   to `br2 (denE rho e1 f) (denE rho e2 f) >>= K`, the Hole-row shape.  The
   wall is the CANDIDATE side: each candidate re-runs the prefix,
   `bind (bind (denE rho c2 f) K1_i) K2_i` with candidate-specific
   continuations K1_i (they carry `Block nil e1` / `Block nil e2`), sitting
   inside the branch2 children where no in-goal rewrite can reach (measured:
   plain `rewrite bind_sret_l` "Found no subterm"; the first root-ordered
   bind_sret_l rewrite "UNDEFINED EVARS" on `Proper (equ ==> ?r0 ==> ?r)
   CTree.bind`; setoid peeling did not terminate in 75 minutes on the blind
   variant - c21 - or in a 300 s Timeout - c25).  Bind_Br2_Dist{,2}_E cannot
   apply: their RHS patterns need bind chains whose inner continuations are
   SHARED across the candidates, and the candidates' are not (the value
   prefix re-runs per candidate with different bodies).  Closing these rows
   needs peel transport under br2 - a hand-proved br2 congruence at ≈ or the
   up-to machinery (header (3), last bullet) - deferred with the iter/choice
   corner (RULES-AUDIT § 4, dated amendment 2026-12-17). *)
Example iterchoice_juxtaposed_seql_valueprefix :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC (HC_SeqL c2 HC_Hole) (Choice e1 e2))) e)
       (S (S (S (S f))))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC (HC_SeqL c2 HC_Hole) (Block nil e1))) e)
                   (Iter ic (Block nil (fillC (HC_SeqL c2 HC_Hole) (Block nil e2))) e))
       (S (S (S (S (S f))))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  (* MEASURED WALL - candidate side untransformable (see the (4d) note;
     transcripts c25/c26/c28/c30 in the README).  Abort: nothing claimed. *)
Abort.

Example iterchoice_juxtaposed_eql_valueprefix :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC (HC_EqL c2 HC_Hole) (Choice e1 e2))) e)
       (S (S (S (S f))))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC (HC_EqL c2 HC_Hole) (Block nil e1))) e)
                   (Iter ic (Block nil (fillC (HC_EqL c2 HC_Hole) (Block nil e2))) e))
       (S (S (S (S (S f))))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  (* Same candidate-side wall as (4d), unify arm variant.  Abort. *)
Abort.

(* (4e) THE REMAINING SEMANTIC WALL - stated, NOT claimed (Abort; nothing
   saved).  A non-value left prefix `cg = Glob xH` (leftChoiceFreeC = true)
   keeps both candidates open-bind-headed: the normalized goal is the pull-up
   instance X >>= (fun v => br2 (a v) (b v)) ≈ br2 (X >>= a) (X >>= b) with
   X = denE rho cg f open.  bind_bind has the wrong head to re-bracket and
   there is no value peel; naive wbisim coinduction stalls on the lag pairs.
   Deferred with the iter/choice corner (RULES-AUDIT § 4, dated amendment
   2026-12-17). *)
Example iterchoice_juxtaposed_seql_globprefix :
  forall (ic : IterComb) (rho : env) (e1 e2 e : Expr) (f : nat),
  denE rho (Iter ic (Block nil (fillC (HC_SeqL cg HC_Hole) (Choice e1 e2))) e)
       (S (S (S (S f))))
    ≈
  denE rho (Choice (Iter ic (Block nil (fillC (HC_SeqL cg HC_Hole) (Block nil e1))) e)
                   (Iter ic (Block nil (fillC (HC_SeqL cg HC_Hole) (Block nil e2))) e))
       (S (S (S (S (S f))))).
Proof.
  intros ic rho e1 e2 e f.
  apply equ_wbisim_subrelation.
  probe_cbn.
  (* MEASURED: both candidates stay `denE rho cg f >>= ...`-headed; every
     closed-form close fails here (transcript in README).  Wall. *)
Abort.

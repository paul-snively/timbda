(* Localization of the concrete-fuel normalization wall (2026-12-19): the same
   fuel-6 arm goal under cbn with different delta lists.  The compiled runs
   (all against the landing-9 installed kernel, timings in the README):

   Goal denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 6
     ≅ sret (SOk (VInt 5)).
   Proof. cbn [denE].                       (* ... *)   -> progress, ~1 s, goal
                                                       becomes the fuel-5 net
   Proof. cbn [denE denE_tup].              ...         -> no completion in 60 s
   Proof. cbn [denE denE_tup apply_c].      ...         -> no completion in 60 s
   Proof. cbn [denE ... fillC].             (* full kernel_cbn *)
                                              ...       -> no completion in 60 s
   Proof. cbn [root_of ... fillC].          (* everything EXCEPT the four
                                              fuel-fixpoint heads *)          -> 0 s

   Reading: the explosion belongs to unfolding the mutual fuel-fixpoints at
   CONCRETE fuel on a term whose continuations contain matches on neutral
   scrutinees - cbn (cbnameless) duplicates the match branches per layer
   (|SResult| at each bind, |Val| at each apply_c head), and the duplicated
   branches re-run the remaining concrete-fuel nets.  Symbolic fuel is immune
   (unfolding stops at the fuel variable): this is why the landed RewSound_*
   rows are ms-class and why decision 30 chains arms through them. *)
Example bisect_context : True.
Proof. split. Qed.

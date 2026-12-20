(* Heavy-peel anchor transcripts (2026-12-19).  Per the p538d convention the
   marathon proofs stand commented out with their recorded outcomes - probe
   folders must not smuggle slow proofs into any build.  All runs: literal-
   path rocq against the landing-9 installed kernel, 2-core pin, Strata
   server resident.

   ANCHOR 1 - arm at fuel 6, plain equ peel (p539r_arm6.v):
     Goal denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 6
       ≅ sret (SOk (VInt 5)).
     Proof. t1_eq. reflexivity. Qed.
   2026-12-18 (pre-restart session): rc=0 in 645 s.
   2026-12-19 attempt 1 (timeout 900 s):  rc=124, no completion.
   2026-12-19 attempt 2 (timeout 1800 s): rc=0 in 980 s.  Completion datum
   re-established; minutes-class and load-dependent, as decision 29(f) says.

   ANCHOR 2 - seq2 at fuel 6, plain equ peel (p539r_seq2.v):
     Goal denE nil (Seq (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)]))
                        (App (Ret (VPrim PMul)) (TupE [Ret (VInt 4); Ret (VInt 5)]))) 6
       ≅ sret (SOk (VInt 20)).
     Proof. kernel_cbn; repeat (first [ rewrite bind_sret_l | progress kernel_cbn ]).
            reflexivity. Qed.
   2026-12-18 (landed build datum): 146 s.
   2026-12-19 rerun (timeout 900 s): rc=0 in 365 s.

   ANCHOR 3 - arm at fuel 6 via vm_compute (p539r_vmwall.v):
     Goal denE nil (App (Ret (VPrim PAdd)) (TupE [Ret (VInt 2); Ret (VInt 3)])) 6
       ≅ sret (SOk (VInt 5)).
     Proof. vm_compute. reflexivity. Qed.
   2026-12-18-class runs (p539i series, logs lost): no completion.
   2026-12-19 rerun (timeout 900 s): rc=124, no completion.  vm_compute
   cannot drive the observation-cofix bind chains of a concrete-fuel net.

   CANCELLED - spine at fuel 7 plain peel: the 2026-12-18 1800 s attempt was
   killed by the session-server restart mid-run and was NOT re-run; the chain
   architecture (p539a) supersedes it at ms-class. *)
Example heavy_peel_transcripts : True.
Proof. split. Qed.

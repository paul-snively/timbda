# Verse-team questions ledger (docs/VERSE-QUESTIONS.md)

Questions owed to the Verse team, opened by PLAN decision 23 (2026-12-16).  Each entry is
answer-shaped: what we measured, what we adopted in the meantime, and what their answer would
change.  Sending them is a human-channel task (the anchors: the forthcoming denotational-semantics
paper - PLAN § 8 watch-items; the issue-thread traffic on paul-snively/timbda).  A standing
answer updates this file and the decision it feeds; nothing here blocks a gate.

## Q-001 · `dotdot` arity mode (feeds DEV-21, ruled named divergence by decision 23)

Measured at the pinned oracle (`verse-semantics` at `d0eababf`, probe p532 19/19 green): the
printed rule enumerates with CHOICE bars - `dotdot[ki1, ki2] ⟶ ki1 | (ki1+1) | … | ki2` (line 459,
glyph-verified) - and the oracle flattens multi-result enumeration: `all{1..3}` → flat
`array{1,2,3}`.  Our kernel materialises ONE tuple value (`PDotDot → PRes (VTup (map VInt
(seq_z a b)))`, `seq_z` inclusive on `hi`, empty when `lo > hi`) - pinned by `prim_dotdot_range`,
KernelTest.v, and the corpus.  Ruled meanwhile (decision 23): the tuple stands as a NAMED
kernel-side divergence with a lowering-boundary conversion where external programs arrive.

Asked:
1. Is the flattened choice enumeration (`ki1 | … | ki2`, ordered `⧳m` per SCHOICE line 1073) the
   intended denotation of `..` in Timbda-0 programs - i.e., must a conforming implementation make
   the individual integers selectable candidates, not one tuple?
2. If enumeration is intended: any intended bound on the eager span (our corner: an eager
   materialisation owes a magnitude/span bound - we plan a verifier-side bound, DEV-20 family)?
3. Is a lowering-boundary conversion (kernel tuple → printed-side enumeration at the language
   boundary) an acceptable conformance shape, or must the choice exist at rewrite level?

What their answer changes: an affirmative to (1) without (3)'s tolerance forces the re-materialisation
shape we refused (decision 23 (c)) - it would then be re- opened with the operator problem solved
(an ORDERED carrier, not bag `br2`), not before.  An approval of (3) closes DEV-21 at the boundary.

## Q-002 · selection-boundary arm order (feeds the ordered-phrasing ruling, decision 23 (b))

Measured at the pinned oracle with `:set match-first` (probe p532): arm order is observable -
`one{1|(1/0)}` = `1` while `one{(1/0)|1}` = stuck.  Our kernel's choice semantics is
determinacy-certified: a value over a stuck arm yields the value at EITHER arm order (the arbiter
contract of decision 17, pinned as `c_choice_forced_value` / `c_choice_forced_flip`), and its
candidate algebra collapses branch order (`Br2_Commut_W`).  This difference is recorded, not hidden
(decision 17; RULES-AUDIT § 4 follow-up: "a commutativity witness no bag corpus can express").

Asked:
1. In the source language, is `|` at a selection boundary match-first (ordered: left arm first,
   order load-bearing as SCHOICE's `⧳m` mapping suggests) or determinacy-based (arm order
   irrelevant when exactly one arm is determinate)?
2. If match-first is the conformance semantics: should the kernel's arbiter spec (decision 18's
   pinned node) grow an ordered-certification mode at M4/M5, or is our determinacy reading a
   sanctioned Timbda-0 subset for unobserved contexts?

What their answer changes: (1) match-first without (2)'s subset sanction moves ordered
certification from "printed-side record" to a kernel obligation at the arbiter extension point -
the first lane that needs the ordered-side equivalence, and the trigger to build or import it
ctrees-side.

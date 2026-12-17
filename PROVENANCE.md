# Provenance

How this repository was made, who did what, and what each check covers. Times are UTC.

**Terms.** ETP is the [Equational Theories Project](https://github.com/teorth/equational_theories), led by Terence Tao. The HN law is the Higman–Neumann law, ETP's Equation42323216. Each law has two directions, law ⇒ HN and HN ⇒ law. Vampire and Prover9 are automated theorem provers. Their proofs (certificates) are lists of inference steps, which ETP's translator turns into Lean tactics for Lean to check. Lean stops a proof that does too much work, counted in "heartbeats". A line `set_option maxHeartbeats 1500000 in` directly above a theorem raises that work limit for that theorem only. 46 long proofs carry such a line.

## Roles

| Who | Role |
| --- | --- |
| Hristian Ignev (author) | Chose the project, directed the AI agents, decided what to check and what to publish |
| OpenAI Codex (cloud agent) | Built the law inventory, ran Vampire and Prover9, turned their certificates into Lean through ETP's translator, wrote the remaining Lean proofs and the check scripts, ran `check.sh` |
| Claude (Anthropic) | Checked Codex's reports against the repository, compared the law texts with ETP's data file, ran a second check with separate scripts, found the work-limit issue below, wrote the limit next to each of the 46 proofs, and helped write these documents. It did not write the proofs |
| Lean's kernel | The final judge of every proof (`leanchecker` re-checks the compiled proofs in the kernel, and Lean4Lean is a second, separate implementation of the kernel) |

No mathematician has reviewed the proofs yet.

## Timeline

- **2026-12-16.** On the Lean Zulip, Bruno Le Floch suggested formalizing all `HN-equivalent` and `finite-equivalent` laws in Lean.
- **2026-12-16, 15:56–16:44.** First Codex run: inventory of all 213 laws in ETP's data file, then 385 of the 400 directions (two for each of the 200 laws in scope). The 15 directions left open had each had about one minute of prover time.
- **2026-12-16, 17:20–21:50.** Continuation of the Codex run. Codex mapped the open laws by family (laws whose ETP numbers share their first digits and a shape) and used three routes: chaining through laws already proved, certificates and settings published in the ETP discussion on the Lean Zulip (see [CREDITS.md](CREDITS.md)), and small intermediate targets. Result: 400 of 400. There was a pause of about 3.5 hours for a usage limit.
- **2026-12-16, 21:50–21:57.** `check.sh` passed from a fresh clone ([log](verification/cloud-run-2026-12-16.log)).
- **2026-12-17, 06:59–07:15.** Second check, by Claude with separate scripts. With ETP's normal settings the build stopped at the first proof that went over Lean's work limit (in `Batch20.lean`). The cause: an earlier version passed this limit from Codex's check scripts instead of writing it next to each proof, so ETP's normal build stopped on one proof. With the same limit passed from the scripts, every check passed.
- **2026-12-17, 07:47–08:03.** The limit was then written next to each of the 46 proofs, as a scoped `set_option maxHeartbeats 1500000 in` line directly above the theorem, and the patch was regenerated (it differs only by these lines). The scripts now allow only scoped work-limit lines (`maxHeartbeats` or `maxRecDepth`) directly above a theorem, and no other option. The second check then passed with ETP's normal settings, including Lean4Lean ([log](verification/second-check-2026-12-17.log)).
- **2026-12-17, 08:54–09:03.** `check.sh` from this repository passed end to end on these exact files ([log](verification/check-sh-2026-12-17.log)). A first attempt, run from a Windows drive, stopped only because every file there looks executable, so the patch's file-mode lines differed.

The working history (search logs, certificates and failed attempts) is kept in a private repository. This public repository started from a single commit of the checked files. Later commits change documents only.

## Limits

- The kernel checks that each proof proves its theorem as written. That the theorems state ETP's laws rests on the separate statement checks (law texts against ETP's data file, ETP's numbering script, theorem forms). No check covers the prose in these documents.
- ETP's definitions and library, and Mathlib, are trusted as built.
- The classes themselves come from ETP. This work adds proofs, not new results.

# Provenance

How this repository was made, who did what, and what each check covers. Times are UTC.

## Roles

| Who | Role |
| --- | --- |
| Hristian Ignev (author) | Chose the project, directed the AI agents, decided what to check and what to publish |
| OpenAI Codex (cloud agent) | Built the law inventory, ran Vampire and Prover9, turned their certificates into Lean through ETP's translator, wrote the remaining Lean proofs and the check scripts, ran `check.sh` |
| Claude (Anthropic) | Checked Codex's reports against the repository, compared the law texts with ETP's data file, ran a second check with separate scripts, found the work-limit issue below and restored the 46 lines, and helped write these documents. It did not write the proofs |
| Lean's kernel | The final judge of every proof (`leanchecker`, and Lean4Lean as a second implementation) |

No mathematician has reviewed the proofs yet.

## Timeline

- **2026-12-16.** On the Lean Zulip, Bruno Le Floch suggested formalizing all `HN-equivalent` and `finite-equivalent` laws in Lean.
- **2026-12-16, 15:56–16:44.** First Codex run: inventory of all 213 laws, then 385 of 400 directions. The 15 open directions each had about one minute of prover time.
- **2026-12-16, 17:20–21:50.** Continuation: a map of the open laws by family, chaining through laws already proved, published certificates and settings from the ETP discussion (see [CREDITS.md](CREDITS.md)), and small intermediate targets. Result: 400 of 400. There was a pause of about 3.5 hours for a usage limit.
- **2026-12-16, 21:50–21:57.** `check.sh` passed from a fresh clone.
- **2026-12-17, 06:59–07:15.** Second check, with separate scripts. With ETP's normal settings the build stopped at the first proof that ran out of heartbeats (in `Batch20.lean`). The cause: 46 scoped `maxHeartbeats` lines had been removed earlier under a no-options rule, and Codex's scripts passed the budget globally instead. With the same global budget, every check passed.
- **2026-12-17, 07:47–08:03.** All 46 scoped lines were restored above the theorems that had carried them, and the patch was regenerated (it differs only by these lines). The scripts now allow exactly this form and nothing else. The second check then passed with ETP's normal settings, including Lean4Lean.
- **2026-12-17, 08:54–09:03.** `check.sh` from this repository passed end to end on these exact files ([log](verification/check-sh-2026-12-17.log)). A first attempt, run from a Windows drive, stopped only because every file there looks executable, so the patch's file-mode lines differed.

The working history (search logs, certificates and failed attempts) is kept in a private repository. This public repository starts from a single commit of the checked files.

## Limits

- The kernel checks that each proof proves its theorem as written. That the theorems state ETP's laws rests on the separate statement checks (law texts against ETP's data file, ETP's numbering script, theorem forms). No check covers the prose in these documents.
- ETP's definitions and library, and Mathlib, are trusted as built.
- The classes themselves come from ETP; this work adds proofs, not new results.

# Verification logs

Three runs, newest first. Each passed. "Case modules" in the logs means the 49 Lean files in `lean/`.

| Log | What ran | Files covered | Result |
| --- | --- | --- | --- |
| [check-sh-2026-12-17.log](check-sh-2026-12-17.log) | This repository's `check.sh`, end to end, on 2026-12-17 (08:54–09:03 UTC), from a copy on a Linux file system with ETP and Mathlib already built | The files in this repository. The SHA-256 of `patches/lean.diff`, `2082e416…681ec1`, is printed at the top of the log | Exit code 0. Every step in the README passed: the scan (46 work-limit lines, nothing else), 199 law texts, 213/213 law numbers with SymPy 1.14.0, Vampire 5.1.2 checksum, the regenerated `Replay.lean`, a clean build of the 49 files with warnings as errors, 399 theorem statements (398 directions plus the one trivial theorem), the axiom audit, the patch identical to the files, and `leanchecker` on all 49 files. Its lines "HN-equivalent: 358 proved" and "finite-equivalent: 42 proved" count PROGRESS.csv rows, including the 2 trivial rows |
| [second-check-2026-12-17.log](second-check-2026-12-17.log) | A separate script written by a different agent (not `check.sh`), on a different machine from the cloud run, on 2026-12-17, taking 15 min 14 s. The script is not part of this repository. The log lists each step | The same files. A reverse-apply check matched `patches/lean.diff` to them | The patch adds new files only. The scan found the 46 work-limit lines and nothing else. The 49 files built with ETP's normal settings and 0 warnings. All 400 rows were restated in ETP's form and proved by these theorems (log line `restated=400 theorems=398`). 396 of the 398 theorems use only the three standard axioms, and 2 use none (`Equation102744082_implies_Equation42323216` and `Equation163863870_implies_Equation42323216`). `leanchecker` passed on all 49 files. Lean4Lean `--exact` checked 1,285 declarations in 13 batches |
| [cloud-run-2026-12-16.log](cloud-run-2026-12-16.log) | An earlier version of `check.sh`, in the cloud environment where the proofs were written, on 2026-12-16. Its first line is a commit of the author's private working repository | The 49 files as they were before the 46 work-limit lines were added. That run gave the same limit, 1,500,000 heartbeats, to every file from the command line (according to PROVENANCE.md; the log does not show it) | Every check passed, as in the first row. Its "Policy scan" line comes from the earlier scan, before work-limit lines were allowed |

The only difference between the files of the 2026-12-16 run and the files here is those 46 lines, `set_option maxHeartbeats 1500000 in`, each directly above a theorem.

The two 2026-12-17 logs write a local user name as `/home/<user>`. Nothing else in the logs was edited.

`leanchecker` and Lean4Lean re-check the declarations of the 49 Lean files. ETP and Mathlib come from their own builds and are trusted as built.

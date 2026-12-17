# Higman–Neumann laws in Lean: all equivalent and finite-equivalent laws

A magma is a set with one binary operation `◇`. The Higman–Neumann law, ETP's `Equation42323216`, defines group division: its nonempty models are exactly the groups with `x ◇ y = x·y⁻¹`. Section 10 of the Equational Theories Project (ETP) paper searched all laws of order at most 8 for single laws that define group division in the same way. ETP's data file lists 179 laws as `HN-equivalent` (the Higman–Neumann law itself among them), 21 as `finite-equivalent`, and 13 as `unknown-candidate`. [ETP data file at the pinned commit](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/data/Higman-Neumann.json) · [ETP paper, §10](https://arxiv.org/abs/2512.07087)

This repository gives Lean 4 proofs for the first two classes, inside ETP. Bruno Le Floch suggested the project on the Lean Zulip (#Equational, December 2026). **It contains no new mathematics:** ETP's contributors established these classes; this adds machine-checked proofs. It does not address whether the `finite-equivalent` laws fail on some infinite magma.

## What is proved

| Laws | Proved in Lean | Directions |
| --- | --- | ---: |
| 178 `HN-equivalent` laws other than the Higman–Neumann law | Each is equivalent to `Equation42323216` on all magmas | 356 |
| 21 `finite-equivalent` laws | Each implies `Equation42323216` on finite magmas; the converse holds on all magmas | 42 |
| The Higman–Neumann law itself | One reflexive theorem (`Iff.rfl`) serves both directions | 2 |

The 398 directional theorems have ETP's form, for example `theorem HNAllLaws.Equation71557731_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation71557731 G) : Equation42323216 G`, with `[Finite G]` added only for the 21 finite directions. They use ETP's own `Magma` and `Equation42323216`; the 199 new laws are declared with ETP's `equation` command, and their texts are identical to ETP's data file. [STATEMENT-CHECK.md](STATEMENT-CHECK.md) explains how the statements were checked. [PROGRESS.csv](PROGRESS.csv) lists each direction with its method, the prover's search time in seconds (0 when no prover search was used) and its file.

## Check it yourself

On Linux x86-64 with elan, git, Python 3.10 or later with SymPy, curl, unzip and sha256sum:

```sh
bash check.sh --cache
```

`check.sh` fetches ETP at commit `6f6814bdea928079dafad061ee84ca65c7746791` (Lean 4.29.1). With `--cache` it downloads Mathlib's prebuilt files, which is only needed the first time. It downloads Vampire 5.1.2, checks its SHA-256, and replays one Vampire proof through ETP's translator. It then:

- scans every Lean file and every line the patch adds for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `skipKernelTC` and any `set_option` other than a scoped work limit;
- checks the 199 law texts and all 213 ETP IDs;
- builds the 49 modules from a clean directory with warnings as errors;
- checks each theorem's statement and audits its axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed);
- replays every case declaration through Lean's kernel with `leanchecker`.

The work directory is `../hn-all-laws-work`, or set `HN_WORK_DIR`.

On Windows, run it inside WSL from the Linux file system, not from a Windows drive under `/mnt/c`. There every file looks executable, and the patch comparison then fails on file modes alone. On 2026-12-17 the whole run took about 9 minutes, with ETP and Mathlib already built.

Only scoped work-limit settings (`maxHeartbeats`, `maxRecDepth`), each directly above a theorem, are allowed. The files use 46 lines `set_option maxHeartbeats 1500000 in` and no other option. A work limit can only make a build fail; it cannot make Lean accept a proof. The scan does not look for macros. The one macro, `normalize_ward` in `lean/Ward.lean`, abbreviates a `simp only` call. The axiom audit and the kernel replay cover anything a macro could hide.

## What has been checked, and what has not

- **Proofs:** Lean's kernel checked that each proof proves its theorem as written.
- **Statements:** these are separate from the proofs. They were checked by comparing the law texts with ETP's data file, running ETP's numbering script, and checking each theorem's form against ETP's definitions.
- **Runs that passed** (details in [verification/](verification/README.md)):
  - `check.sh` from this repository, end to end on these exact files (2026-12-17).
  - An earlier version of `check.sh`, in the cloud environment where the proofs were written, on the files just before the 46 work-limit lines were restored.
  - A second check of the final files by a different agent, with separate scripts: a build with ETP's normal settings, every direction restated in ETP's form, the axiom audit, `leanchecker`, and Lean4Lean (a second implementation of Lean's kernel) on 1,285 declarations. That agent did not write the proofs, but it did restore the 46 lines and help write these documents.
- **Not covered:** ETP's own definitions and library, and Mathlib, are trusted as built.
- **No mathematician has reviewed these proofs yet.** Please check before trusting them, and report problems as GitHub issues.

The SHA-256 of `patches/lean.diff` is `2082e416ff95d929b8a3147c7ea31c75a086c959872f1df4e12b53b39b681ec1`.

## Credits and how this was made

The classifications are the work of ETP's contributors. The proofs also draw directly on:

- José Brox's published Prover9 certificates and settings;
- Vlad Tsyrklevich's archived finite-search inputs;
- the ETP paper;
- ETP's Vampire-to-Lean translator and superposition tactics.

[CREDITS.md](CREDITS.md) gives the source of every borrowed step.

OpenAI Codex searched for the proofs (with Vampire and Prover9) and formalized them, under the author's direction. Claude (Anthropic) checked them with separate scripts and helped write these documents. [PROVENANCE.md](PROVENANCE.md)

## Files

| Path | Contents |
| --- | --- |
| `lean/Laws.lean` | The 199 law declarations |
| `lean/Ward.lean`, `PairedGroup.lean`, `Middle.lean`, `SquareChains.lean` | Shared lemmas: the Ward-identity argument used for every converse, and the finite group reduction |
| `lean/Batch01`–`Batch20.lean`, `PilotA/B.lean` | Most laws, both directions, in the order they were proved |
| `lean/Recovery01`–`05.lean`, `RecoveryFinite.lean` | Laws proved in a second pass with adapted certificates |
| `lean/Forward*.lean` | The last 15 laws to be proved, one file each |
| `lean/Replay.lean` | A known ETP result, replayed to test the pipeline |
| `patches/lean.diff` | The same 49 modules as an additive patch for ETP: new files only |
| `check.sh` and the `.py` scripts | The one-command check |
| `PROGRESS.csv`, `INVENTORY.md` | Every direction, and ETP's state before this work |
| `verification/` | Logs of both checking runs |

## About the author

**Hristian Ignev.** I work in product management and am not a professional mathematician. This came out of a personal project to develop methods for solving maths problems with AI agents and checking their work in Lean. Corrections and questions are welcome as GitHub issues on this repository.

To cite this repository, use [CITATION.cff](CITATION.cff). License: Apache 2.0, the same as ETP ([LICENSE](LICENSE)).

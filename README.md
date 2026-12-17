# Lean proofs for the Higman–Neumann laws of the Equational Theories Project

This repository gives Lean 4 proofs for every law that the Equational Theories Project lists as defining group division, either on all magmas or on finite magmas: 178 laws plus the Higman–Neumann law itself, and 21 laws for finite magmas. **It contains no new mathematics.** The project's contributors established these classifications. This repository adds machine-checked proofs of them. No mathematician has reviewed these proofs yet.

## Background, for readers new to the project

- **Magmas and laws.** A magma is a set with one binary operation, written `◇`. A law is an equation that must hold for all values of its variables, for example `x ◇ x = y ◇ y`. Law A *implies* law B when every magma satisfying A also satisfies B. The *order* of a law is the number of `◇` it contains.
- **ETP.** The [Equational Theories Project](https://github.com/teorth/equational_theories), led by Terence Tao, numbers every law by a fixed enumeration. In Lean, law number N is `EquationN`, defined in ETP's own files. Its paper is [arXiv:2512.07087](https://arxiv.org/abs/2512.07087).
- **The Higman–Neumann (HN) law.** ETP's `Equation42323216`, `x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))`, found by Higman and Neumann in 1952. Its nonempty models are exactly the groups with `x ◇ y = x·y⁻¹` ("group division").
- **ETP's list.** Section 10 of the paper searched all laws of order at most 8 for single laws that define group division in the same way. Its data file, [`data/Higman-Neumann.json`](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/data/Higman-Neumann.json), puts each surviving law in one class:
  - `HN-equivalent`: equivalent to the HN law on all magmas. There are 179, the HN law among them.
  - `finite-equivalent`: equivalent to the HN law on finite magmas. There are 21.
  - `unknown-candidate`: not settled even on finite magmas. There are 13, outside this repository's scope.
- **"Inside ETP".** The Lean files use ETP's definitions and tools. They are added as new files to a copy of ETP at one fixed ("pinned") commit, `6f6814bdea928079dafad061ee84ca65c7746791`, and do not compile on their own.
- Bruno Le Floch suggested this project in ETP's channel on the Lean Zulip chat ([#Equational](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational), December 2026).

## What is proved

Each law needs two *directions*: law ⇒ HN and HN ⇒ law.

| Laws | Proved in Lean | Directions |
| --- | --- | ---: |
| 178 `HN-equivalent` laws other than the HN law | Each is equivalent to the HN law on all magmas | 356 |
| 21 `finite-equivalent` laws | Each implies the HN law on finite magmas, and the HN law implies each of them on all magmas | 42 |
| The HN law itself | Trivial: one theorem (`Iff.rfl`) covers both directions | 2 |

That makes 400 rows in [PROGRESS.csv](PROGRESS.csv): 398 theorems for the 398 non-trivial directions, plus the one trivial theorem. Every theorem uses ETP's own definitions and has ETP's form, for example:

```lean
theorem HNAllLaws.Equation71557731_implies_Equation42323216 (G : Type*) [Magma G]
    (h : Equation71557731 G) : Equation42323216 G
```

`[Finite G]` is added only for the 21 finite directions. The 199 new laws are declared in [lean/Laws.lean](lean/Laws.lean) with ETP's `equation` command, and their texts are identical to ETP's data file. [STATEMENT-CHECK.md](STATEMENT-CHECK.md) explains how the statements were checked.

## How the proofs work

- **HN ⇒ law (199 theorems, one shared method).** From the HN law, [lean/Ward.lean](lean/Ward.lean) builds an element `e` with `a ◇ e = a`, `a ◇ a = e` and `(a ◇ c) ◇ (b ◇ c) = a ◇ b` for all `a, b, c`. This is Ward's characterization of group division. With it, each law becomes an identity between group words, which a `simp` call proves. The proof of `a ◇ e = a` uses [lean/Replay.lean](lean/Replay.lean) (HN ⇒ ETP's `Equation11`, `x = x ◇ (y ◇ y)`).
- **Law ⇒ HN, mostly by automated provers.** Vampire 5.1.2, and Prover9 for a few laws, search for a proof by contradiction. Their output, a *certificate*, is a list of inference steps. The main step, *superposition*, rewrites one equation inside another. The provers are not trusted. ETP's translator, run through [replay_vampire.py](replay_vampire.py), which also handles certificates that name subterms with new constants, turns each step into a Lean tactic (`superpose`, `resolve`, `subsumption` from ETP). Lean then checks every step.
- **Finite magmas.** On a finite magma, a map `x ↦ a ◇ x` (or `x ↦ x ◇ a`) that is one-to-one or onto is a bijection. The finite proofs first establish such facts, sometimes from a short prover certificate. They then give them to the prover as extra hypotheses, or finish with group algebra ([lean/PairedGroup.lean](lean/PairedGroup.lean)).
- **Stepping stones.** Some proofs pass through an intermediate law: ETP's `Equation40` (`x ◇ x = y ◇ y`), `Equation11`, or an HN-equivalent law already proved (73300470 or 105882220). The rest of that proof is then reused.

### Reading the `method` column of PROGRESS.csv

| Words in `method` | Meaning |
| --- | --- |
| Ward group word reduction | HN ⇒ law, as described above |
| Vampire default / casc / lpo, ETP Lean replay | Vampire with its default settings, its competition mode (CASC) or the LPO term ordering, then the certificate translated into Lean |
| via Equation40 / Equation11, intermediate Equations | Through that intermediate law |
| chain to / through Equation73300470 or 105882220 | First proves the law implies that HN-equivalent law, then uses its proof |
| ground term definitions | The certificate names subterms with new constants, which become local definitions in Lean |
| AVATAR, unit Avatar aliases, without AVATAR | AVATAR is Vampire's clause-splitting technique. The translation handles simple split clauses, and some runs turned it off so the certificate could be replayed |
| finite translation / bijective translations / square-row, diagonal cancellation / translation surjectivity / finite Ward algebra | The finite-magma arguments described above |
| idempotent | An element `a` with `a ◇ a = a`, found first and then used |
| Prover9 …, José Brox …, Brox's published settings | Prover9 proofs replayed with ETP's tactics (see [CREDITS.md](CREDITS.md)) |
| Variable specialization to … 90209038 | Substituting variables turns the law into law 90209038, whose proof is reused |
| reflexivity | The HN law itself |

The `seconds` column is the prover's search time. It is 0 when no prover search was used.

## Check it yourself

On Linux x86-64 with elan, git, Python 3.10 or later with SymPy, curl, unzip and sha256sum:

```sh
bash check.sh --cache
```

What `check.sh` does, in order:

1. It gets ETP at the pinned commit (Lean 4.29.1) in its work directory. `--cache` downloads Mathlib's prebuilt files, which is only needed the first time. The work directory is `../hn-all-laws-work`, or set `HN_WORK_DIR`. To use an existing ETP copy instead, set `ETP_DIR`: it must be a clean checkout of the pinned commit on a branch named `codex/hn-all-laws`, the name `check.sh` gives its own copy.
2. [source_policy.py](source_policy.py) scans every Lean file and every line the patch adds. It rejects these words:
   - `sorry` and `admit`, which mark unfinished proofs;
   - `axiom`, which adds an assumption;
   - `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` and `skipKernelTC`, which would trust compiled code or skip Lean's final checker;
   - any `set_option` other than a work limit (see below).
3. [generate_laws.py](generate_laws.py) checks the 199 law texts against ETP's data file, and checks all 213 law numbers with ETP's numbering script, which needs SymPy.
4. It downloads Vampire 5.1.2 and checks its SHA-256. [replay_vampire.py](replay_vampire.py) then regenerates `lean/Replay.lean` from the problem file [replay.p](replay.p) and compares the two, to show the prover-to-Lean pipeline works.
5. [audit.py](audit.py) builds the 49 Lean files from an empty directory, with warnings treated as errors, and checks which axioms each theorem uses. Only `propext`, `Classical.choice` and `Quot.sound` are allowed: Lean's three standard axioms, which ordinary Lean mathematics uses.
6. [verify_statements.py](verify_statements.py) checks each theorem's statement against the form above, and checks that `patches/lean.diff` contains exactly the Lean files.
7. [kernel_replay.py](kernel_replay.py) re-checks every declaration of the 49 files with Lean's kernel (`leanchecker`).

On Windows, run it inside WSL from the Linux file system, not from a Windows drive under `/mnt/c`. There every file looks executable, and step 6 then fails on file modes alone. On 2026-12-17 the whole run took about 9 minutes, with ETP and Mathlib already built.

**Work limits.** Lean stops a proof that does too much work, counted in "heartbeats". 46 proofs that need more than Lean's default amount of work carry the line `set_option maxHeartbeats 1500000 in` directly above the theorem. A work limit can only make a build fail. It cannot make Lean accept a proof. No other option is set.

**The one macro.** `normalize_ward` in `lean/Ward.lean` abbreviates a `simp only` call. The axiom audit and the kernel replay would catch anything a macro could hide in a proof. Statements are checked separately (step 6).

## What has been checked, and what has not

- **Proofs:** Lean's kernel checked that each proof proves its theorem as written.
- **Statements:** these are separate from the proofs. They were checked by comparing the law texts with ETP's data file, by ETP's numbering script, and by the theorem forms in step 6.
- **Three runs passed** (details in [verification/](verification/README.md)):
  1. This repository's `check.sh`, end to end on these files (2026-12-17).
  2. A second check by a different agent with separate scripts (2026-12-17). It built the files with ETP's normal settings, restated every direction in ETP's form, audited the axioms, ran `leanchecker`, and ran Lean4Lean, a second implementation of Lean's kernel, on 1,285 declarations. That agent did not write the proofs, but it did add the 46 work-limit lines and helped write these documents. Its script is not part of this repository. Its log lists every step.
  3. An earlier version of `check.sh`, in the cloud environment where the proofs were written, on the files as they were before the 46 work-limit lines were added (2026-12-16).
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

OpenAI Codex searched for the proofs (with Vampire and Prover9) and wrote the Lean, under the author's direction. Claude (Anthropic) checked them with separate scripts and helped write these documents. [PROVENANCE.md](PROVENANCE.md) gives the timeline and who did what.

## Files

| Path | Contents |
| --- | --- |
| `lean/` | **The Lean proofs: 49 files.** Start with `Laws.lean` (the 199 laws) and `Ward.lean` (the shared HN ⇒ law method) |
| `lean/Batch01.lean`–`Batch20.lean`, `PilotA.lean`, `PilotB.lean` | Both directions for most laws, mainly from Vampire certificates |
| `lean/Recovery01.lean`–`Recovery05.lean`, `RecoveryFinite.lean` | Law ⇒ HN for laws whose certificates needed an intermediate law or adapted translation |
| `lean/Forward*.lean` | Law ⇒ HN for the 15 laws that needed the most work, one file each |
| `lean/PairedGroup.lean`, `Middle.lean`, `SquareChains.lean` | Shared lemmas for the finite proofs and those 15 laws |
| `lean/Replay.lean` | HN ⇒ `Equation11`, regenerated by `check.sh` from `replay.p`, and used by `Ward.lean` |
| `patches/lean.diff` | The same 49 files as an additive patch for ETP: new files only, no ETP file changed |
| `PROGRESS.csv` | Every direction: law, direction, status, method, prover seconds, Lean file |
| `INVENTORY.md` | All 213 laws in ETP's data file, with what ETP had in Lean before this work |
| `STATEMENT-CHECK.md`, `CREDITS.md`, `PROVENANCE.md` | How the statements were checked, whose work was used, who did what |
| `check.sh` and the `.py` scripts, `replay.p` | The one-command check, step by step above |
| `verification/` | Logs of the three runs |
| `CITATION.cff`, `LICENSE` | How to cite, and the Apache 2.0 licence (the same as ETP's) |

## About the author

**Hristian Ignev.** I work in product management and am not a professional mathematician. This came out of a personal project to develop methods for solving maths problems with AI agents and checking their work in Lean. Corrections and questions are welcome as GitHub issues on this repository.

To cite this repository, use [CITATION.cff](CITATION.cff).

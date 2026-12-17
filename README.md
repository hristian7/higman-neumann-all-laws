# Lean proofs for the Higman–Neumann laws of the Equational Theories Project

This repository gives Lean 4 proofs for every law that the Equational Theories Project lists as defining group division, either on all magmas or on finite magmas: 178 laws plus the Higman–Neumann law itself, and 21 laws for finite magmas. **It contains no new mathematics.** The project's contributors established these classifications. This repository adds machine-checked proofs of them. No mathematician has reviewed these proofs yet.

## Background, for readers new to the project

- **Magmas and laws.** A magma is a set with one binary operation, written `◇`. A law is an equation that must hold for all values of its variables, for example `x ◇ x = y ◇ y`. Law A *implies* law B when every magma satisfying A also satisfies B. The *order* of a law is the number of `◇` it contains.
- **ETP.** The [Equational Theories Project](https://github.com/teorth/equational_theories), led by Terence Tao, numbers every law by a fixed enumeration. In Lean, law number N is `EquationN`, defined in ETP's own files. Its paper is [arXiv:2512.07087](https://arxiv.org/abs/2512.07087).
- **The Higman–Neumann (HN) law.** ETP's `Equation42323216`, `x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))`, found by Higman and Neumann in 1952. Its nonempty models are exactly the groups with `x ◇ y = x·y⁻¹` ("group division").
- **ETP's list.** Section 10 of the paper ([`paper/higman.tex`](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/paper/higman.tex)) searched all laws of order at most 8 for single laws that define group division in the same way. Its data file, [`data/Higman-Neumann.json`](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/data/Higman-Neumann.json), puts each law the search kept in one class:
  - `HN-equivalent`: equivalent to the HN law on all magmas. There are 179, the HN law among them.
  - `finite-equivalent`: equivalent to the HN law on finite magmas. There are 21.
  - `unknown-candidate`: not settled even on finite magmas. There are 13, outside this repository's scope.
- **Lean and Mathlib.** Lean 4 is a proof assistant. Its small trusted core, the *kernel*, checks every proof. Mathlib is Lean's main mathematics library, which ETP uses.
- **Built on ETP.** The Lean files use ETP's definitions and tools. They go into ETP's folder `equational_theories/HNAllLaws/`, as new files added to a copy of ETP at one fixed ("pinned") commit, `6f6814bdea928079dafad061ee84ca65c7746791`. They do not compile on their own.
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

- **HN ⇒ law (199 theorems, one shared method).** From the HN law and any element of the magma, [lean/Ward.lean](lean/Ward.lean) builds an element `e` with `a ◇ e = a`, `a ◇ a = e` and `(a ◇ c) ◇ (b ◇ c) = a ◇ b` for all `a, b, c`. This is Ward's characterization of group division (M. Ward, Trans. Amer. Math. Soc. 32, 1930). With it, each law becomes an identity between group words, which a `simp` call proves. The proof of `a ◇ e = a` uses [lean/Replay.lean](lean/Replay.lean) (HN ⇒ ETP's `Equation11`, `x = x ◇ (y ◇ y)`).
- **Law ⇒ HN, mostly by automated provers.** Vampire 5.1.2, and Prover9 for a few laws, search for a proof by contradiction. Their output, a *certificate*, is a list of inference steps. The main step, *superposition*, rewrites one equation inside another. The provers are not trusted. ETP's *translator* turns each step into Lean tactics (`superpose` and `subsumption` from ETP), and Lean checks every step. [replay_vampire.py](replay_vampire.py) runs that translator and also handles certificates that name subterms with new constants. The certificates and the scripts that ran the searches are not published here: `replay_vampire.py` reproduces one example (step 4 of the check), and the Lean files themselves are the evidence.
- **Finite magmas.** The maps `x ↦ a ◇ x` and `x ↦ x ◇ a` are called *translations*. On a finite magma, a translation that is one-to-one or onto is a bijection. The finite proofs first establish such facts, sometimes from a short prover certificate. They then give them to the prover as extra hypotheses, or finish with group algebra ([lean/PairedGroup.lean](lean/PairedGroup.lean)).
- **Stepping stones.** Some proofs pass through an intermediate law: ETP's `Equation40` (`x ◇ x = y ◇ y`), `Equation11`, or an HN-equivalent law already proved (73300470 or 105882220). The rest of that proof is then reused.
- **Written directly in Lean.** Some proofs were written directly in Lean by the AI agent, guided by prover output, instead of being translated step by step: `lean/Ward.lean`, `PairedGroup.lean`, `Middle.lean`, `SquareChains.lean`, and parts of the `Forward*.lean` files (for example `Forward90206751.lean`, `Forward90209038.lean` and `Forward90214894.lean`). A reviewer may want to start there.

### Reading the `method` column of PROGRESS.csv

| Words in `method` | Meaning |
| --- | --- |
| Ward group word reduction | HN ⇒ law, as described above |
| Vampire default / casc / lpo, ETP Lean replay | Vampire with its default settings, its competition mode (CASC) or the lexicographic path ordering (LPO, a way of ordering terms), then the certificate translated into Lean |
| via Equation40 / Equation11, intermediate Equations | Through that intermediate law |
| chain to / through Equation73300470 or 105882220 | First proves the law implies that HN-equivalent law, then uses its proof |
| ground term definitions | The certificate names subterms with new constants, which become local definitions in Lean |
| AVATAR, unit Avatar aliases, without AVATAR | AVATAR is Vampire's clause-splitting technique. The translator was adapted to some simple split clauses, and some runs turned AVATAR off so the certificate could be translated |
| translation, bijective translations, translation surjectivity or inverses, square-row or diagonal cancellation, square argument | Arguments about the translations `x ↦ a ◇ x` and `x ↦ x ◇ a`. On finite magmas, one-to-one or onto gives a bijection |
| Ward algebra | Group algebra using the Ward identities above |
| common squares, square certificate, short square consequence | First proves a fact about squares, such as `a ◇ a = b ◇ b` (`Equation40`) |
| Vampire-guided | Lean written directly, following steps that Vampire found, not a step-by-step translation |
| checked | Uses a law or fact already proved earlier in this repository |
| Long … direct refutation | A long Vampire run that proves law ⇒ HN directly, with no intermediate law |
| completion, Shared | Vampire finishes the last step, or a lemma is shared by several laws |
| idempotent | An element `a` with `a ◇ a = a`, found first and then used |
| Prover9 …, José Brox …, Brox's published settings | Prover9 proofs replayed with ETP's tactics. José Brox published some of these certificates and settings (see Credits below) |
| Variable specialization to … 90209038 | Substituting variables turns the law into law 90209038, whose proof is reused |
| reflexivity | The HN law itself |

The `seconds` column records prover time spent on that direction, including searches that only guided a proof written directly in Lean. It is 0 for directions proved without a prover.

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
   - any `set_option` other than a scoped work limit (see below).
3. [generate_laws.py](generate_laws.py) checks the 199 law texts against ETP's data file, and checks all 213 law numbers with ETP's numbering script, which needs SymPy.
4. It downloads Vampire 5.1.2 and checks its SHA-256. [replay_vampire.py](replay_vampire.py) then regenerates `lean/Replay.lean` from the problem file [replay.p](replay.p) and compares the two, to show the prover-to-Lean pipeline works.
5. [audit.py](audit.py) builds the 49 Lean files from an empty directory, with warnings treated as errors, and checks which axioms each theorem uses. Only `propext`, `Classical.choice` and `Quot.sound` are allowed: Lean's three standard axioms, which ordinary Lean mathematics uses.
6. [verify_statements.py](verify_statements.py) checks each theorem's statement against the form above, and checks that `patches/lean.diff` contains exactly the Lean files.
7. [kernel_replay.py](kernel_replay.py) re-checks every declaration of the 49 files with Lean's kernel (`leanchecker`).

On Windows, run it inside WSL from the Linux file system, not from a Windows drive under `/mnt/c`. There every file looks executable, and step 6 then fails on file modes alone. On 2026-12-17 the whole run took about 9 minutes, with ETP and Mathlib already built. A first run also downloads Mathlib's prebuilt files (several GB) and builds ETP, which takes longer.

To build by hand instead: in a clean ETP checkout at the pinned commit, run `git apply /path/to/patches/lean.diff`, then `lake build $(ls equational_theories/HNAllLaws/*.lean | sed 's#/#.#g; s#\.lean$##')`. The 49 modules are not imported by ETP's root file, so they must be named.

**Work limits.** Lean stops a proof that does too much work, counted in "heartbeats". The scan allows only `maxHeartbeats` or `maxRecDepth`, written as `set_option ... in` directly above a theorem. The files contain 46 such lines, all `set_option maxHeartbeats 1500000 in` above proofs that need more than Lean's default, and no other option. A work limit can only make a build fail. It cannot make Lean accept a proof.

**The one macro.** `normalize_ward` in `lean/Ward.lean` abbreviates a `simp only` call. The axiom audit and the kernel replay would catch anything a macro could hide in a proof. Statements are checked separately (step 6).

## What has been checked, and what has not

- **Proofs:** Lean's kernel checked that each proof proves its theorem as written.
- **Statements:** these are separate from the proofs. They were checked by comparing the law texts with ETP's data file, by ETP's numbering script, and by the theorem forms in step 6.
- **Three runs passed** (details in [verification/](verification/README.md)):
  1. This repository's `check.sh`, end to end on these files (2026-12-17).
  2. A second check with separate scripts (2026-12-17), by Claude, an AI agent that did not write the proofs (see [PROVENANCE.md](PROVENANCE.md)). It built the files with ETP's normal settings, restated every direction in ETP's form, audited the axioms, ran `leanchecker`, and ran Lean4Lean, a second implementation of Lean's kernel, on 1,285 declarations. The same agent added the 46 work-limit lines and helped write these documents. Its script is not part of this repository. Its log lists every step.
  3. An earlier version of `check.sh`, run on 2026-12-16 in the cloud environment of the AI agent that wrote the proofs. At that time the 46 work-limit lines were not yet in the files, and the limit was given to every file from the command line instead.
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
| `lean/Forward*.lean` | Law ⇒ HN for the 15 laws left open after the first quick prover runs, one file each |
| `lean/PairedGroup.lean`, `Middle.lean`, `SquareChains.lean` | Shared lemmas, written directly in Lean, for the finite proofs and those 15 laws |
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

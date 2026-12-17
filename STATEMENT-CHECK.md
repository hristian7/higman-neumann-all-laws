# Statement check

Lean's kernel checks that each proof proves its theorem as written. This page explains the separate check that the theorems state ETP's laws.

**Terms.** ETP is the [Equational Theories Project](https://github.com/teorth/equational_theories), led by Terence Tao. It numbers every law by a fixed enumeration, and `EquationN` is law number N. The HN law is the Higman–Neumann law, ETP's `Equation42323216`. The pinned commit is the fixed ETP commit that everything here is built and checked against. "Tracked" files are the files in ETP's git repository at that commit. ETP's data file `data/Higman-Neumann.json` (the pinned JSON) puts laws in three classes: `HN-equivalent` (equivalent to the HN law on all magmas), `finite-equivalent` (equivalent to it on finite magmas) and `unknown-candidate` (not settled even on finite magmas). Each law has two directions: forward (law ⇒ HN) and converse (HN ⇒ law).

The HN law `Equation42323216 G` comes from ETP's `equational_theories/Equations/Basic.lean` at commit `6f6814bdea928079dafad061ee84ca65c7746791`. It universally quantifies the following law over the elements of `G` with its ETP `Magma` instance.

```lean
x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))
```

`lean/Laws.lean` contains 199 additions made with ETP's `equation` command, which declares a law from its text. Before generating the file, the generator checks ETP's tracked Lean source for name collisions. `check.sh`, this repository's one-command check, compares the module byte for byte with the Lean text that the generator produces from the pinned JSON. It also computes the law numbers (IDs) with ETP's numbering script `scripts/find_equation_id.py`, which uses SymPy to compute them. All 213 IDs were verified with SymPy 1.14.0. The HN law is reused from ETP. The 13 `unknown-candidate` records are outside the proof scope.

The statement checker reads the scope from the JSON and requires exactly two rows of [PROGRESS.csv](PROGRESS.csv) per in-scope law. It asks Lean to check the following signatures for each proved direction, with `EquationN` substituted by the actual declaration. They are universe-polymorphic: they cover types `G : Type u` in every universe `u`.

| Direction | Lean statement |
| --- | --- |
| HN-equivalent forward | `∀ (G : Type u) [Magma G], EquationN G → Equation42323216 G` |
| Finite-equivalent forward | `∀ (G : Type u) [Magma G] [Finite G], EquationN G → Equation42323216 G` |
| Both classes, converse | `∀ (G : Type u) [Magma G], Equation42323216 G → EquationN G` |
| The HN law itself | `∀ (G : Type u) [Magma G], Equation42323216 G ↔ Equation42323216 G` |

Lean builds the proof modules, checks their `#print axioms` output, and checks the axioms of the model equivalence lemmas, which ETP's `equation` command generates to restate each law for a given magma. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

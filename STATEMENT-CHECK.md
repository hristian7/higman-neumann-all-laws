# Statement check

The reference `Equation42323216 G` comes from ETP's `equational_theories/Equations/Basic.lean` at commit `6f6814bdea928079dafad061ee84ca65c7746791`. It universally quantifies the following law over the elements of `G` with its ETP `Magma` instance.

```lean
x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))
```

`lean/Laws.lean` contains 199 additions made with ETP's `equation` command. The generator checks the tracked Lean source for name collisions before generating the file. `check.sh` compares the module byte for byte with the rendering of the pinned JSON and computes the IDs with ETP's `scripts/find_equation_id.py`. All 213 IDs were verified with SymPy 1.14.0. The reference is reused from ETP. The 13 `unknown-candidate` records are outside the proof scope.

The statement checker reads the scope from the JSON and requires exactly two progress rows per in-scope law. It asks Lean to check these universe-polymorphic signatures for each proved direction, with `EquationN` substituted by the actual declaration.

| Direction | Lean statement |
| --- | --- |
| HN-equivalent forward | `∀ (G : Type u) [Magma G], EquationN G → Equation42323216 G` |
| Finite-equivalent forward | `∀ (G : Type u) [Magma G] [Finite G], EquationN G → Equation42323216 G` |
| Both classes, converse | `∀ (G : Type u) [Magma G], Equation42323216 G → EquationN G` |
| The reference itself | `∀ (G : Type u) [Magma G], Equation42323216 G ↔ Equation42323216 G` |

Lean builds the proof modules, checks their `#print axioms` output, and checks the axioms of the model equivalence lemmas created by the equation command. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

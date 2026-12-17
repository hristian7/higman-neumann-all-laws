# Higman–Neumann law inventory

**What this file is:** the state of ETP at the pinned commit *before this work*. "Missing" means that ETP then had no Lean declaration for that direction. What this repository proves is listed per direction in [PROGRESS.csv](PROGRESS.csv): every direction below is now proved.

**Terms.** ETP is the [Equational Theories Project](https://github.com/teorth/equational_theories), led by Terence Tao. It numbers every law by a fixed enumeration, and `EquationN` is law number N. Equation42323216 is the Higman–Neumann (HN) law, x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)). The pinned commit is ETP commit `6f6814bdea928079dafad061ee84ca65c7746791`, which everything here is built and checked against. "Tracked" source means the files in ETP's git repository at that commit. ETP's data file `data/Higman-Neumann.json` puts laws in three classes: `HN-equivalent` (equivalent to the HN law on all magmas), `finite-equivalent` (equivalent to it on finite magmas) and `unknown-candidate` (not settled even on finite magmas). The inventory covers every row of that file at the pinned commit.

Group (A) is the 179 HN-equivalent laws, the HN law itself included. Group (B) is the 21 finite-equivalent laws. The 13 unknown candidates are outside the proof scope. Both directions (law ⇒ HN and HN ⇒ law) are required in (A). In (B) only the direction toward Equation42323216 takes a finiteness hypothesis.

A search of ETP's tracked Lean source found only `equation 42323216`. For each law number N, the search looked for the name forms `equation N`, `EquationN` and `LawN`. The definition of Equation42323216 is in `equational_theories/Equations/Basic.lean`. Its self-implication is reflexive. The search found no checked forward or reverse declaration for any of the other 199 in-scope laws. This repository generates those 199 definitions from the pinned JSON, in `lean/Laws.lean`. Equation42323216 is reused from ETP. Law numbers that appear on their own in ETP's file `SmallMagmas.lean` are entries in classification lists.

`paper/higman.tex`, the Higman–Neumann section of the ETP paper, reports that the finite implication proofs were ported to Lean, without saying where. It later says that the section’s results have yet to be formalized. ETP's `data/Higman-Neumann.md` records conclusions and describes the automated-prover (ATP) proofs as absent from the data. This inventory records the declarations in the pinned checkout. The search above found no such ported declarations in ETP's tracked source at the pinned commit.

Equation48217520 is outside this repository's scope. The pinned JSON lists it as an unknown candidate. The author's separate repository for Equation 48217520 proves its finite implication toward the HN law in [`lean/HigmanNeumann48217520.lean`](https://github.com/hristian7/higman-neumann-48217520/blob/51df2c7f5e3e48e4319885d5b2cd21d18abd074c/lean/HigmanNeumann48217520.lean) and its unrestricted converse in [`lean/HigmanNeumann48217520/Reverse.lean`](https://github.com/hristian7/higman-neumann-48217520/blob/51df2c7f5e3e48e4319885d5b2cd21d18abd074c/lean/HigmanNeumann48217520/Reverse.lean).

How to read the table. "Generated in `lean/Laws.lean`" in the third column means that ETP had no declaration for the law and this repository adds one. "Absent" means that ETP had none and this repository adds none. "Toward 42323216" is law ⇒ HN, and "From 42323216" is HN ⇒ law. In "Missing (all magmas)" and "Missing (finite)", the note in brackets says whether the direction is about all magmas or only finite ones. "Reflexive, unnamed" means that the direction is HN ⇒ HN, which is reflexive, with no named declaration in ETP.

| Law | Class | Existing ETP Lean declaration | Toward 42323216 | From 42323216 |
| ---: | --- | --- | --- | --- |
| 42302852 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42302946 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42303162 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42323122 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42323216 | HN-equivalent | `equation 42323216` in `equational_theories/Equations/Basic.lean` | Reflexive, unnamed | Reflexive, unnamed |
| 42323432 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42358580 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42358644 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42358811 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42358978 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42359145 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 42359357 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44390541 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44410811 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44445959 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44446330 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44446361 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44446423 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 44446458 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 48217520 | unknown-candidate | Absent in ETP. Outside this repository's scope: its finite case and its converse are proved in the author's separate 48217520 repository | Out of scope | Out of scope |
| 48217671 | unknown-candidate | Absent | Out of scope | Out of scope |
| 48217845 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 48272890 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 48273390 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 48273536 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 48273682 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 48273989 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58075659 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58095440 | unknown-candidate | Absent | Out of scope | Out of scope |
| 58095929 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58130179 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58130628 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58131718 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58131745 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 58131773 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67953597 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 67953691 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 67953907 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67957244 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67957681 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67957848 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67958015 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67958182 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 67958395 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68185686 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68189095 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68189903 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68189965 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68189996 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68190031 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68653446 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68653573 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68653719 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68653865 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 68654183 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69577454 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69580266 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69581164 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69581778 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69581832 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 69581861 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 70970200 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 70973958 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 70978107 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 70978190 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 71553983 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 71557731 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 71558182 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73169078 | unknown-candidate | Absent | Out of scope | Out of scope |
| 73169229 | unknown-candidate | Absent | Out of scope | Out of scope |
| 73169267 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73173015 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 73173204 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73179688 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73180065 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73180415 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73180442 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73180499 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73186121 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73198517 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73210913 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73231927 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73231955 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73285871 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 73287395 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73288447 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 73290663 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73292531 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 73294472 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73298835 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73299635 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 73300470 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 75621653 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 75646445 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 75667496 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 75667651 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89176740 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89177565 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 89178865 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89180041 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89182328 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89184615 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89188156 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89188210 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 89188239 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 90206751 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 90209038 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 90214894 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 90252914 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 90263396 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 90265736 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 90271271 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 90276806 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 90290863 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102398486 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102401815 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102402260 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102402594 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102402761 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102402975 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102743259 | unknown-candidate | Absent | Out of scope | Out of scope |
| 102744082 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102745815 | unknown-candidate | Absent | Out of scope | Out of scope |
| 102747350 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102749116 | unknown-candidate | Absent | Out of scope | Out of scope |
| 102751108 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102755257 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 102755340 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105877422 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 105877516 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105877732 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105881069 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105881506 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105881673 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105881840 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105882007 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 105882220 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110519688 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110520065 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110520442 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110520510 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110520844 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 110521225 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113067945 | unknown-candidate | Absent | Out of scope | Out of scope |
| 113068011 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113071354 | unknown-candidate | Absent | Out of scope | Out of scope |
| 113071420 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113072228 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113072290 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113072321 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 113072356 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121882187 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121884950 | unknown-candidate | Absent | Out of scope | Out of scope |
| 121884995 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121885893 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121886499 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121886561 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 121886596 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122350887 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122355028 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122355125 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122693826 | unknown-candidate | Absent | Out of scope | Out of scope |
| 122696042 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122697948 | unknown-candidate | Absent | Out of scope | Out of scope |
| 122699868 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122704164 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122704989 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 122705861 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 125133271 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 125133544 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 125133690 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 125134008 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 126410158 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 126413906 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 126414357 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 129416953 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 129417142 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 129420890 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 129421079 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 129427563 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 129427940 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 129428290 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 129428317 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 129428374 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147976245 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147976527 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147979351 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147979800 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147980249 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147980899 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147980911 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 147980917 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149944702 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149948457 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149948639 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149955111 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149955500 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149955907 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149955913 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 149955925 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 157254554 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 157257366 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 157258264 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 157258878 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 157258932 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 157258961 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163863870 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163867138 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163869006 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163870947 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163875310 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |
| 163876110 | finite-equivalent | Generated in `lean/Laws.lean` | Missing (finite) | Missing (all magmas) |
| 163876945 | HN-equivalent | Generated in `lean/Laws.lean` | Missing (all magmas) | Missing (all magmas) |

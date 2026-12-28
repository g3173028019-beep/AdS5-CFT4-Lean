# Scope of the CP44 source edition

[Theorem guide](Reading-guide.md) · [Module inventory](Modules.csv) · [Examples](../AdS5CFT4/Checks/README.md)

The collection covers selected models and exact implications in the AdS₅/CFT₄ correspondence. The mathematical fields, operators, boundary conditions and spectral assumptions are specified in Lean. Some physical identifications, such as the choice of response observable or of a variational model, enter as inputs. The results do not constitute a construction of the entire interacting quantum field theory.

## What is included

The public edition contains 12,836 AdS₅/CFT₄ source modules, with 1,068,969 lines excluding the root imports and examples. The project entry reaches 12,661 of them. It also uses 122 supporting AdS₄/CFT₃ modules. The additional 175 AdS₅/CFT₄ sources outside the entry include alternative derivations and working drafts. Import selected modules individually.

## Verification records

| Record in the source checkpoint | Modules in this edition |
|---|---:|
| Recorded build metadata | 5,454 |
| Historical record matching the source digest | 7,182 |
| No matching record | 200 |

These counts describe the source checkpoint before editorial changes. Of the 200 without matching records, 30 are imported directly or indirectly by the project entry and 170 are outside it. Some draft files record earlier elaboration difficulties. An old build record does not certify a new combination of dependencies.

The [inventory](Modules.csv) gives both the original record category and the SHA-256 digest of the public text. For 12,789 modules the text is unchanged. In 29 modules only comments changed. In 18 modules some identifiers were also renamed to describe the mathematical alternatives in neutral terms. No full or targeted Lean build was run during preparation of this edition. The inspection files are provided for readers to run with the pinned toolchain.

## File integrity

Run `python3 tools/check.py` from the repository root to verify the files listed in [SHA256SUMS](../SHA256SUMS). The script checks bytes only. To examine mathematical hypotheses, use [the Lean examples](../AdS5CFT4/Checks/README.md).

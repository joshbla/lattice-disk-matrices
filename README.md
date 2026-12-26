# Rank Geometry of Lattice Disk Matrices: proofs and code

Files accompanying the paper "Rank Geometry of Lattice Disk Matrices" by Joshua Blake Smith. The paper can be read online at https://joshbla.github.io/lattice-disk-matrices/.

- [`lean/`](lean) contains Lean 4 proofs of the paper's statements. Its [README](lean/README.md) explains how to check them, and [STATEMENTS.md](lean/STATEMENTS.md) maps the paper's results to their Lean proofs and notes the limits of the formalisation.
- [`check_examples.ts`](check_examples.ts) recomputes selected numerical examples and identities from the paper and stops with an error if any disagrees.
- [`generate.ts`](generate.ts) computes the data behind Figures 1-3 (written as `.dat` files next to the script) and checks the ranks at the four special centres against the closed forms.

The two scripts run with Node.js 22.18 or later, which executes TypeScript directly, and use only Node's built-in modules:

    node check_examples.ts
    node generate.ts

The same files are archived with the paper on Zenodo: https://doi.org/10.5281/zenodo.25515043

Copyright 2026 Joshua Blake Smith. Licensed under the [Apache License 2.0](LICENSE).

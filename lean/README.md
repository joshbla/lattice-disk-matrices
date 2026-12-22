# Lean verification of "Rank Geometry of Lattice Disk Matrices"

Lean 4 proofs of the statements in the paper by Joshua Blake Smith. The project uses Lean and Mathlib v4.33.1, pinned in `lean-toolchain` and `lake-manifest.json`.

To check it, install [elan](https://github.com/leanprover/elan) and run, in this folder:

    lake exe cache get
    lake build
    lake env lean AxiomCheck.lean

The first command downloads prebuilt Mathlib files; the folder grows to about 7.5 GB. One grid search (`Claims/NonInteger`) takes 12 to 14 minutes on its own and needs up to 6.6 GB of memory. The last command fails if any theorem relies on an axiom other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

- `LatticeDisk/Basic.lean` holds the definitions that every statement depends on: the disk, its indicator matrix and its rank.
- `STATEMENTS.md` lists, for each statement of the paper, the Lean theorems that prove it. All names live in the namespace `LatticeDisk`.
- Comments in the Lean files refer to statements by their LaTeX labels, which `STATEMENTS.md` matches to the numbers in the paper. Where they mention `paper/main.tex`, they mean the LaTeX source, which arXiv provides with the paper.

Some Lean proofs follow a different route from the proofs in the paper. The running-time remark in Theorem 5.1(a) is not formalised.

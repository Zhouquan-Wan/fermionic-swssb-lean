# Fermionic SWSSB in Lean

This repository formalizes Rényi-1 hopping-correlation bounds for onsite-dephased pure fermionic states in Lean.

- [`lean_renyi1/`](lean_renyi1/README.md) is a self-contained Lake project. It proves the conditional fourth-power row bound, a finite-volume bound on the largest eigenvalue of the Rényi-1 hopping matrix, and convergence of that eigenvalue divided by volume to zero at fixed positive record overlap.
- `lean_renyi2/` is reserved for a future self-contained Rényi-2 project.
- `docs/renyi1/` contains the accompanying proof note. The Lean project README identifies the results formalized here. [PDF](docs/renyi1/proof-note.pdf) · [TeX](docs/renyi1/proof-note.tex)

With Git and Elan installed, run from the repository root.

```sh
cd lean_renyi1
lake exe cache get
lake build
```

# Absence of Fermionic Strong-to-Weak Symmetry Breaking under Finite Dephasing

Lean 4 formalization of results from this paper.
The [theorem guide](docs/paper-results.md) lists the assumptions, bounds and Lean statements.

## Paper results

```lean
import FermionDephasing
open FermionDephasing

-- Onsite Rényi-1 and fidelity bounds — Theorem 1, Eqs. (4)–(5)
#check onsiteRenyi1_odd
#check onsiteRenyi1_hopping

-- Local probes and correlated Gaussian noise — Theorem S1, Eqs. (S12)–(S13)
#check generalizedRenyi1

-- Rényi-2 spectrum — Eq. (13) and Eqs. (S31)–(S33)
#check renyiTwoSpectrum

-- Gaussian Rényi-2 tails — Eq. (15), Theorem S2 and §§S3.2–S3.3
#check gaussianTail
#check gaussianCellLimit
#check gaussianRapidTail
```

## Build and verification

With Git and Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake build +FermionDephasing.Audit
```

The audit checks all seven public theorems and allows only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

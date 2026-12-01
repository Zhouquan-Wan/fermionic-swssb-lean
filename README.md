# Absence of Fermionic Strong-to-Weak Symmetry Breaking under Finite Dephasing

Lean 4 formalization accompanying the paper by Zhou-Quan Wan and Shao-Kai Jian.
`import FermionDephasing` loads the seven theorems in the `FermionDephasing` namespace.
The Rényi-1 and Rényi-2 proofs share the [occupation-basis operators](FermionDephasing/Proofs/Fock.lean)
and their [canonical anticommutation relations](FermionDephasing/Proofs/CAR.lean).

```lean
import FermionDephasing
open FermionDephasing

#check generalizedRenyi1
#check onsiteRenyi1_odd
#check onsiteRenyi1_hopping
#check renyiTwoSpectrum
#check gaussianTail
#check gaussianCellLimit
#check gaussianRapidTail
```

## Paper

The seven public theorems cover three families of results. The theorem guide gives the
manuscript location, hypotheses and conclusion of each declaration. [Paper theorem guide](docs/paper-results.md)

| Manuscript | Lean theorems |
|---|---|
| Rényi-1 and fidelity. Theorem 1, (4)–(5), and Theorem S1, (S12)–(S13) | `generalizedRenyi1` bounds the full fourth moment of each row by $C(1+\sqrt{M}\,S(\rho_0))$ and gives the corresponding normalized spectral bound for every input state. `onsiteRenyi1_odd` and `onsiteRenyi1_hopping` give the explicit constants in Theorem 1. [General theorem](FermionDephasing/GeneralizedRenyi1.lean) · [Onsite bounds](FermionDephasing/OnsiteRenyi1.lean) |
| Rényi-2 spectrum. (12), (S31), (S33) | `renyiTwoSpectrum` puts the whole complex spectrum in the real interval `[0, 2 cosh g]` and gives the sharper hopping bound. [Spectrum](FermionDephasing/OnsiteSpectrum.lean) |
| Gaussian Rényi-2 tails. (14), Theorem S2 and §§S3.2–S3.3 | `gaussianTail` gives the two-sided power law for Slater hopping, a fixed Majorana pair or the four-axis mean. `gaussianCellLimit` treats a pointwise thermodynamic limit and `gaussianRapidTail` treats faster-than-any-power decay. [Gaussian tail theorems](FermionDephasing/GaussianTail.lean) |

## Build and verification

With Git and Elan installed, run from the repository root.

```sh
lake exe cache get
lake build
lake build +FermionDephasing.Audit
```

The audit checks the seven public theorem names and their transitive axiom dependencies.
It permits `propext`, `Classical.choice` and `Quot.sound`.

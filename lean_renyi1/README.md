# Rényi-1 hopping bounds

## Definitions and assumptions

- `Config V` is `Finset (Fin V)`. A pure input is a complex amplitude vector `ψ : Config V → ℂ` with squared norm `mass ψ`. The normalized results assume `mass ψ = 1`.
- `density t ψ` has entries `ψ X * star (ψ Y) * t ^ |X △ Y|`. The parameter `t` is the overlap of the two local records. The main bounds assume `0 < t ≤ 1`.
- `root` is the positive square root of the density matrix. For the signed fermionic hopping operator `T = hop i j`, `F` is the trace norm of `root * T * root` and `P` is the real part of the trace of `root * T * root * Tᴴ`.
- `affinity K ψ i` sums the square root of the product of the two joint occupation masses at `i` over all patterns on `K`. The conditional row bounds take disjoint target and conditioning sets `J` and `K`, both excluding `i`.

## Proof map

The table maps the pure-input hopping bounds and their proof steps to declarations in the `Renyi1` namespace. [Proof note PDF](../docs/renyi1/proof-note.pdf) · [Proof note TeX](../docs/renyi1/proof-note.tex)

| Result or proof step | Lean declarations |
| --- | --- |
| Occupation anticommutation and the Pauli row bound | [`mixedCAR`, `annihCAR`, `creationCAR`, `pauli_row`, `projected_oneBody`](Renyi1/CAR.lean) |
| Environmental record identity | [`purification_gram`](Renyi1/ProductRecords.lean), [`gramSandwich`](Renyi1/Records.lean), [`F_eq_recordSum`](Renyi1/HoppingRecords.lean) |
| One-bit erasure and common-mask bound | [`localErasure`](Renyi1/Erasure.lean), [`commonMask_finset`](Renyi1/CommonMask.lean), [`physical_mask`](Renyi1/Main.lean) |
| Erasure-rate optimization and the unconditional bound | [`optimize_mask`](Renyi1/Optimization.lean), [`unconditional_fourth`](Renyi1/Main.lean) |
| Conditioning and Theorem 1 | [`conditional_row_norm`, `conditional_fourth`, `theorem_one`](Renyi1/Main.lean) |
| Entrywise comparisons | [`F_sq_le_P`, `P_le_F`](Renyi1/PhysicalCorrelation.lean), [`F_le_affinity`, `P_le_affinity`](Renyi1/Main.lean) |
| Parameter `g`, finite-set mean, and threshold count | [`row_norm_g`, `mean_correlation`, `count_correlations`](Renyi1/Corollaries.lean) |
| Largest eigenvalue bound and its vanishing ratio to volume at fixed `t` | [`spectral_bound`, `no_LRO`](Renyi1/Main.lean) |

`Renyi1.conditional_fourth` proves

```lean
t ^ 2 * ∑ j ∈ J, F t ψ i j ^ 4 ≤ 2 * Real.exp 1 * affinity K ψ i ^ 4
```

## Build and axiom audit

With Git and Elan installed, run from this directory.

```sh
lake exe cache get
lake build
lake env lean Renyi1/AxiomAudit.lean
```

The project pins Lean 4.36.0-rc1 and exact Git dependency revisions. [Toolchain](lean-toolchain) · [Manifest](lake-manifest.json)

The default build includes the audit. The last command reruns it directly. It prints the dependencies of the listed declarations and checks every public theorem in the `Renyi1` namespace against `propext`, `Classical.choice`, and `Quot.sound`. [Audit source](Renyi1/AxiomAudit.lean)

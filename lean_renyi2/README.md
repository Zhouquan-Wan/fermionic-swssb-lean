# Rényi-2 spectrum and Slater tails

This standalone Lake project formalizes `thm:general` and `thm:slatertail` from `output/finite_range_tail_revision_20261116/main.tex`. Import `Renyi2` for both results. The toolchain and all dependency revisions match `lean_renyi1`.

## Full pair spectrum

[`Renyi2.general`](Renyi2/Spectrum.lean) proves the two Loewner inequalities for the normalized Jastrow state. Its inputs are the real feature coordinates, the residual and total kernels, their entrywise decomposition, and the two complex reference amplitudes. Fixed-number references are represented by amplitudes supported at their respective particle numbers. The proof also applies to arbitrary product amplitudes. The matrix norm is the Euclidean operator norm, and `residualSize` takes the minimum of the maximum column and row Euclidean norms.

[`companion_exchange`](Renyi2/Exchange.lean) conjugates the down-sector amplitude and exchanges the two down endpoints. The Gaussian feature kernel bounds the contribution of the constant feature. Schur multiplication and the fixed-endpoint Pauli contractions control the linear and quadratic residual terms. [Gaussian kernel](Renyi2/Gaussian.lean) · [Residual estimates](Renyi2/Residual.lean)

## Finite-range Slater tail

[`Renyi2.slatertail`](Renyi2/Slater.lean) takes a normalized pure-state family with idempotent one-body density matrices, real PSD rates of uniformly bounded range and absolute row sum, and a fixed finite time. The input tail is the normalized exterior sum of squared projector entries. The output is the exterior sum of the pointwise limit of the cell-averaged physical trace ratio. The theorem proves convergence of the full exterior sum along that subsequence at each fixed radius, and gives positive upper and lower comparison constants for all sufficiently large radii.

For a state constructed by filling distinct columns of an orthonormal orbital basis, `orbitalSlater_input` proves both normalization and idempotence. [Orbital construction](Renyi2/SlaterInput.lean)

The side lengths are enumerated as `n + 1`. Displacements use the maximum periodic cell distance and count each periodic class once. The trace convention and its occupation-basis formula are proved equal in [SlaterTrace](Renyi2/SlaterTrace.lean). The CAR representation of the one-body density has entries ⟨cᵢ†cⱼ⟩. Hermiticity gives the same squared exterior tail in the draft's transposed convention.

The positive real-field expansion supplies a field bound uniform in volume, occupied rank and sample. Dressing the creation and annihilation modes by those fields compares the one-hole norm in both directions. This proves a volume-uniform Loewner gap on the actual occupied space. A positive Gaussian kernel gives the pointwise lower comparison with the observed hopping correlator. [Field bound](Renyi2/SlaterRate.lean) · [One-hole estimates](Renyi2/SlaterGap.lean) · [Finite-volume comparisons](Renyi2/SlaterComparison.lean)

The upper bound uses the inverse-Gram expansion. The lower bound recovers the occupied projector by a polynomial whose degree is fixed before the radius and volume. The spatial cutoff uses overlaps of two boxes to give a flat top and an operator norm arbitrarily close to one. Tightness then transfers both bounds to the infinite exterior sum. [Upper estimate](Renyi2/Reweight.lean) · [Polynomial estimate](Renyi2/GapTransfer.lean) · [Periodic cutoff](Renyi2/PeriodicCutoff.lean) · [Thermodynamic limit](Renyi2/Thermodynamic.lean)

## Verification

From this directory, with the pinned Lean toolchain installed, run

```sh
lake exe cache get
lake clean renyi2
lake build
lake env lean Renyi2/AxiomAudit.lean
```

The default target prints the transitive axiom dependencies of both headline theorems and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. [Audit](Renyi2/AxiomAudit.lean)

Verified on 2026-11-19 with Lean 4.36.0-rc1. The clean project build passed and the separate audit reported

```text
'Renyi2.general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Renyi2.slatertail' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# Paper results in Lean

The [README](../README.md) gives the build and verification commands.

## Rényi-1 and fidelity

Write $P=P^{(1)}$ and $F$ for the matrices in Eq. (2).

### Onsite dephasing (Theorem 1)

For a normalized pure state on $V$ sites and finite $g\geq 0$, Eqs. (4)–(5) give

$$
\sum_{j\ne i} P_{ij}^4 \leq \sum_{j\ne i} F_{ij}^4 \leq C_g,
\qquad
\lambda_{\max}(P) \leq \lambda_{\max}(F) \leq 1+C_g^{1/4}(V-1)^{3/4}.
$$

| Lean theorem | Probes | $C_g$ |
|---|---|---|
| [`onsiteRenyi1_odd`](../FermionDephasing/OnsiteRenyi1.lean#L12) | Onsite fermion-odd contractions | $128e^g$ |
| [`onsiteRenyi1_hopping`](../FermionDephasing/OnsiteRenyi1.lean#L21) | $O_i=c_i$ at every site | $e^g/2$ |

The hopping bound follows from the weighted row estimate in Eq. (11).

### Local probes and correlated Gaussian noise (Theorem S1)

[`generalizedRenyi1`](../FermionDephasing/GeneralizedRenyi1.lean#L15) applies to any input state $\rho_0$
and $M$ local fermion-odd contractions under the Gaussian phase channel of Eq. (S11),
with $0\preceq\Sigma\preceq g_{\max}I$. Each cell has dimension at most $d_{\rm cell}$.
Each jump or probe acts on at most $\ell_{\max}$ cells, and each cell belongs to at most
$\ell_{\max}$ jump and probe supports in total.

Let $S=S(\rho_0)$ be the input von Neumann entropy. Both bounds use the explicit
constant $C=C(d_{\rm cell},\ell_{\max},g_{\max})$ from Theorem S1.

$$
\sum_{j=1}^M P_{ij}^4 \leq \sum_{j=1}^M F_{ij}^4 \leq C(1+\sqrt M\,S),
\qquad
\frac{\lambda_{\max}(P)}{M} \leq \frac{\lambda_{\max}(F)}{M}
\leq C^{1/4}\left(\frac1M+\frac{S}{\sqrt M}\right)^{1/4}.
$$

The row sums include $j=i$. Taking the maximum over $i$ gives Eq. (S12).
The spectral bound is Eq. (S13).

## Rényi-2 spectrum

For a pure input and onsite fermion-odd contractions at finite $g\geq0$,
[`renyiTwoSpectrum`](../FermionDephasing/OnsiteSpectrum.lean#L14) places the entire spectrum
of $P^{(2)}$ in $[0,2\cosh g]$, giving Eq. (13) and the spectral bound in Eq. (S31).
For $O_i=c_i$, it also gives the sharper bound in Eq. (S33).

## Gaussian Rényi-2 tails

Consider pure Gaussian states on periodic lattices with a fixed number of modes per cell.
The clean tail sums $|\langle c_i^\dagger c_j\rangle|^2+|\langle c_i c_j\rangle|^2$
over pairs at distance greater than $R$ and divides by the number of modes.
Assume this tail converges to $\mathcal{T}_0(R)$ at each positive integer radius.
The measured tail $T_{g,L}(R)$ uses $P^{(2)}_{ij}$ in the same sum.

The Lean statements use periodic Euclidean distance as in Eq. (15).
Theorem S2 uses periodic maximum-coordinate distance in Eq. (S40).
Section S3.2 explains how the power-law bounds transfer between the two distances.

If $\mathcal{T}_0(R)\asymp R^{-\beta}$ with $\beta>0$,
[`gaussianTail`](../FermionDephasing/GaussianTail.lean#L21) gives, for all sufficiently large $R$,

$$
c_g R^{-\beta} \leq \liminf_{L\to\infty} T_{g,L}(R)
\leq \limsup_{L\to\infty} T_{g,L}(R) \leq c'_g R^{-\beta},
\qquad 0<c_g\leq c'_g<\infty.
$$

| Input and observable | Range for the two-sided bound |
|---|---|
| Slater determinant, hopping (Theorem S2) | $0\leq g<\infty$ |
| Pure Gaussian state, fixed pair of Majorana axes (§S3.3) | $0<g<\infty$ |
| Pure Gaussian state, average over all four axis pairs (§S3.3) | $0\leq g<\infty$ |

- [`gaussianCellLimit`](../FermionDephasing/GaussianTail.lean#L70) assumes the same power law and pointwise convergence of the cell-averaged correlator along a volume subsequence. The limit is summable. At every integer radius $R\geq0$, the tails converge along that subsequence to the tail of the limit, which has the same exponent.
- [`gaussianRapidTail`](../FermionDephasing/GaussianTail.lean#L104) covers clean tails that decay faster than every inverse power. For each of the three observables and every finite $g\geq0$, $\limsup_{L\to\infty} T_{g,L}(R)$ also decays faster than every inverse power.

The finite-size crossover in Eq. (S34) and the shell-average corollary in §S3.2 are outside the scope of the seven public theorems.

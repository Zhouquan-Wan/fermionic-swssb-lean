# Paper results in Lean

`import FermionDephasing` loads the seven public theorems below in the namespace `FermionDephasing`. Page and equation numbers refer to the December 1, 2026 version of *Absence of Fermionic Strong-to-Weak Symmetry Breaking under Finite Dephasing*. The three families are Rényi-1 and fidelity, the Rényi-2 spectrum, and the Rényi-2 spatial tail. The manuscript numbers the onsite Rényi-1 statement **Theorem 1**, the general Rényi-1 statement **Theorem S1**, and the Slater tail statement **Theorem S2**. The Letter states the spectral bound as Eq. (12).

The finite-size crossover in §S2.3, Eq. (S34), compares a finite-strength state with its fully dephased limit. That separate comparison is outside the scope of these seven declarations. The shell-average exponent on p. 19 follows there by subtracting two exterior tails. The Lean interface exposes the exterior-tail estimate used in that deduction.

## Rényi-1 and fidelity

For $M$ probes, write $P=P^{(1)}$ and $F$ for the two matrices defined in Eq. (2), p. 2. For the two explicit onsite results on pure inputs, `PureRenyiOneBounds` gives the following inequalities for each row $i$ and for the largest eigenvalues. Setting $M=V$ gives the notation of Theorem 1. [Lean definition](../FermionDephasing/Proofs/Renyi1/Bounds/RowAndSpectrum.lean)

$$
\sum_{j\ne i} P_{ij}^{4}\leq \sum_{j\ne i} F_{ij}^{4}\leq C,
\qquad
\lambda_{\max}(P)\leq \lambda_{\max}(F)\leq 1+C^{1/4}(M-1)^{3/4}.
$$

| Lean theorem | Manuscript | Hypotheses and result |
|---|---|---|
| [`generalizedRenyi1`](../FermionDephasing/GeneralizedRenyi1.lean) | Theorem S1, Eqs. (S11)–(S13), p. 11 | For local odd contractions under Gaussian phase noise, the patch covariance satisfies $0\preceq\Sigma\preceq g_{\max} I$. Patches may overlap and their phases may be correlated. Eqs. (S12)–(S13) give the entropy-dependent full-row and spectral bounds below for every input. The constant depends on the local cell dimension, patch and probe support sizes, overlap counts and the noise bound. |
| [`onsiteRenyi1_odd`](../FermionDephasing/OnsiteRenyi1.lean) | Theorem 1, Eqs. (4)–(5), p. 2 | For a normalized pure input, finite $g\geq 0$ and onsite probes $O_i=\alpha_i c_i+\beta_i c_i^\dagger$ with $\lVert O_i\rVert\leq 1$, the displayed bounds hold with the explicit constant $C=128e^g$. |
| [`onsiteRenyi1_hopping`](../FermionDephasing/OnsiteRenyi1.lean) | Theorem 1, hopping case following (4), and (5), p. 2 | For $O_i=c_i$ on every site and the same normalized pure input and onsite dephasing, both inequalities use the smaller constant $C=e^g/2$. |

In occupation coordinates, singleton patches with covariance $(g/2)I$ give the onsite channel (1) as a special case of the noise model in Theorem S1.

Theorem 1 uses the fourth-moment row estimate for hopping and combines the four creation and annihilation channels for a general onsite odd probe. [Hopping estimate](../FermionDephasing/Proofs/Renyi1/Onsite/OnsiteHopping.lean) · [Odd-probe estimate](../FermionDephasing/Proofs/Renyi1/Onsite/OnsiteOdd.lean)

At fixed $g$, dividing Eq. (5) by $V$ gives $\lambda_{\max}(P^{(1)})/V\to0$ as $V\to\infty$, including the hopping case.

For every positive trace-one input $\rho_0$, let $S=S(\rho_0)$ be its von Neumann entropy before dephasing. With one constant $C$ independent of the state and the probe count, **(S12)** bounds the full row for each $i$, including $j=i$. **(S13)** bounds the normalized largest eigenvalue. [Lean statement of both inequalities](../FermionDephasing/Proofs/Renyi1/Bounds/ColorSpectrum.lean)

$$
\sum_{j=1}^M (P_{ij}^{(1)})^4 \le \sum_{j=1}^M F_{ij}^4 \le C(1+\sqrt M\,S),
\qquad \frac{\lambda_{\max}(P^{(1)})}{M}\le\frac{\lambda_{\max}(F)}{M}
\le C^{1/4}\left(\frac1M+\frac{S}{\sqrt M}\right)^{1/4}.
$$

For a pure input $S=0$, the same formula gives a uniform full-row bound and $\lambda_{\max}(F)\le C^{1/4}M^{3/4}$. For $S=o(\sqrt M)$ the normalized largest eigenvalues tend to zero.

The circuit discussion preceding Theorem S1 pulls a parity-preserving circuit back onto the probes. To use the Lean theorem in that setting, supply the conjugated probes and their local support and overlap bounds. [Local probe hypotheses](../FermionDephasing/Proofs/Renyi1/Local/LocalModel.lean)

Two numbered lemmas appear inside the proofs.

- **Lemma S1**, Eqs. (S7)–(S8), p. 9. Under `FermionDephasing.Proofs.Renyi1`, `recordErasureSquared` proves (S7) and `recordErasure` proves the erasure inequality (S8). For $k$ labels the overlaps may be complex, with magnitude at least $\delta$, and one can take $\epsilon=\delta/k^2$. For two records with positive real overlap $t$, `Renyi1.ErasureProof.binaryHermitianSquared` proves the sharper squared estimate for Hermitian inputs. `Renyi1.localErasure` gives (S8) for arbitrary input matrices with $\epsilon=t$ and gives Eq. (9), p. 3, for $t=e^{-g/2}$. [General records](../FermionDephasing/Proofs/Renyi1/Records/RecordErasure.lean) · [Binary records](../FermionDephasing/Proofs/Renyi1/Erasure.lean)
- **Lemma S2**, Eq. (S23), p. 14. For $n$ targets, `FermionDephasing.Proofs.odd_transition_entropy_row` proves $\sum_j F_{J_i^\dagger J_j}(\sigma)^2\le1+2\sqrt{2nS(\sigma)}$. The anchor and targets satisfy $J^2=0$ and $\{J,J^\dagger\}\preceq I$ and the stated anticommutation relations between the anchor and every target, and between distinct targets. In (S21) the mask selects targets disjoint from the anchor. The Schmidt-dephased reference has mean at most one, and the centered exponential moment is bounded by $e^{2ns^2}$. Optimizing the entropy variational bound gives (S23), including zero entropy. [Entropy row](../FermionDephasing/Proofs/Renyi1/Entropy/EntropyRow.lean) · [Reference mean](../FermionDephasing/Proofs/Renyi1/Entropy/ReplicaMean.lean) · [Entropy estimate](../FermionDephasing/Proofs/Renyi1/Entropy/EntropyReplicaBound.lean)

The following declarations connect the numbered inequalities with the proof of the Rényi-1 theorems.

- `correlatorComparison` proves the full chain $F_{ij}^2\le P_{ij}^{(1)}\le F_{ij}\le1$ in (3) for a positive trace-one state and a contraction. [Probe inequalities](../FermionDephasing/Proofs/Renyi1/Bounds/ProbeBounds.lean#L35)
- `purification_gram` gives (6) as $W^\dagger W=\rho$. `purification_traceNorm` and `unitary_attains` give the trace-norm identity and unitary optimizer used in (7). `F_eq_recordSum` identifies the offsite hopping fidelity with $\lVert Z_{ij}\rVert_1$ in (8). After the binary erasure bound (9), `physical_mask` bounds the weighted sum in (10) by $n_i(1-n_i)\le 1/4$ on normalized inputs. [Purification](../FermionDephasing/Proofs/Renyi1/ProductRecords.lean#L73) · [Trace norm](../FermionDephasing/Proofs/Renyi1/Records.lean#L28) · [Optimizer](../FermionDephasing/Proofs/Renyi1/TraceNorm.lean#L29) · [Hopping fidelity](../FermionDephasing/Proofs/Renyi1/HoppingRecords.lean#L61) · [Weighted sum](../FermionDephasing/Proofs/Renyi1/HoppingBound.lean#L14)
- `sharedMaskExpectation` gives the common-mask bound (S21). In `mixedRowScale`, set $R=(\sum_j f_j^4)^{1/2}$. For $R>0$ choose $r_j=\epsilon f_j^2/(\sqrt2 R)$, giving the fourth-moment bound in (S22) with $C_0=\max(16/\epsilon^2,64\sqrt2/\epsilon)$. A zero row is immediate. The average conditional entropy is at most the input entropy. Summing over the local channels and colors gives (S12). Hölder on the full row gives (S13). [Common mask](../FermionDephasing/Proofs/Renyi1/Records/BlockMaskExpectation.lean) · [Adaptive rates](../FermionDephasing/Proofs/Renyi1/Records/BlockMaskScale.lean) · [Conditional entropy](../FermionDephasing/Proofs/Renyi1/Records/BlockMixedPhysical.lean)

## Rényi-2 spectrum

**`renyiTwoSpectrum`** proves Eq. (12), p. 4, and the hopping refinement of Eqs. (S31)–(S33), p. 16. Lean allows any pure-state amplitude $\psi$ under onsite dephasing at finite $g\geq0$, and for a physical state one takes $\lVert\psi\rVert=1$. The physical matrix uses $A_{ij}=O_i^\dagger O_j$ and the purity-normalized trace $P^{(2)}_{ij}=\operatorname{Tr}(\rho_g A_{ij}\rho_g A_{ij}^\dagger)/\operatorname{Tr}(\rho_g^2)$. For any onsite odd contractions, every $z$ in its **complex spectrum** has zero imaginary part and $0\leq\operatorname{Re}z\leq 2\cosh g$. For the same matrix with $O_i=c_i$ at every site, $\kappa=e^{-g}$ gives the stronger upper bound from (S33). [Lean theorem](../FermionDephasing/OnsiteSpectrum.lean)

$$
\operatorname{Re}z \leq
\begin{cases}
1 & \kappa\geq 1/\sqrt{2},\\
(2\kappa\sqrt{1-\kappa^2})^{-1} & \kappa<1/\sqrt{2}.
\end{cases}
$$

## Rényi-2 spatial tails

The three declarations in this section use periodic lattices with a fixed positive number of modes per cell. At radius $R$, the exterior is the sum over ordered pairs of modes whose cells have Euclidean distance greater than $R$, divided by the number of modes. The clean weight from p. 5 is $|\langle c_i^\dagger c_j\rangle|^2+|\langle c_i c_j\rangle|^2$. The clean finite-volume exterior is assumed to converge at each fixed positive integer radius to $T_0(R)$. [Exterior sum](../FermionDephasing/Proofs/Renyi2/FiniteExterior.lean) · [Euclidean distance](../FermionDephasing/Proofs/Renyi2/TailGeometry.lean) · [Clean weight](../FermionDephasing/Proofs/Renyi2/MajoranaTailBlocks.lean)

| Lean theorem | Manuscript | Hypotheses and result |
|---|---|---|
| [`gaussianTail`](../FermionDephasing/GaussianTail.lean#L21) | Eq. (14), p. 5. Theorem S2, Eq. (S40), p. 18. Majorana comparison (S44)–(S45), p. 19. | Assume $T_0(R)\asymp R^{-\beta}$ for $\beta>0$. For all sufficiently large $R$, the measured exterior satisfies $c_g R^{-\beta}\leq\liminf_{L\to\infty} T_{g,L}(R)\leq\limsup_{L\to\infty} T_{g,L}(R)\leq C_g R^{-\beta}$. Theorem S2 uses periodic maximum-coordinate distance. The first paragraph of p. 19 gives the Euclidean version used here. |
| [`gaussianCellLimit`](../FermionDephasing/GaussianTail.lean#L70) | First paragraph of p. 19, §S3.2, after the proof of Theorem S2 | Under the same hypotheses, suppose the cell-averaged measured correlator converges at each displacement to $f$ along a strictly increasing volume subsequence. Then $f$ is summable. At **every** integer radius $R\geq0$, the complete finite-volume exterior converges along that subsequence to the exterior sum of $f$. The latter has the same two-sided exponent $\beta$. |
| [`gaussianRapidTail`](../FermionDephasing/GaussianTail.lean#L104) | Statement on p. 5 following Eq. (14), and the final sentence of §S3.2 on p. 19 | If $T_0(R)=O(R^{-\beta})$ for **every** $\beta>0$, the volume limsup of the measured exterior satisfies the same upper estimates. All three probe choices below allow every finite $g\geq0$ for this upper bound. |

The probe parameter specifies which physical observable the theorem controls. All inputs are normalized. [Lean probe definitions and comparisons](../FermionDephasing/Proofs/Renyi2/GaussianObservables.lean)

| Probe | Input and observable | Range for the two-sided estimate |
|---|---|---|
| `.hopping` | Slater input, represented by an idempotent one-body matrix. The anomalous block vanishes. The measured hopping weight off site equals half the four-axis Majorana mean. | $g\geq0$ |
| `.majorana a b` | Pure Gaussian input, represented by an idempotent Nambu covariance. The two axes select $c+c^\dagger$ or $i(c^\dagger-c)$ independently at each end. | $g>0$, since the lower comparison factor $(1-e^{-g})^2$ in (S45) vanishes at zero |
| `.majoranaAverage` | The same Gaussian input, with the arithmetic mean of the four choices of endpoint axes in (S45). | $g\geq0$ |

## Inside the Rényi-2 proofs

- **Companion matrix and onsite bound, (S29)–(S31), pp. 15–16.** `normalized_companion` proves the exact identity (S29) as $P+Z^{-1}C^\dagger C=\operatorname{diag}(d_i')$, with $C$ the matrix of companion columns. `siteSum_factor_le` proves $Z h_i\le Z$, the unnormalized (S30). `onsiteOddSpectrumBounds` combines the Gram identity and diagonal estimates to give $0\preceq P\preceq 2\cosh(g)I$, the spectral consequence of (S31). [Companion identity](../FermionDephasing/Proofs/Renyi2/SpectrumDiagonal.lean#L83) · [Site estimate](../FermionDephasing/Proofs/Renyi2/SpectrumSites.lean#L100) · [Matrix bound](../FermionDephasing/Proofs/Renyi2/SpectrumBound.lean#L11)
- **Hopping optimization, (S32)–(S33), p. 16.** `hopping_le_diagonal` specializes the Gram argument to the diagonal $d_i+\kappa^{-2}q_i$ in (S32). `hopping_site_le` uses $q_i^2\le\kappa^2 b_i d_i$ to bound this expression by the piecewise constant in (S33), allowing a common unnormalized mass. [Hopping diagonal bound](../FermionDephasing/Proofs/Renyi2/SpectrumDiagonal.lean#L115) · [Scalar optimization](../FermionDephasing/Proofs/Renyi2/SiteOptimization.lean#L25)
- **Field decomposition, (S35)–(S36), p. 17.** `local_kernel` is the two-valued sum in (S35), with the scalar shift absorbed into the prior. `expansion` multiplies it over sites. `purity_sum` gives the normalization in (S36), and `law_pos` and `law_total` verify that the resulting weights form a probability law. `pair_formula` implements the observable calculation for distinct endpoints as a quadratic form in the four local channels. [Single-site identity and field law](../FermionDephasing/Proofs/Renyi2/Hirsch.lean#L37) · [Offsite observable](../FermionDephasing/Proofs/Renyi2/PhysicalChannels.lean#L32)
- **Slater hopping, (S37)–(S39), p. 17.** The tail proof uses the offsite part of (S37). `slater_average` identifies it with half the four-axis mean. Combined with `average_exterior`, this gives the field-average identity (S39) in doubled Nambu coordinates. `filtered_occupied`, `filtered_support` and `filteredCovariance_idem` characterize the filtered projector in (S38) by its weighted occupied subspace. [Hopping identity](../FermionDephasing/Proofs/Renyi2/GaussianObservables.lean#L91) · [Finite exterior identity](../FermionDephasing/Proofs/Renyi2/MajoranaTail.lean#L25) · [Filtered subspace](../FermionDephasing/Proofs/Renyi2/NambuFilter.lean#L33)
- **Tail stability, proof of (S40), p. 18.** The manuscript uses the continuous projector flow (S41), its derivative estimate (S42) and the factorial bound (S43). Lean proves the same exponent by a discrete argument. `transfer_recurrence` gives $M=P+(PE)M$ for a diagonal error $E$ with $\lVert E\rVert<1$ under bounded fields. `spatial_tail_bounds` transfers both power bounds using spatial cutoffs and a spectral gap. `meanExterior_eventual` applies it to the mean Nambu exterior. [Recurrence](../FermionDephasing/Proofs/Renyi2/NambuFilter.lean#L109) · [Two-sided transfer](../FermionDephasing/Proofs/Renyi2/Stability.lean#L98) · [Nambu application](../FermionDephasing/Proofs/Renyi2/NambuTail.lean#L40)
- **Majorana identities, (S44)–(S45), p. 19.** `majorana_formula` gives the exact offsite quadratic form (S44), with prefactor $e^{2g}=\kappa^{-2}$. `averaged_formula` gives the equality in (S45), and `axis_comparison` gives both inequalities with factors $(1\mp\kappa)^2$. `block_normal_anomalous` proves the following sentence in the manuscript, identifying the clean Nambu block weight with twice the sum of the normal and anomalous weights. [Physical channel identities](../FermionDephasing/Proofs/Renyi2/PhysicalChannels.lean#L71) · [Clean block normalization](../FermionDephasing/Proofs/Renyi2/MajoranaTailBlocks.lean#L58)

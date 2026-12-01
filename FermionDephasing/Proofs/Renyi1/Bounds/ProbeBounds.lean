import FermionDephasing.Proofs.Renyi1.TraceComparison
import FermionDephasing.Proofs.Renyi1.RowSpectrum

/-! Fidelity and Rényi-1 matrices for arbitrary finite families of probes. -/

open Matrix Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

namespace FermionDephasing.Proofs

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- The root-fidelity observable of the transition `(O i)ᴴ * O j` in Eq. (2). -/
def fidelityMatrix (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) : Matrix ι ι ℝ :=
  fun i j => rectangularTraceNorm (CFC.sqrt ρ * ((O i)ᴴ * O j) * CFC.sqrt ρ)

/-- The Rényi-1 observable of the same transition in Eq. (2). -/
def renyiOneMatrix (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) : Matrix ι ι ℝ :=
  fun i j => hoppingTrace (CFC.sqrt ρ) ((O i)ᴴ * O j)

private theorem rootPos (ρ : Matrix n n ℂ) : (CFC.sqrt ρ).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)

theorem fidelityMatrix_hermitian (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) :
    (fidelityMatrix ρ O).IsHermitian := by
  ext i j
  change fidelityMatrix ρ O j i = fidelityMatrix ρ O i j
  simpa [fidelityMatrix, Matrix.mul_assoc, (rootPos ρ).isHermitian.eq] using
    rectangularTraceNorm_conjTranspose (CFC.sqrt ρ * ((O i)ᴴ * O j) * CFC.sqrt ρ)

theorem renyiOneMatrix_psd [Fintype ι] (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) :
    (renyiOneMatrix ρ O).PosSemidef := hoppingMatrix_psd (rootPos ρ) O

theorem correlatorComparison {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A : Matrix n n ℂ) (hA : ‖A‖ ≤ 1) :
    let D := CFC.sqrt ρ
    let F := rectangularTraceNorm (D * A * D)
    let P := (D * A * D * Aᴴ).trace.re
    F ^ 2 ≤ P ∧ P ≤ F ∧ F ≤ 1 := by
  have htrace : (CFC.sqrt ρ * CFC.sqrt ρ).trace.re = 1 := by
    rw [CFC.sqrt_mul_sqrt_self _ hρ.nonneg, htr]
    rfl
  have hlo := traceNorm_sq_le_hoppingTrace (rootPos ρ) htrace A
  have hhi := hoppingTrace_le_norm (CFC.sqrt ρ) A hA
  refine ⟨hlo, hhi, ?_⟩
  have hsq := hlo.trans hhi
  change rectangularTraceNorm _ ^ 2 ≤ rectangularTraceNorm _ at hsq
  by_contra! h
  nlinarith only [hsq, mul_pos (lt_trans zero_lt_one h) (sub_pos.mpr h)]

theorem transition_contraction (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1)
    (i j : ι) : ‖(O i)ᴴ * O j‖ ≤ 1 := by
  have hi : ‖(O i)ᴴ‖ ≤ 1 := by
    change ‖star (O i)‖ ≤ 1
    simpa only [norm_star] using hO i
  simpa using (norm_mul_le ((O i)ᴴ) (O j)).trans
    (mul_le_mul hi (hO j) (norm_nonneg _) zero_le_one)

theorem probeRowComparison [Fintype ι] [DecidableEq ι] {ρ : Matrix n n ℂ} (_hρ : ρ.PosSemidef)
    (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, renyiOneMatrix ρ O i j ^ 4 ≤
      ∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4 :=
  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hoppingTrace_nonneg (rootPos ρ) _)
    (hoppingTrace_le_norm _ _ (transition_contraction O hO i j)) 4

/-- The onsite spectral bound (5) from a fourth-power estimate on the physical
fidelity. The constant stays explicit when specializing the estimate. -/
theorem probeSpectrum_of_fourth [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1) {C : ℝ}
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4 ≤ C) :
    largestEigenvalue (renyiOneMatrix_psd ρ O).isHermitian ≤
      largestEigenvalue (fidelityMatrix_hermitian ρ O) ∧
    largestEigenvalue (fidelityMatrix_hermitian ρ O) ≤
      1 + C^(1/4 : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)^(3/4 : ℝ) := by
  constructor
  · exact largestEigenvalue_mono_entries _ _ (fun _ _ => hoppingTrace_nonneg (rootPos ρ) _)
      (fun i j => hoppingTrace_le_norm _ _ (transition_contraction O hO i j))
  have hd (i : ι) : fidelityMatrix ρ O i i ≤ 1 :=
    (correlatorComparison hρ htr _ (transition_contraction O hO i i)).2.2
  have hr (i : ι) : rowL4 (Finset.univ.erase i) (fidelityMatrix ρ O i) ≤ C^(1/4 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hrow i) (by norm_num)
  have h := largestEigenvalue_le_of_rowL4 (fidelityMatrix ρ O) (fidelityMatrix_hermitian ρ O)
    _ _ (fun _ _ => rectangularTraceNorm_nonneg _) hd hr
  simpa [mul_comm] using h

end FermionDephasing.Proofs

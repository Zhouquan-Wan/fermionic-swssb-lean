import FermionDephasing.Proofs.Renyi1.Bounds.ProbeBounds

/-! Quantitative conclusion of the pure-input onsite Theorem 1. -/

open Matrix Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The two row estimates and both largest-eigenvalue inequalities of Theorem 1.
The pointwise-in-the-row formulation also bounds the maximum row. -/
def PureRenyiOneBounds (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) (C : ℝ) : Prop :=
  (∀ i, (∑ j ∈ Finset.univ.erase i, renyiOneMatrix ρ O i j ^ 4) ≤
      (∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4) ∧
      (∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4) ≤ C) ∧
    largestEigenvalue (renyiOneMatrix_psd ρ O).isHermitian ≤
      largestEigenvalue (fidelityMatrix_hermitian ρ O) ∧
    largestEigenvalue (fidelityMatrix_hermitian ρ O) ≤
      1 + C^(1/4 : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)^(3/4 : ℝ)

theorem pureBounds_of_fourth {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1) {C : ℝ}
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4 ≤ C) :
    PureRenyiOneBounds ρ O C :=
  ⟨fun i => ⟨probeRowComparison hρ O hO i, h i⟩, probeSpectrum_of_fourth hρ htr O hO h⟩

end FermionDephasing.Proofs

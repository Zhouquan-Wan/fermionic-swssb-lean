import FermionDephasing.Proofs.Renyi1.Bounds.ProbeBounds

/-! Onsite Rényi-1 and fidelity bounds for pure inputs. -/

open Matrix Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Off-diagonal fourth moments and largest eigenvalues of both correlator matrices.
The fourth-moment estimate holds separately for each row. -/
def PureRenyiOneBounds (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) (C_g : ℝ) : Prop :=
  let P₁ := renyiOneMatrix ρ O
  let F := fidelityMatrix ρ O
  (∀ i, (∑ j ∈ Finset.univ.erase i, P₁ i j ^ 4) ≤
      (∑ j ∈ Finset.univ.erase i, F i j ^ 4) ∧
      (∑ j ∈ Finset.univ.erase i, F i j ^ 4) ≤ C_g) ∧
    largestEigenvalue (renyiOneMatrix_psd ρ O).isHermitian ≤
      largestEigenvalue (fidelityMatrix_hermitian ρ O) ∧
    largestEigenvalue (fidelityMatrix_hermitian ρ O) ≤
      1 + C_g^(1/4 : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)^(3/4 : ℝ)

theorem pureBounds_of_fourth {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1) {C : ℝ}
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ O i j ^ 4 ≤ C) :
    PureRenyiOneBounds ρ O C :=
  ⟨fun i => ⟨probeRowComparison hρ O hO i, h i⟩, probeSpectrum_of_fourth hρ htr O hO h⟩

end FermionDephasing.Proofs

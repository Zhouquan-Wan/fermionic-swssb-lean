import FermionDephasing.Proofs.Renyi1.Bounds.LocalNoGo

/-! # Generalized Rényi-1 and fidelity no-go theorem

The input entropy controls the fourth moment of each row and the normalized largest eigenvalue. -/

open Matrix FermionDephasing.Proofs FermionDephasing.Proofs.Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing

/-- Each jump and probe acts on at most ℓmax cells, and each cell belongs to at most
ℓmax of their supports in total. For any input ρ₀ and covariance 0 ≤ Σ ≤ gMax I,
the row and spectral bounds share a constant depending only on dCell, ℓmax and gMax. -/
theorem generalizedRenyi1 {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)] {p ι : Type}
    [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {dCell ℓmax : ℕ} (model : LocalPhaseModel d p ι dCell ℓmax) {gMax : ℝ} (hg : 0 ≤ gMax)
    {«Σ» : Matrix model.PhaseIndex model.PhaseIndex ℝ} (hCov : Matrix.PosSemidef «Σ») (hmax : «Σ» ≤ gMax • 1)
    (ρ₀ : Matrix (Graded.Config d) (Graded.Config d) ℂ) (hρ₀ : ρ₀.PosSemidef) (ht : ρ₀.trace = 1) :
    EntropyRenyiOneBounds (model.state «Σ» ρ₀) model.probe (vonNeumannEntropy ρ₀ hρ₀.isHermitian)
      (S1.constant dCell ℓmax gMax) :=
  model.bounds hg hCov hmax ρ₀ hρ₀ ht

end FermionDephasing

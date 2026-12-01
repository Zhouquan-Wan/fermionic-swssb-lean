import FermionDephasing.Proofs.Renyi1.Bounds.LocalNoGo

/-! # Generalized Rényi-1 and fidelity no-go theorem

Theorem S1 controls the full fourth moments and spectrum using the input entropy. -/

open Matrix FermionDephasing.Proofs FermionDephasing.Proofs.Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing

/-- Supplemental Theorem S1, Eqs. (S12)–(S13). A bounded Gaussian covariance
may correlate any two patches. A single constant depending only on `b` and `g`
bounds every complete fourth-moment row by `C * (1 + √M * S)`, including at zero entropy. -/
theorem generalizedRenyi1 {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)] {p ι : Type}
    [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {b : S1Locality} (P : LocalPhaseModel d p ι b) {g : ℝ} (hg : 0 ≤ g)
    {Γ : Matrix P.PhaseIndex P.PhaseIndex ℝ} (hΓ : Γ.PosSemidef) (hmax : Γ ≤ g • 1)
    (σ : Matrix (Graded.Config d) (Graded.Config d) ℂ) (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    EntropyRenyiOneBounds (P.state Γ σ) P.probe (vonNeumannEntropy σ hσ.isHermitian) (b.constant g) :=
  P.bounds g hg Γ hΓ hmax σ hσ ht

end FermionDephasing

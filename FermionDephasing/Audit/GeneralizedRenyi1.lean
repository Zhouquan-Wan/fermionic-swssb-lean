import FermionDephasing.GeneralizedRenyi1
import FermionDephasing.Audit.Check

open FermionDephasing

run_cmd do
  Audit.check #[``generalizedRenyi1]
    #[`FermionDephasing.Proofs.Renyi1.Onsite, `FermionDephasing.Proofs.Renyi1.HoppingBound]

open Matrix FermionDephasing.Proofs FermionDephasing.Proofs.Renyi1
open scoped MatrixOrder ComplexOrder

/-- Check that the public theorem specializes at zero input entropy to a
uniform fourth moment over the entire row, including its diagonal. -/
example {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {b : S1Locality} (P : LocalPhaseModel d p ι b)
    {g : ℝ} (hg : 0 ≤ g) {Γ : Matrix P.PhaseIndex P.PhaseIndex ℝ}
    (hΓ : Γ.PosSemidef) (hmax : Γ ≤ g • 1)
    {σ : Matrix (Graded.Config d) (Graded.Config d) ℂ} (hσ : σ.PosSemidef) (ht : σ.trace = 1)
    (hS : vonNeumannEntropy σ hσ.isHermitian = 0) (i : ι) :
    ∑ j, fidelityMatrix (P.state Γ σ) P.probe i j ^ 4 ≤ b.constant g := by
  simpa only [hS, mul_zero, add_zero, mul_one] using
    ((generalizedRenyi1 P hg hΓ hmax σ hσ ht).1 i).2

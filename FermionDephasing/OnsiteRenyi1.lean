import FermionDephasing.Proofs.Renyi1.Onsite.OnsiteOdd
import FermionDephasing.Proofs.Renyi1.Bounds.RowAndSpectrum

/-! Explicit constants of Theorem 1, including its single-channel refinement. -/

open Matrix Renyi1 FermionDephasing.Proofs
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing

/-- Theorem 1, Eqs. (4)–(5), for independent onsite dephasing and any
contractive one-mode odd probe. -/
theorem onsiteRenyi1_odd {V : ℕ} [NeZero V] {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) (α β : Fin V → ℂ) (hO : ∀ i, ‖onsiteOddProbe α β i‖ ≤ 1) :
    PureRenyiOneBounds (density (Real.exp (-g/2)) ψ) (onsiteOddProbe α β) (128 * Real.exp g) := by
  apply pureBounds_of_fourth
    (density_posSemidef (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) ψ)
    _ _ hO (onsiteOddFourth hg ψ hψ α β hO)
  simpa only [density_trace, mass, Complex.ofReal_one] using congrArg Complex.ofReal hψ

/-- Independent onsite dephasing with the single-channel constant of Theorem 1. -/
theorem onsiteRenyi1_hopping {V : ℕ} [NeZero V] {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) :
    PureRenyiOneBounds (density (Real.exp (-g/2)) ψ) annih (Real.exp g / 2) := by
  apply pureBounds_of_fourth
    (density_posSemidef (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) ψ)
    _ annih (fun i => annihilator_norm_le_one (by simpa using mixedCAR i i)) (onsiteHoppingFourth hg ψ hψ)
  simpa only [density_trace, mass, Complex.ofReal_one] using congrArg Complex.ofReal hψ

end FermionDephasing

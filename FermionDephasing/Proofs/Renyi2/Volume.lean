import FermionDephasing.Proofs.Renyi2.Cells
import FermionDephasing.Proofs.Renyi2.LatticeModes

/-! Cell-averaged observables on a finite periodic volume. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Renyi2

def modeAverage {d orb n : ℕ} (P : Modes d orb n → Modes d orb n → ℝ) : (Fin d → ℤ) → ℝ :=
  cellAverage fun i j => P ((siteLabel _ _ _).symm i) ((siteLabel _ _ _).symm j)

end Renyi2

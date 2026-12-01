import FermionDephasing.Proofs.Fock
import FermionDephasing.Proofs.Renyi1.Records

/-! Physical quantities in the occupation basis. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open Matrix
namespace Renyi1
variable {V : ℕ}

def root (t : ℝ) (ψ : Config V → ℂ) := CFC.sqrt (density t ψ)

def F (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  rectangularTraceNorm (root t ψ * hop i j * root t ψ)

def P (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  (root t ψ * hop i j * root t ψ * (hop i j)ᴴ).trace.re

theorem density_posSemidef {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ) :
    (density t ψ).PosSemidef := by
  let L := (Finset.univ : Finset (Fin V)).toList
  rw [← purification_gram t ht ht' ψ L (Finset.nodup_toList _) (by simp [L])]
  exact posSemidef_conjTranspose_mul_self _

theorem density_diag (t : ℝ) (ψ : Config V → ℂ) (X : Config V) :
    density t ψ X X = (Complex.normSq (ψ X) : ℂ) := by
  simp [density, Complex.mul_conj]

theorem density_trace (t : ℝ) (ψ : Config V → ℂ) :
    (density t ψ).trace = ((∑ X, Complex.normSq (ψ X) : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag, density_diag]

theorem root_sq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ) :
    root t ψ * root t ψ = density t ψ :=
  CFC.sqrt_mul_sqrt_self _ (density_posSemidef ht ht' ψ).nonneg

theorem root_pos (t : ℝ) (ψ : Config V → ℂ) : (root t ψ).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

end Renyi1

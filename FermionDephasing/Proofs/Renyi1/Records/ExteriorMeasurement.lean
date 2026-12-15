import FermionDephasing.Proofs.Renyi1.Records.BlockExperiment
import FermionDephasing.Proofs.Renyi1.Gaussian.PhaseChannel

/-! Conditioning on cells outside one color class, common to all transitions in a row. -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1
variable {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- An arbitrary matrix transition preserves a spectator label on its support. -/
def PreservesLabel (q : n → a) (A : Matrix n n ℂ) : Prop :=
  ∀ x y, A x y ≠ 0 → q x = q y

/-- A common projective measurement of the spectators gives an upper bound on
each physical fidelity before the measurement, including branches of zero weight. -/
theorem fidelity_le_sum_branches (q : n → a) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (A : Matrix n n ℂ) (hA : PreservesLabel q A) :
    let D := CFC.sqrt ρ
    rectangularTraceNorm (D * A * D) ≤ ∑ z, let B := CFC.sqrt (labelProj q z * ρ * labelProj q z)
      rectangularTraceNorm (B * A * B) := by
  let D := CFC.sqrt ρ
  let W := fun z => D * labelProj q z
  have hd : Dᴴ = D := conjTranspose_cfc_sqrt _
  have hsq : D * D = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hgram (z) : (W z)ᴴ * W z = labelProj q z * ρ * labelProj q z := by
    simp only [W, conjTranspose_mul, labelProj_adjoint, hd]
    rw [← hsq]
    simp only [Matrix.mul_assoc]
  have hpart := BlockRecords.partition_spectator q D A hA
  rw [hd] at hpart
  change rectangularTraceNorm (D * A * D) ≤ _
  rw [← hpart]
  apply (rectangularTraceNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  refine le_of_eq ?_
  rw [← hgram z, _root_.Renyi1.purification_traceNorm]

omit [Fintype a] in
theorem phaseChannel_branch {k : Type*} [Fintype k] (q : n → a) (z : a)
    (charges : n → k → ℝ) («Σ» : Matrix k k ℝ) (ρ : Matrix n n ℂ) :
    labelProj q z * phaseChannel charges «Σ» ρ * labelProj q z =
      phaseChannel charges «Σ» (labelProj q z * ρ * labelProj q z) := by
  ext x y
  by_cases hx : q x = z <;> by_cases hy : q y = z <;>
    simp [labelProj, phaseChannel, hadamard_apply, diagonal_mul, mul_diagonal, hx, hy]

omit [Fintype a] in
/-- On a branch of the exterior measurement, noise charges can be replaced by
any functions agreeing with the original ones on the support of that branch. -/
theorem phaseChannel_branch_congr {k : Type*} [Fintype k] (q : n → a) (z : a)
    (charges charges' : n → k → ℝ) («Σ» : Matrix k k ℝ) (ρ : Matrix n n ℂ)
    (h : ∀ x, q x = z → charges x = charges' x) :
    phaseChannel charges «Σ» (labelProj q z * ρ * labelProj q z) =
      phaseChannel charges' «Σ» (labelProj q z * ρ * labelProj q z) := by
  ext x y
  by_cases hx : q x = z <;> by_cases hy : q y = z <;>
    simp [labelProj, phaseChannel, phaseKernel, hadamard_apply, diagonal_mul, mul_diagonal, hx, hy, h x, h y]

end FermionDephasing.Proofs.Renyi1

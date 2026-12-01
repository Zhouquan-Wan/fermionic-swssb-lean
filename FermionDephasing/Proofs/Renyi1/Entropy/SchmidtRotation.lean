import FermionDephasing.Proofs.Renyi1.Entropy.EntropySchmidt
import FermionDephasing.Proofs.Renyi1.Entropy.ReplicaFidelity
import FermionDephasing.Proofs.Renyi1.Gaussian.PatchEncoding

/-! Rotation of the physical fidelity problem into the Schmidt basis used by
the replica moment and relative-entropy estimates. -/

open Matrix Unitary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs
variable {n : Type*} [Fintype n] [DecidableEq n]

def eigenDensity {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    Matrix n n ℂ := diagonal fun i => (hρ.isHermitian.eigenvalues i : ℂ)

theorem eigenDensity_psd {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (eigenDensity hρ).PosSemidef :=
  PosSemidef.diagonal (fun i => by simpa using hρ.eigenvalues_nonneg i)

theorem eigenDensity_trace {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (eigenDensity hρ).trace = 1 := by
  simpa [eigenDensity, trace_diagonal, ← Complex.ofReal_sum] using
    congrArg Complex.ofReal (posSemidef_trace_one_eigenvalues_sum_one hρ ht)

theorem canonical_eigenDensity {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    canonicalAmplitude (eigenDensity hρ) = schmidtAmplitude hρ := by
  let D : Matrix n n ℂ := diagonal fun i => (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ)
  have hp : D.PosSemidef := PosSemidef.diagonal fun i => by simp
  have hs : D*D = eigenDensity hρ := by
    rw [show D = _ from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
  have hd : CFC.sqrt (eigenDensity hρ) = D := by rw [← hs, CFC.sqrt_mul_self _ hp.nonneg]
  funext ⟨i,j⟩
  by_cases hij : i = j <;> simp [canonicalAmplitude, schmidtAmplitude, hd, D, vec, diagonal, hij]

/-- The change of basis on the operators is a single star-algebra equivalence,
so it preserves all the adjoint, product and anticommutation hypotheses. -/
def eigenbasisRotation {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :=
  conjStarAlgAut ℂ (Matrix n n ℂ) (star hρ.isHermitian.eigenvectorUnitary)

theorem eigenbasis_fidelity {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A : Matrix n n ℂ) :
    let σ := eigenDensity hρ
    rectangularTraceNorm (CFC.sqrt ρ * A * CFC.sqrt ρ) =
      rectangularTraceNorm (CFC.sqrt σ * eigenbasisRotation hρ A * CFC.sqrt σ) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  have hs : ρ = (U : Matrix n n ℂ) * eigenDensity hρ * (U : Matrix n n ℂ)ᴴ :=
    hρ.isHermitian.spectral_theorem
  apply (Eq.trans ?_ (encodedTransition (U : Matrix n n ℂ) (Unitary.star_mul_self_of_mem U.property)
    (eigenDensity_psd hρ) (eigenbasisRotation hρ A) A (by
      change A * (U : Matrix n n ℂ) = U * ((U : Matrix n n ℂ)ᴴ * A * _)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 from Unitary.mul_star_self_of_mem U.property, one_mul]
      simp [U, Unitary.toUnits, Matrix.star_eq_conjTranspose])).1)
  rw [← hs]

end FermionDephasing.Proofs

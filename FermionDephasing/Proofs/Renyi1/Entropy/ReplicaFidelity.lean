import FermionDephasing.Proofs.Renyi1.TraceComparison
import QICLean.Analysis.KroneckerOperatorNorm
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Canonical purification and the fidelity comparison in (S24). -/
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace FermionDephasing.Proofs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Vector with amplitudes `(sqrt ρ) i j` in the two commuting copies. -/
def canonicalAmplitude (ρ : Matrix n n ℂ) : n × n → ℂ := (CFC.sqrt ρ)ᵀ.vec

def doubledProbe (A : Matrix n n ℂ) := A ⊗ₖ (A.map (starRingEnd ℂ))

omit [DecidableEq n] in
theorem doubledProbe_mul (A B : Matrix n n ℂ) :
    doubledProbe (A*B) = doubledProbe A * doubledProbe B := by
  rw [doubledProbe, doubledProbe, doubledProbe, ← Matrix.mul_kronecker_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
private theorem doubledProbe_neg (A : Matrix n n ℂ) : doubledProbe (-A) = doubledProbe A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [doubledProbe]

omit [DecidableEq n] in
theorem doubledProbe_commute {A B : Matrix n n ℂ} (h : A * B = -(B * A)) :
    Commute (doubledProbe A) (doubledProbe B) := by
  change doubledProbe A * doubledProbe B = doubledProbe B * doubledProbe A
  rw [← doubledProbe_mul, h, doubledProbe_neg, doubledProbe_mul]

omit [Fintype n] [DecidableEq n] in
theorem doubledProbe_hermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (doubledProbe A).IsHermitian := by
  have h : A.map (starRingEnd ℂ) = Aᵀ := by
    change Aᴴᵀ = Aᵀ
    rw [hA.eq]
  rw [doubledProbe, h]
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, conjTranspose_transpose_eq_transpose_conjTranspose, hA.eq]

theorem canonical_doubled_expectation (ρ A : Matrix n n ℂ) :
    star (canonicalAmplitude ρ) ⬝ᵥ doubledProbe A *ᵥ canonicalAmplitude ρ =
      (CFC.sqrt ρ * A * CFC.sqrt ρ * Aᴴ).trace := by
  let D := CFC.sqrt ρ
  have hd : Dᴴ = D := conjTranspose_cfc_sqrt _
  change star Dᵀ.vec ⬝ᵥ (A ⊗ₖ A.map (starRingEnd ℂ)) *ᵥ Dᵀ.vec = _
  rw [kronecker_mulVec_vec, star_vec_dotProduct_vec]
  change (Dᵀᴴ * (Aᴴᵀ * Dᵀ * Aᵀ)).trace = (D * A * D * Aᴴ).trace
  rw [conjTranspose_transpose_eq_transpose_conjTranspose, hd]
  simp only [← transpose_mul, trace_transpose]
  rw [trace_mul_comm _ D]
  simp only [Matrix.mul_assoc]

/-- The squared fidelity row is bounded by the expectation of its doubled
observable in the canonical purification, as in (S24). -/
theorem replica_fidelity_row {ι : Type*} (s : Finset ι) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (J : ι → Matrix n n ℂ) :
    let D := CFC.sqrt ρ
    let v := canonicalAmplitude ρ
    ∑ j ∈ s, rectangularTraceNorm (D * J j * D)^2 ≤
      (star v ⬝ᵥ (∑ j ∈ s, doubledProbe (J j)) *ᵥ v).re := by
  let D := CFC.sqrt ρ
  have hD : D.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hdt : (D * D).trace.re = 1 := by
    rw [show D * D = ρ from CFC.sqrt_mul_sqrt_self _ hρ.nonneg, htr]
    rfl
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, canonical_doubled_expectation]
  exact Finset.sum_le_sum fun j _ => Renyi1.traceNorm_sq_le_hoppingTrace hD hdt (J j)

end FermionDephasing.Proofs

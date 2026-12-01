import FermionDephasing.Proofs.Renyi1.ProductRecords
import QICLean.Analysis.RectangularTraceNormAlgebra
import QICLean.Channel.UhlmannIsometry

noncomputable section
open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix
namespace Renyi1

private theorem gramSandwich_step {p q c : Type*} [Fintype c] (A : Matrix c c ℂ) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (X : Matrix p c ℂ) (Y : Matrix q c ℂ) (hg : Xᴴ * X = Yᴴ * Y)
      (hc : Fintype.card q ≤ Fintype.card p) :
      rectangularTraceNorm (X * A * Xᴴ) = rectangularTraceNorm (Y * A * Yᴴ) := by
  obtain ⟨U,hU,rfl⟩ := exists_isIsometry_mul_eq_of_conjTranspose_mul_eq X Y hg hc
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      rectangularTraceNorm_isometry_sandwich (Y * A * Yᴴ) U U hU hU

/-- Covariance of the nuclear norm under changing a purification to another
one with the same Gram matrix. Rectangular and rank-deficient factors are allowed. -/
theorem gramSandwich {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] (W : Matrix a c ℂ) (D : Matrix b c ℂ)
    (h : Wᴴ * W = Dᴴ * D) (A : Matrix c c ℂ) :
    rectangularTraceNorm (W * A * Wᴴ) = rectangularTraceNorm (D * A * Dᴴ) := by
  rcases le_total (Fintype.card b) (Fintype.card a) with hc | hc
  · exact gramSandwich_step A W D h hc
  · exact (gramSandwich_step A D W h.symm hc).symm

theorem purification_traceNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (W : Matrix a b ℂ) (A : Matrix b b ℂ) :
    rectangularTraceNorm (CFC.sqrt (Wᴴ * W) * A * CFC.sqrt (Wᴴ * W)) =
      rectangularTraceNorm (W * A * Wᴴ) := by
  have hD := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Wᴴ * W))).isHermitian.eq
  have h := gramSandwich W (CFC.sqrt (Wᴴ * W)) (by
    rw [hD, CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg]) A
  rw [hD] at h
  exact h.symm

end Renyi1

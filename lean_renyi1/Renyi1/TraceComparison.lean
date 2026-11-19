import Renyi1.TraceNorm
import Renyi1.Correlation

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix
noncomputable section
namespace Renyi1

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem sandwichPair (S X Y : Matrix n n ℂ) (hS : S.IsHermitian) :
    ((S * X * S)ᴴ * (S * Y * S)).trace = ((S * S) * Xᴴ * (S * S) * Y).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hS.eq]
  have h : S * (Xᴴ * S) * (S * Y * S) = (S * Xᴴ * S * S * Y) * S := by noncomm_ring
  rw [h, trace_mul_comm _ S]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
theorem hoppingTrace_real {D : Matrix n n ℂ} (hD : D.PosSemidef) (A : Matrix n n ℂ) :
    (D * A * D * Aᴴ).trace.im = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hD.trace_mul_nonneg (by
    simpa only [Matrix.mul_assoc] using hD.mul_mul_conjTranspose_same A))).2.symm

private theorem frobenius_as_trace (X : Matrix n n ℂ) :
    frobeniusNormSq X = (Xᴴ * X).trace.re :=
  (trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq X).symm

/-- The Schatten bound F² ≤ P via an attaining polar unitary and Hilbert--Schmidt
Cauchy--Schwarz, applied once to the hop and once to its unitary test. -/
theorem traceNorm_sq_le_hoppingTrace {D : Matrix n n ℂ} (hD : D.PosSemidef)
    (htr : (D * D).trace.re = 1) (A : Matrix n n ℂ) :
    traceNorm (D * A * D)^2 ≤ hoppingTrace D A := by
  let S := CFC.sqrt D
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have hs : S * S = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  obtain ⟨U, hU, htrU⟩ := unitary_attains (D * A * D)
  have hpair (X Y : Matrix n n ℂ) :
      ((S * X * S)ᴴ * (S * Y * S)).trace = (D * Xᴴ * D * Y).trace := by
    rw [sandwichPair S X Y hS, hs]
  have htest : ((S * A * S)ᴴ * (S * U * S)).trace.re = traceNorm (D * A * D) := by
    rw [hpair]
    simpa only [conjTranspose_mul, hD.isHermitian.eq, Matrix.mul_assoc] using htrU
  have hsize : frobeniusNormSq D = 1 := by
    rw [frobenius_as_trace, hD.isHermitian.eq, htr]
  have hcs := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq D (Uᴴ * D * U)
  have hut : Uᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hU
  rw [frobeniusNormSq_mul_unitary _ _ hU, frobeniusNormSq_unitary_mul _ _ hut,
    hsize, one_mul, hD.isHermitian.eq] at hcs
  have htestSize : frobeniusNormSq (S * U * S) ≤ 1 := by
    rw [frobenius_as_trace, hpair]
    have habs : ‖(D * (Uᴴ * D * U)).trace‖ ≤ 1 := by
      nlinarith [norm_nonneg (D * (Uᴴ * D * U)).trace]
    simpa only [Matrix.mul_assoc] using (Complex.re_le_norm _).trans habs
  have hhop : frobeniusNormSq (S * A * S) = hoppingTrace D A := by
    rw [frobenius_as_trace, hpair]
    unfold hoppingTrace
    have h : (D * Aᴴ * D * A).trace = (D * A * D * Aᴴ).trace := by
      rw [Matrix.mul_assoc (D * Aᴴ) D A, trace_mul_comm, ← Matrix.mul_assoc]
    rw [h]
  have hcs₂ := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq (S * A * S) (S * U * S)
  rw [hhop] at hcs₂
  calc
    _ ≤ _ := pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) (htest.symm.le.trans (Complex.re_le_norm _)) 2
    _ ≤ _ := hcs₂
    _ ≤ hoppingTrace D A * 1 := mul_le_mul_of_nonneg_left htestSize (hoppingTrace_nonneg hD A)
    _ = _ := mul_one _

end Renyi1
